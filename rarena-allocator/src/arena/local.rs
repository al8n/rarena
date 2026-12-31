//! The arena of a single thread: its interface, and what goes to `Global`.

#[cfg(any(feature = "std", feature = "alloc"))]
use core::cell::Cell;
use core::{
  alloc::{AllocError, Allocator, Layout},
  cell::UnsafeCell,
  marker::PhantomData,
  mem::MaybeUninit,
  ops::Range,
  ptr::{self, NonNull},
};

#[cfg(any(feature = "std", feature = "alloc"))]
use std::alloc::Global;

#[cfg(any(feature = "std", feature = "alloc"))]
use super::footprint::Footprint;
#[cfg(feature = "std")]
use super::region::run_physical_purge_with_advisor;
#[cfg(any(feature = "std", feature = "alloc"))]
use super::scrub::{resize_global, scrub};
use super::{
  config::{Config, assert_config},
  engine::{
    Engines, Epoch, HasEpoch, HasSlab, HasTlsf, Hybrid, Slab, SlabEpoch, SlabTlsf, Tlsf, TlsfEpoch,
  },
  error::{Busy, InitError},
  granule::GranulePool,
  options::{ArenaOptions, PurgeMode},
  region::Region,
  sealed,
  stats::{
    ArenaStats, DiagnosticsCounters, DiagnosticsSnapshot, MetricsTracker, PoolStats, PurgeReport,
  },
  view::{EpochAccess, EpochView, allocator_methods},
};

mod inner;

pub use inner::{LocalInner, LocalTlsf};

// A generic caller bounded by a public marker can resolve supertrait methods.
// Require an internal token so no such caller can construct a detached backend.
#[doc(hidden)]
pub struct OwnerToken(pub(super) ());

/// A backend that can stand on memory which it borrows.
#[doc(hidden)]
pub trait SliceBackend<'a>: Backend {
  fn try_borrowed(
    buf: &'a mut [MaybeUninit<u8>],
    opts: ArenaOptions,
    token: OwnerToken,
  ) -> Result<Self, InitError>;
}

// Private supertraits keep implementation details out of the public extension surface.
// An implementation must never invoke external code while a backend borrow is held.
#[doc(hidden)]
pub trait Backend: Sized {
  type Tracker: MetricsTracker;
  const FALLBACK_GLOBAL: bool;
  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: ArenaOptions, token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static;
  /// What an arena with these options takes, if it has a size of `control` bytes itself.
  #[cfg(any(feature = "std", feature = "alloc"))]
  fn footprint(opts: &ArenaOptions, control: usize) -> Result<Footprint, InitError>;
  #[cfg(any(feature = "std", feature = "alloc"))]
  fn zero_on_free(&self) -> bool;
  fn bounds(&self) -> (NonNull<u8>, usize);
  #[inline]
  fn in_region(&self, addr: usize) -> bool {
    let (root, len) = self.bounds();
    addr.wrapping_sub(root.addr().get()) < len
  }
  fn leak_backing(&mut self);
  fn total_live_allocs(&self) -> usize;
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker>;
  /// Return how many frees named a pointer that no engine knows, and begin again with zero.
  fn take_ignored_frees(&mut self) -> u64 {
    0
  }
  fn stats(&self) -> ArenaStats;
  fn purge(&mut self, mode: PurgeMode) -> PurgeReport;
  /// Begin again with an empty region. The counts of events, the limits of the caches and the blocks
  /// from `Global` stay.
  ///
  /// # Safety
  /// Nobody uses a block of the region any more.
  unsafe fn reset(&mut self);
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError>;
  #[inline(always)]
  fn allocate_epoch_region(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self.allocate_region(layout, zeroed)
  }
  /// Return the entire payload length, including any slack beyond old.
  ///
  /// # Safety
  /// The address must identify a live, exclusively owned region block fitting old.
  /// Read the length before resizing or releasing that block.
  unsafe fn live_block_phys_len(&self, addr: usize, old: Layout) -> usize;
  /// Return whether releasing the block rewound the active tail. Pass its entire payload length to
  /// freed, together with the counts.
  ///
  /// # Safety
  /// The address must identify a live, exclusively owned region block fitting old.
  unsafe fn deallocate_region(
    &mut self,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(&mut Accounting<Self::Tracker>, usize) + Copy,
  ) -> bool;
  /// Epoch-view entry point for releasing any live region block.
  ///
  /// # Safety
  /// The address must identify a live, exclusively owned region block fitting old.
  #[inline(always)]
  unsafe fn deallocate_epoch_region(
    &mut self,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(&mut Accounting<Self::Tracker>, usize) + Copy,
  ) -> bool {
    // SAFETY: forwarded to the backend's unified deallocation routine.
    unsafe { self.deallocate_region(addr, old, freed) }
  }
  /// Return the resized slice and whether an active epoch tail was resized in place.
  ///
  /// # Safety
  /// Both layouts are nonempty and satisfy the requested allocator operation
  /// for a live, exclusively owned region block at addr.
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)>;
  /// Epoch-view entry point for attempting an in-place resize of any live region block.
  ///
  /// # Safety
  /// Both layouts are nonempty and satisfy the requested allocator operation
  /// for a live, exclusively owned region block at addr.
  #[inline(always)]
  unsafe fn resize_in_place_epoch(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: forwarded to the backend's unified in-place resize routine.
    unsafe { self.resize_in_place(addr, old, new, kind) }
  }
  /// Make a block shorter in a chunk that it should have left. `None` leaves it as it is, and so does every block
  /// outside the epoch engine.
  ///
  /// # Safety
  /// As for `resize_in_place`.
  unsafe fn stay_in_chunk(
    &self,
    _addr: usize,
    _old: Layout,
    _new: Layout,
  ) -> Option<NonNull<[u8]>> {
    None
  }
  /// Returns the old limit. An engine that is absent, or that keeps nothing, has none.
  fn set_slab_empty_page_cache_limit(&mut self, _limit: usize) -> usize {
    0
  }
  fn set_tlsf_empty_span_cache_limit(&mut self, _limit: usize) -> usize {
    0
  }
  fn advance_epoch(&mut self) {}
  fn reset_idle_epochs(&mut self) {}
  fn try_reset_epochs(&mut self) -> Result<(), Busy> {
    Ok(())
  }
  #[cfg(test)]
  fn verify_invariants(&self);
}

fn build_pool_stats<C: Config>(
  region: &Region<'_>,
  pool: &GranulePool<C>,
  descriptor_bytes: usize,
) -> PoolStats {
  let metadata_bytes = pool.metadata_bytes();
  PoolStats {
    requested_capacity: region.requested_capacity,
    reserved_bytes: region.raw_len,
    committed_bytes: region.committed_len,
    usable_bytes: region.usable_len,
    metadata_bytes,
    descriptor_bytes,
    data_bytes: region
      .usable_len
      .saturating_sub(metadata_bytes)
      .saturating_sub(descriptor_bytes),
    locked_bytes: region.locked_len,
    granules: pool.num_span_granules(),
    free_granules: pool.free_granule_count(),
    longest_free_run: pool.longest_free_run(),
  }
}

fn finish_pool_purge<C: Config>(
  region: &Region<'_>,
  pool: &GranulePool<C>,
  returned: usize,
  mode: PurgeMode,
  diagnostics: &mut DiagnosticsCounters,
) -> PurgeReport {
  let mut report = PurgeReport::default();
  #[cfg(not(feature = "std"))]
  let _ = (region, pool, mode);
  #[cfg(feature = "std")]
  if mode == PurgeMode::ReleasePhysical {
    let root = region.usable_base.addr().get();
    let meta = pool.metadata_bytes();
    if let Some(data) = root.checked_add(meta) {
      report = run_physical_purge_with_advisor(
        pool.free_runs(),
        data,
        region.usable_len - meta,
        root,
        region.locked_len,
        region.release_granularity(),
        C::GRANULE_SHIFT,
        |addr, len| region.advise_release(addr, len),
      );
    }
  }
  report.returned_to_pool_bytes = returned;
  diagnostics.record_purge();
  report
}

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Resize {
  Grow,
  GrowZeroed,
  Shrink,
}

#[doc(hidden)]
#[derive(Default)]
pub struct Accounting<M> {
  fallback_live_allocs: usize,
  fallback_live_bytes: usize,
  diagnostics: DiagnosticsCounters,
  metrics: M,
}

/// The backend of a local arena, and what the operations of all its views share.
///
/// No operation keeps a borrow of the backend while `Global` works for it. So the code that `Global`
/// calls, a global allocator of the user above all, may use the arena like any other code. It gets one
/// thing less: an arena never waits for `Global` twice, so a request that only `Global` could serve is
/// refused.
#[repr(C)]
pub(crate) struct LocalCell<A: Backend> {
  inner: UnsafeCell<A>,
  /// The calls to `Global` that are under way for the arena.
  #[cfg(any(feature = "std", feature = "alloc"))]
  global_calls: Cell<usize>,
  /// The closures that have the arena through a handle.
  #[cfg(any(feature = "std", feature = "alloc"))]
  users: Cell<usize>,
}

impl<A: Backend> LocalCell<A> {
  fn new(inner: A) -> Self {
    Self {
      inner: UnsafeCell::new(inner),
      #[cfg(any(feature = "std", feature = "alloc"))]
      global_calls: Cell::new(0),
      #[cfg(any(feature = "std", feature = "alloc"))]
      users: Cell::new(0),
    }
  }
}

impl<A: Backend> Drop for LocalCell<A> {
  fn drop(&mut self) {
    // The last owner is alone. A forgotten block of an owned region keeps its mapping alive, while
    // borrowed storage always returns to its original owner.
    let inner = self.inner.get_mut();
    if inner.total_live_allocs() != 0 {
      inner.leak_backing();
    }
  }
}

/// One operation of a view.
pub(super) struct Access<'a, E: Entry> {
  cell: &'a LocalCell<E::Arena>,
}

impl<'a, E: Entry> Access<'a, E> {
  const METRICS_ENABLED: bool = <<E::Arena as Backend>::Tracker as MetricsTracker>::ENABLED;
  const FALLBACK_GLOBAL: bool = <E::Arena as Backend>::FALLBACK_GLOBAL;

  #[inline(always)]
  pub(super) fn new(cell: &'a LocalCell<E::Arena>) -> Self {
    Self { cell }
  }

  #[inline(always)]
  pub(super) fn backend(&mut self) -> &mut E::Arena {
    // SAFETY: A local arena is `!Sync`, so only this thread comes here. Another operation can begin
    // while this one is under way, but only inside `external`, and the borrow of `self` ends this
    // reference before that: backends and trackers call neither `Global` nor code of a user.
    unsafe { &mut *self.cell.inner.get() }
  }

  /// Runs `call`, which asks `Global` for something or gives it something back. Other operations of the
  /// arena can come and go meanwhile.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn external<U>(&mut self, call: impl FnOnce() -> U) -> U {
    let calls = &self.cell.global_calls;
    calls.set(calls.get().wrapping_add(1));
    let result = call();
    calls.set(calls.get().wrapping_sub(1));
    result
  }

  /// Whether the arena can get memory from `Global` for this operation.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline(always)]
  fn may_ask_global(&self) -> bool {
    Self::FALLBACK_GLOBAL && self.cell.global_calls.get() == 0
  }

  pub(super) fn take_diagnostics(&mut self) -> DiagnosticsSnapshot {
    let backend = self.backend();
    let ignored = backend.take_ignored_frees();
    backend.counts_mut().diagnostics.take(ignored)
  }

  // Pass only the accounting state so the hot caller need not materialize
  // the entire access just to handle an allocation failure.
  #[cold]
  #[inline(never)]
  fn failed(
    counts: &mut Accounting<<E::Arena as Backend>::Tracker>,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if Self::METRICS_ENABLED {
      counts.metrics.record_failed_alloc();
    }
    counts.diagnostics.record_oom();
    Err(AllocError)
  }

  #[inline(always)]
  fn allocate(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    let allocated = if E::EPOCH_VIEW {
      self.backend().allocate_epoch_region(layout, zeroed)
    } else {
      self.backend().allocate_region(layout, zeroed)
    };
    if let Ok(block) = allocated {
      if Self::METRICS_ENABLED {
        self
          .backend()
          .counts_mut()
          .metrics
          .record_region_alloc(layout.size(), block.len());
      }
      return Ok(block);
    }
    #[cfg(any(feature = "std", feature = "alloc"))]
    if self.may_ask_global() {
      let result = self.external(|| {
        if zeroed {
          Global.allocate_zeroed(layout)
        } else {
          Global.allocate(layout)
        }
      });
      if let Ok(block) = result {
        if zeroed {
          // SAFETY: the entire slice returned by Global is exclusively ours.
          unsafe { block.cast::<u8>().as_ptr().write_bytes(0, block.len()) };
        }
        let counts = self.backend().counts_mut();
        counts.fallback_live_allocs += 1;
        counts.fallback_live_bytes += layout.size();
        if Self::METRICS_ENABLED {
          counts.metrics.record_fallback_alloc(layout.size());
        }
        counts.diagnostics.record_fallback();
        return Ok(block);
      }
    }
    Self::failed(self.backend().counts_mut())
  }

  #[inline(always)]
  unsafe fn deallocate(&mut self, ptr: NonNull<u8>, old: Layout) {
    // Pass the absolute address. Only an arena with a fallback needs the region bounds.
    let off = ptr.addr().get();
    #[cfg(any(feature = "std", feature = "alloc"))]
    if Self::FALLBACK_GLOBAL && !self.backend().in_region(off) {
      if self.backend().zero_on_free() {
        // SAFETY: old fits this block and the caller transferred exclusive ownership.
        unsafe { scrub(ptr, old.size()) };
      }
      // SAFETY: outside the region the original pointer belongs to Global, and old fits.
      self.external(|| unsafe { Global.deallocate(ptr, old) });
      let counts = self.backend().counts_mut();
      counts.fallback_live_allocs -= 1;
      counts.fallback_live_bytes -= old.size();
      if Self::METRICS_ENABLED {
        counts.metrics.record_fallback_dealloc();
      }
      return;
    }
    let freed = Self::freed;
    // SAFETY: every live nonzero block is a region block, or the test above has excluded it.
    let tail_lifo_hit = if E::EPOCH_VIEW {
      unsafe { self.backend().deallocate_epoch_region(off, old, freed) }
    } else {
      unsafe { self.backend().deallocate_region(off, old, freed) }
    };
    if Self::METRICS_ENABLED {
      let counts = self.backend().counts_mut();
      if tail_lifo_hit {
        counts.metrics.record_tail_lifo_hit();
      }
    }
  }

  /// Counts a block of the region that has gone, with the length of its whole payload.
  #[inline(always)]
  fn freed(counts: &mut Accounting<<E::Arena as Backend>::Tracker>, len: usize) {
    if Self::METRICS_ENABLED {
      counts.metrics.record_region_dealloc(len);
    }
  }

  #[inline(always)]
  unsafe fn resize(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let addr = ptr.addr().get();
    if Self::FALLBACK_GLOBAL && !self.backend().in_region(addr) {
      #[cfg(any(feature = "std", feature = "alloc"))]
      if self.may_ask_global() {
        let zero_on_free = self.backend().zero_on_free();
        // SAFETY: Global owns this exact incoming pointer. The caller guarantees
        // a fitting old layout and the size relation required by kind.
        let result = self.external(|| unsafe { resize_global(ptr, old, new, kind, zero_on_free) });
        if let Ok(block) = result {
          let counts = self.backend().counts_mut();
          counts.fallback_live_bytes = counts.fallback_live_bytes - old.size() + new.size();
          if Self::METRICS_ENABLED {
            self
              .backend()
              .counts_mut()
              .metrics
              .record_global_to_global_realloc(new.size());
          }
          return Ok(block);
        }
      }
      return Self::failed(self.backend().counts_mut());
    }
    // SAFETY: the source lies in the region, and the caller guarantees the rest.
    unsafe { self.resize_in_region::<false>(addr, old, new, kind) }
  }

  /// Resizes a block of the region where it is, or moves it. In the `LAST` attempt the region has no new place, so
  /// a block that has to move goes to `Global`.
  ///
  /// # Safety
  /// The exclusively owned region block at absolute address addr fits old. Both layouts
  /// are nonzero and satisfy the size relation for kind.
  #[inline(always)]
  unsafe fn resize_in_region<const LAST: bool>(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let prev_phys = if Self::METRICS_ENABLED {
      // SAFETY: The region block still has its original extent and old fits.
      unsafe { self.backend().live_block_phys_len(addr, old) }
    } else {
      0
    };
    // SAFETY: the source lies in the region. Only its numerical address reaches the backend.
    let in_place = if E::EPOCH_VIEW {
      unsafe { self.backend().resize_in_place_epoch(addr, old, new, kind) }
    } else {
      unsafe { self.backend().resize_in_place(addr, old, new, kind) }
    };
    let in_place = match in_place {
      // SAFETY: As above. The attempt before has left the block as it was.
      None if LAST => unsafe { self.backend().stay_in_chunk(addr, old, new) }.map(|b| (b, false)),
      in_place => in_place,
    };
    if let Some((block, tail_lifo_hit)) = in_place {
      if Self::METRICS_ENABLED {
        let metrics = &mut self.backend().counts_mut().metrics;
        metrics.record_region_to_region_realloc(prev_phys, new.size(), block.len());
        if tail_lifo_hit {
          metrics.record_tail_lifo_hit();
        }
        if new.size() > old.size() {
          metrics.record_in_place_grow_hit();
        }
      }
      return Ok(block);
    }

    // SAFETY: a missed in-place resize leaves the entire live region block unchanged.
    unsafe { self.relocate::<LAST>(addr, old, new, kind) }
  }

  /// The last attempt. The search for a new place has emptied the caches, and what they held can lie behind the
  /// block.
  ///
  /// # Safety
  /// As for `resize_in_region`.
  #[cold]
  #[inline(never)]
  unsafe fn resize_again(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Forwarded unchanged.
    unsafe { self.resize_in_region::<true>(addr, old, new, kind) }
  }

  /// Gets a block from `Global`, if the arena can.
  #[inline]
  fn allocate_from_global(&mut self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    #[cfg(any(feature = "std", feature = "alloc"))]
    if self.may_ask_global() {
      return self.external(|| Global.allocate(layout));
    }
    let _ = layout;
    Err(AllocError)
  }

  /// Moves a block to a new place in the region, or `TO_GLOBAL`.
  ///
  /// # Safety
  /// The exclusively owned region block at absolute address off fits old. Both layouts
  /// are nonzero and satisfy the size relation for kind.
  #[inline(never)]
  unsafe fn relocate<const TO_GLOBAL: bool>(
    &mut self,
    off: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // No mutation of the source is permitted until a disjoint destination exists.
    let dest = if TO_GLOBAL {
      self.allocate_from_global(new)
    } else if E::EPOCH_VIEW {
      self.backend().allocate_epoch_region(new, false)
    } else {
      self.backend().allocate_region(new, false)
    };
    let block = match dest {
      Ok(block) => block,
      Err(AllocError) if TO_GLOBAL => return Self::failed(self.backend().counts_mut()),
      // SAFETY: a refused allocation leaves every live block unchanged.
      Err(AllocError) => return unsafe { self.resize_again(off, old, new, kind) },
    };
    let (root, _) = self.backend().bounds();
    let src_offset = off - root.addr().get();
    let dst = block.cast::<u8>();
    // SAFETY: the live source covers old.size() bytes from the checked offset.
    // Both the new region allocation and a Global allocation are disjoint from
    // it and cover new.size(). Each pointer retains its own backing's provenance.
    unsafe {
      ptr::copy_nonoverlapping(
        root.byte_add(src_offset).as_ptr(),
        dst.as_ptr(),
        old.size().min(new.size()),
      );
      if kind == Resize::GrowZeroed {
        dst
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, block.len() - old.size());
      }
    }
    let prev_phys = if Self::METRICS_ENABLED {
      // SAFETY: The destination is disjoint and the original region block remains live.
      unsafe { self.backend().live_block_phys_len(off, old) }
    } else {
      0
    };
    // SAFETY: copying succeeded and ownership of the source now returns to its engine.
    let tail_lifo_hit = if E::EPOCH_VIEW {
      unsafe { self.backend().deallocate_epoch_region(off, old, |_, _| {}) }
    } else {
      unsafe { self.backend().deallocate_region(off, old, |_, _| {}) }
    };
    if TO_GLOBAL {
      let counts = self.backend().counts_mut();
      counts.fallback_live_allocs += 1;
      counts.fallback_live_bytes += new.size();
      counts.diagnostics.record_fallback();
    }
    if Self::METRICS_ENABLED {
      let counts = self.backend().counts_mut();
      if tail_lifo_hit {
        counts.metrics.record_tail_lifo_hit();
      }
      if TO_GLOBAL {
        counts
          .metrics
          .record_region_to_global_realloc(prev_phys, new.size());
      } else {
        counts
          .metrics
          .record_region_to_region_realloc(prev_phys, new.size(), block.len());
      }
    }
    Ok(block)
  }
}

/// One of the ways into an arena: through its first engine, or through the epoch engine.
pub(super) trait Entry: Sized {
  const EPOCH_VIEW: bool;
  type Arena: Backend;

  fn cell(&self) -> &LocalCell<Self::Arena>;

  #[inline(always)]
  fn allocate_impl(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() == 0 {
      return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
    }
    Access::<Self>::new(self.cell()).allocate(layout, zeroed)
  }

  /// # Safety
  /// As for [`Allocator::deallocate`].
  #[inline(always)]
  unsafe fn deallocate_impl(&self, ptr: NonNull<u8>, old: Layout) {
    if old.size() != 0 {
      // SAFETY: The caller supplied a live allocation with a fitting layout.
      unsafe { Access::<Self>::new(self.cell()).deallocate(ptr, old) };
    }
  }

  /// # Safety
  /// As for the method of [`Allocator`] that `kind` names.
  #[inline(always)]
  unsafe fn resize_impl(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if old.size() == 0 {
      return self.allocate_impl(new, kind == Resize::GrowZeroed);
    }
    if new.size() == 0 {
      // SAFETY: Shrinking a live nonempty block to zero transfers the same ownership as a free.
      unsafe { self.deallocate_impl(ptr, old) };
      return Ok(NonNull::slice_from_raw_parts(new.dangling_ptr(), 0));
    }
    // SAFETY: The caller supplied the live pointer, fitting layout and legal resize direction.
    unsafe { Access::<Self>::new(self.cell()).resize(ptr, old, new, kind) }
  }
}

type LocalOf<'a, C> = <<C as Config>::Engines as Engines>::Local<'a, C>;

/// An arena for one thread, with the engines and the other choices of its [`Config`].
///
/// `&LocalArena` is an [`Allocator`], and so is `Rc<LocalArena>`: that one can go into collections
/// that live as long as it does. The aliases [`LocalSlabArena`], [`LocalTlsfArena`],
/// [`LocalEpochArena`], [`LocalSlabTlsfArena`], [`LocalTlsfEpochArena`], [`LocalSlabEpochArena`] and
/// [`LocalHybridArena`] name the seven combinations of engines with the default of everything else.
///
/// ```
/// # use rarena_allocator::arena::InitError;
/// # #[cfg(any(feature = "std", feature = "alloc"))] {
/// use rarena_allocator::arena::{LocalHybridArena, MemoryOptions, ArenaOptions};
///
/// let opts = ArenaOptions::new().with_memory(MemoryOptions::new().with_virtual_capacity(16 << 20));
/// let arena = LocalHybridArena::try_new(opts)?;
/// let mut names = Vec::new_in(&arena);
/// names.push("allocated in the arena");
/// # }
/// # Ok::<(), InitError>(())
/// ```
///
/// Its blocks stay where they are if the arena moves. Dropping an arena with a live block keeps the
/// memory of the arena for ever, and [`losses`](super::losses) counts it.
///
/// With [`OnExhausted::FallbackGlobal`](super::OnExhausted::FallbackGlobal), a global allocator that
/// itself uses this arena may do so at any time. Only a request that the arena would have to pass on
/// to the global allocator is refused while that one is already at work for the arena.
pub struct LocalArena<'a, C: Config = Hybrid> {
  cell: LocalCell<LocalOf<'a, C>>,
  // Says `!Send` and `!Sync` in the type itself, whatever the engines hold.
  _thread: PhantomData<*mut ()>,
}

/// A [`LocalArena`] for small objects of fixed sizes.
pub type LocalSlabArena<'a> = LocalArena<'a, Slab>;
/// A [`LocalArena`] for blocks of any size, in one span over the whole region.
pub type LocalTlsfArena<'a> = LocalArena<'a, Tlsf>;
/// A [`LocalArena`] that hands out one block after the other, and reuses whole chunks.
pub type LocalEpochArena<'a> = LocalArena<'a, Epoch>;
/// A [`LocalArena`] for small objects and for larger ones.
pub type LocalSlabTlsfArena<'a> = LocalArena<'a, SlabTlsf>;
/// A [`LocalArena`] for blocks of any size, with an [epoch view](LocalArena::epoch).
pub type LocalTlsfEpochArena<'a> = LocalArena<'a, TlsfEpoch>;
/// A [`LocalArena`] for small objects, with an [epoch view](LocalArena::epoch).
pub type LocalSlabEpochArena<'a> = LocalArena<'a, SlabEpoch>;
/// A [`LocalArena`] with all three engines.
pub type LocalHybridArena<'a> = LocalArena<'a, Hybrid>;

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<C: Config> LocalArena<'static, C> {
  /// Makes an arena with memory of its own.
  pub fn try_new(opts: ArenaOptions) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    LocalOf::<'static, C>::try_owned(opts, OwnerToken(())).map(Self::over)
  }

  /// Checks what [`try_new`](Self::try_new) checks, and says how much memory the arena would take. It
  /// asks nobody for any.
  ///
  /// If explicit huge pages are missing then, and the options allow ordinary ones, the arena can be
  /// smaller.
  pub fn footprint(opts: &ArenaOptions) -> Result<Footprint, InitError> {
    const { assert_config::<C>() };
    LocalOf::<'static, C>::footprint(opts, size_of::<Self>())
  }
}

impl<'a, C: Config> LocalArena<'a, C> {
  fn over(inner: LocalOf<'a, C>) -> Self {
    Self {
      cell: LocalCell::new(inner),
      _thread: PhantomData,
    }
  }

  /// Makes an arena in the memory of `buf`, which it borrows for as long as it lives.
  ///
  /// The slice decides about the capacity. The arena begins and ends at a multiple of a granule inside
  /// it, or of the alignment of a block if it has a TLSF engine alone. Locked memory and huge pages
  /// are for arenas with memory of their own.
  pub fn try_from_slice(
    buf: &'a mut [MaybeUninit<u8>],
    opts: ArenaOptions,
  ) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    LocalOf::<'a, C>::try_borrowed(buf, opts, OwnerToken(())).map(Self::over)
  }

  fn access(&self) -> Access<'_, Self> {
    Access::new(&self.cell)
  }

  /// The addresses of the arena's memory.
  #[inline]
  pub fn bounds(&self) -> Range<usize> {
    let (base, len) = self.access().backend().bounds();
    let start = base.addr().get();
    start..start + len
  }

  /// The start of the arena's memory. The pointer may be used for all of it, so it is the way from an
  /// offset to a pointer and back.
  ///
  /// The memory behind it belongs to the blocks that the arena has given out, and to the arena.
  #[inline]
  pub fn base(&self) -> NonNull<u8> {
    self.access().backend().bounds().0
  }

  /// Whether `ptr` points into the arena's memory. A block that came from the global allocator does
  /// not.
  #[inline]
  pub fn contains(&self, ptr: *const u8) -> bool {
    self.access().backend().in_region(ptr.addr())
  }

  /// What the arena holds at the moment, and the metrics if it has any.
  pub fn stats(&self) -> ArenaStats {
    self.access().backend().stats()
  }

  /// The rare events since the last call. This call sets their counts back to zero.
  pub fn take_diagnostics(&self) -> DiagnosticsSnapshot {
    self.access().take_diagnostics()
  }

  /// Gives cached memory that no block needs back to the pool of the arena, and on demand to the
  /// system.
  pub fn purge(&self, mode: PurgeMode) -> PurgeReport {
    self.access().backend().purge(mode)
  }

  /// Destroys the arena if none of its blocks is live. Otherwise it comes back with their number.
  ///
  /// Dropping an arena with a live block keeps its memory for ever: the arena cannot tell anybody.
  pub fn try_destroy(self) -> Result<(), Busy<Self>> {
    let live_allocs = self.access().backend().total_live_allocs();
    if live_allocs != 0 {
      return Err(Busy::new(live_allocs, self));
    }
    Ok(())
  }

  /// Empties the whole arena, whatever its blocks were. A block that was forgotten goes with the rest.
  /// If there is one, an arena with [`zero_on_free`](super::MemoryOptions::zero_on_free) overwrites all
  /// of its memory.
  ///
  /// A `Box` or a collection cannot lose its block here: it borrows the arena, owns it, or keeps the count
  /// of the `Rc` above one. **A block that you have as a bare pointer ends here.** Do not use it any more,
  /// and do not free it. Blocks that came from the global allocator are not the arena's, and stay.
  pub fn reset(&mut self) {
    // SAFETY: The contract of `Allocator` (`core::alloc`, "Invalidating memory blocks") ends every block
    // of an allocator that is mutated through a public function with `&mut`. Another allocator that is
    // equivalent to this one would be a borrow, or a second `Rc`, and then nobody has this `&mut`.
    unsafe { self.cell.inner.get_mut().reset() };
  }

  /// Changes how many empty pages the slab engine keeps for each size class, and returns the old
  /// number. What is above the new one goes back at once.
  pub fn set_slab_empty_page_cache_limit(&self, pages: usize) -> usize
  where
    C::Engines: HasSlab,
  {
    self
      .access()
      .backend()
      .set_slab_empty_page_cache_limit(pages)
  }

  /// Changes how many empty spans the TLSF engine keeps, and returns the old number. What is above the
  /// new one goes back at once.
  ///
  /// An arena with a TLSF engine alone has one span, and nothing to keep.
  pub fn set_tlsf_empty_span_cache_limit(&self, spans: usize) -> usize
  where
    C::Engines: HasTlsf,
  {
    self
      .access()
      .backend()
      .set_tlsf_empty_span_cache_limit(spans)
  }

  /// The epoch engine of the arena, as an allocator of its own.
  // The bound stands on the method, or the compiler does not print the text of `HasEpoch`.
  #[inline]
  pub fn epoch(&self) -> EpochView<&Self>
  where
    C::Engines: HasEpoch,
  {
    EpochView::new(self)
  }

  /// Ends the epoch. The next block of the epoch engine begins a chunk, and the blocks before it stay
  /// valid.
  pub fn advance_epoch(&self)
  where
    C::Engines: HasEpoch,
  {
    self.access().backend().advance_epoch();
  }

  /// Makes the chunks of past epochs that have no live block ready for new ones.
  pub fn reset_idle_epochs(&self)
  where
    C::Engines: HasEpoch,
  {
    self.access().backend().reset_idle_epochs();
  }

  /// Empties the epoch engine, if none of its blocks is live. Otherwise it stays as it is.
  pub fn try_reset_epochs(&self) -> Result<(), Busy>
  where
    C::Engines: HasEpoch,
  {
    self.access().backend().try_reset_epochs()
  }
}

impl<'a, C: Config> Entry for LocalArena<'a, C> {
  const EPOCH_VIEW: bool = false;
  type Arena = LocalOf<'a, C>;

  #[inline(always)]
  fn cell(&self) -> &LocalCell<Self::Arena> {
    &self.cell
  }
}

// SAFETY: A live block belongs to its caller until it is freed, whatever else uses the arena meanwhile.
// Moving this owner preserves the backing region and every root-derived allocation address. References
// also implement Allocator through core's blanket implementation.
unsafe impl<C: Config> Allocator for LocalArena<'_, C> {
  allocator_methods!(allocate_impl, deallocate_impl, resize_impl);
}

/// The epoch view of an arena, for one operation.
struct EpochEntry<'b, 'a, C: Config>(&'b LocalArena<'a, C>);

impl<'a, C: Config> Entry for EpochEntry<'_, 'a, C> {
  const EPOCH_VIEW: bool = true;
  type Arena = LocalOf<'a, C>;

  #[inline(always)]
  fn cell(&self) -> &LocalCell<Self::Arena> {
    &self.0.cell
  }
}

impl<C: Config> sealed::Sealed for LocalArena<'_, C> {}
impl<C: Config> EpochAccess for LocalArena<'_, C>
where
  C::Engines: HasEpoch,
{
  #[inline(always)]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    EpochEntry(self).allocate_impl(layout, zeroed)
  }

  #[inline(always)]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
    // SAFETY: Forwarded unchanged.
    unsafe { EpochEntry(self).deallocate_impl(ptr, old) }
  }

  #[inline(always)]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Forwarded unchanged.
    unsafe { EpochEntry(self).resize_impl(ptr, old, new, kind) }
  }
}

/// What the slot of a thread-local handle needs to know before it drops its arena.
#[cfg(any(feature = "std", feature = "alloc"))]
#[allow(
  dead_code,
  reason = "Only the targets with native thread-local storage have such a handle"
)]
impl<C: Config> LocalArena<'_, C> {
  pub(super) fn live_allocs(&self) -> usize {
    self.access().backend().total_live_allocs()
  }

  /// Whether somebody further up on the stack comes back to this arena.
  pub(super) fn is_in_use(&self) -> bool {
    self.cell.users.get() != 0 || self.cell.global_calls.get() != 0
  }

  /// Runs `f`, and the arena is in use meanwhile.
  #[inline]
  pub(super) fn while_in_use<R>(&self, f: impl FnOnce() -> R) -> R {
    struct User<'a>(&'a Cell<usize>);
    impl Drop for User<'_> {
      fn drop(&mut self) {
        self.0.set(self.0.get().wrapping_sub(1));
      }
    }

    let users = &self.cell.users;
    users.set(users.get().wrapping_add(1));
    let _user = User(users);
    f()
  }
}

#[cfg(test)]
impl<C: Config> LocalArena<'_, C> {
  pub(crate) fn verify_invariants(&mut self) {
    self.cell.inner.get_mut().verify_invariants();
  }
}

#[cfg(test)]
#[test]
fn tlsf_fitting_layouts_account_for_the_entire_physical_payload() {
  use super::{options::TlsfOptions, test_config::Detailed};

  #[repr(align(64))]
  struct Storage([MaybeUninit<u8>; 4096]);
  type Arena<'a> = LocalArena<'a, Detailed<Tlsf>>;
  let snapshot = |arena: &Arena<'_>| {
    let ArenaStats { metrics, .. } = arena.stats();
    metrics.unwrap()
  };
  let mut storage = Storage([MaybeUninit::uninit(); 4096]);
  let opts = ArenaOptions::new().with_tlsf(TlsfOptions::new().with_in_place_grow(false));
  let mut arena = Arena::try_from_slice(&mut storage.0, opts).unwrap();
  let small = Layout::new::<u8>();
  let two = Layout::new::<[u8; 2]>();
  let large = Layout::new::<[u8; 128]>();
  let first = arena.allocate(small).unwrap();
  arena.verify_invariants();
  // SAFETY: the fresh allocation grants exclusive access to all returned bytes.
  unsafe { first.cast::<u8>().as_ptr().write_bytes(0xa5, first.len()) };
  // SAFETY: small fits the live block, and two fits inside its returned length.
  let second = unsafe { arena.grow_zeroed(first.cast(), small, two) }.unwrap();
  assert_eq!(first.cast::<u8>(), second.cast::<u8>());
  arena.verify_invariants();
  let metrics = snapshot(&arena);
  assert_eq!(metrics.live_returned_bytes, second.len());
  assert_eq!(metrics.in_place_grow_hits, 1);
  // SAFETY: two is the latest layout. Growth past capacity forces relocation.
  let moved = unsafe { arena.grow(second.cast(), two, large) }.unwrap();
  assert_ne!(second.cast::<u8>(), moved.cast::<u8>());
  arena.verify_invariants();
  let metrics = snapshot(&arena);
  assert_eq!(metrics.live_returned_bytes, moved.len());
  assert_eq!(metrics.peak_live_returned_bytes, moved.len());
  // SAFETY: the initialized two-byte prefix survived relocation and large fits.
  unsafe {
    assert_eq!(moved.cast::<[u8; 2]>().as_ptr().read(), [0xa5, 0]);
    arena.deallocate(moved.cast(), large);
  }
  arena.verify_invariants();
  let metrics = snapshot(&arena);
  assert_eq!(metrics.live_returned_bytes, 0);
  assert_eq!(metrics.alloc_count, 1);
  assert_eq!(metrics.dealloc_count, 1);
  assert_eq!(metrics.realloc_count, 2);
  assert_eq!(metrics.tail_lifo_hits, 0);
  assert_eq!(metrics.in_place_grow_hits, 1);
}

#[cfg(all(test, rarena_asan_poison))]
#[test]
fn tlsf_forgotten_arena_leaves_every_borrowed_byte_accessible() {
  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  #[repr(align(64))]
  struct Storage([MaybeUninit<u8>; 4096]);
  let mut storage = Storage([MaybeUninit::uninit(); 4096]);
  {
    let arena = LocalTlsfArena::try_from_slice(&mut storage.0, ArenaOptions::new()).unwrap();
    let _block = arena.allocate(Layout::new::<u8>()).unwrap();
    // The caller can end the borrow without ever running the arena's Drop.
    core::mem::forget(Box::new(arena));
  }
  for (i, byte) in storage.0.iter_mut().enumerate() {
    // SAFETY: the exclusive borrow has ended. Querying shadow state does
    // not read the possibly uninitialized contents of the original storage.
    let state = unsafe { __asan_address_is_poisoned(ptr::from_ref(byte).cast()) };
    assert_eq!(state, 0, "borrowed byte {i} remained poisoned");
    byte.write(i as u8);
  }
  for (i, byte) in storage.0.iter().enumerate() {
    // SAFETY: every byte was initialized in the preceding loop.
    assert_eq!(unsafe { byte.assume_init() }, i as u8);
  }
}

#[cfg(all(test, rarena_asan_poison, any(feature = "std", feature = "alloc")))]
#[test]
fn tlsf_owned_storage_is_poisoned_until_clean_drop() {
  use super::{BackingKind, MemoryOptions};

  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  let opts = ArenaOptions::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(4096),
  );
  let mut arena = LocalTlsfArena::try_new(opts).unwrap();
  let layout = Layout::new::<u8>();
  let block = arena.allocate(layout).unwrap();
  let (root, len) = arena.cell.inner.get_mut().bounds();
  // SAFETY: the live backing contains the header, payload and final sentinel.
  // Shadow queries do not read the bytes being inspected.
  unsafe {
    let payload = block.cast::<u8>();
    assert_ne!(__asan_address_is_poisoned(payload.byte_sub(1).as_ptr()), 0);
    assert_eq!(__asan_address_is_poisoned(payload.as_ptr()), 0);
    assert_ne!(
      __asan_address_is_poisoned(root.byte_add(len - 1).as_ptr()),
      0
    );
    arena.deallocate(payload, layout);
    assert_ne!(__asan_address_is_poisoned(payload.as_ptr()), 0);
  }
  // Region::drop checks the full allocation before returning it to Global.
  drop(arena);
}
