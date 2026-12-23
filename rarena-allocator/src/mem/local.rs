//! Single-thread ownership, allocator admission and fallback dispatch.

use core::{
  alloc::{AllocError, Allocator, Layout},
  cell::{Cell, UnsafeCell},
  marker::PhantomData,
  mem::MaybeUninit,
  ptr::{self, NonNull},
};

#[cfg(any(feature = "std", feature = "alloc"))]
use std::{alloc::Global, rc::Rc};

#[cfg(feature = "std")]
use super::region::run_physical_purge_with_advisor;
use super::{
  config::{Config, DefaultSlabClasses, DefaultTlsfProfile, IntrusiveFreelist, Params},
  engine::{Engines, Epoch, Hybrid, Slab, SlabEpoch, SlabTlsf, Tlsf, TlsfEpoch},
  error::{ControlError, DestroyError, InitError, ResetError},
  granule::GranulePool,
  options::{NoMetrics, Options, PurgeMode, ReturnError},
  region::Region,
  sealed,
  stats::{
    ArenaStats, DiagnosticsCounters, DiagnosticsSnapshot, MetricsTracker, PoolStats, PurgeReport,
  },
};

mod inner;

pub use inner::{LocalInner, LocalTlsf};

/// A sealed arena implementation shared by local views and thread-local slots.
pub trait LocalArenaBackend: sealed::Sealed + Backend {}

/// A sealed arena implementation providing epoch operations.
pub trait LocalEpochBackend: LocalArenaBackend + EpochBackend {}

/// A sealed arena implementation providing slab cache controls.
pub trait LocalSlabBackend: LocalArenaBackend + SlabBackend {}

/// A sealed arena implementation providing composite TLSF empty-span cache controls.
pub trait LocalTlsfCompositeBackend: LocalArenaBackend + TlsfCompositeBackend {}

// A generic caller bounded by a public marker can resolve supertrait methods.
// Require an internal token so no such caller can construct a detached backend.
#[doc(hidden)]
pub struct OwnerToken(pub(super) ());

/// A backend that can stand on memory which it borrows.
#[doc(hidden)]
pub trait SliceBackend<'a>: LocalArenaBackend {
  fn try_borrowed(
    buf: &'a mut [MaybeUninit<u8>],
    opts: Options,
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
  fn try_owned(opts: Options, token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static;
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
    freed: impl FnOnce(&mut Accounting<Self::Tracker>, usize),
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
    freed: impl FnOnce(&mut Accounting<Self::Tracker>, usize),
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
  #[cfg(test)]
  fn verify_invariants(&self);
}

#[doc(hidden)]
pub trait EpochBackend {
  fn advance_epoch(&mut self);
  fn reset_idle(&mut self);
  fn try_reset_all(&mut self) -> Result<(), ResetError>;
}

#[doc(hidden)]
pub trait SlabBackend {
  fn set_slab_empty_page_cache_limit(&mut self, limit: usize);
}

#[doc(hidden)]
pub trait TlsfCompositeBackend {
  fn set_tlsf_empty_span_cache_limit(&mut self, limit: usize);
}

fn build_pool_stats<C: Config>(
  region: &Region<'_>,
  pool: &GranulePool<C>,
  internal_meta_active_bytes: usize,
) -> PoolStats {
  let metadata_reserved_bytes = pool.metadata_reserved_bytes();
  PoolStats {
    requested_capacity: region.requested_capacity,
    raw_reserved_bytes: region.raw_len,
    committed_bytes: region.committed_len,
    usable_window_bytes: region.usable_len,
    metadata_reserved_bytes,
    user_data_bytes: region.usable_len.saturating_sub(metadata_reserved_bytes),
    internal_meta_active_bytes,
    total_data_granules: pool.num_data_granules(),
    free_granules: pool.free_granule_count(),
    largest_free_span_granules: pool.largest_free_span_granules(),
    locked_bytes: region.locked_len,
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
    let meta = pool.metadata_reserved_bytes();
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LocalBorrowState {
  Ready,
  Borrowed,
  #[cfg(any(feature = "std", feature = "alloc"))]
  PinnedExternal,
}

/// These counters remain independently accessible while the backend is borrowed.
pub(super) struct Observers<'a> {
  pub(super) retained_region_frees: &'a Cell<usize>,
  pub(super) retained_fallback_frees: &'a Cell<usize>,
  pub(super) reentry_rejected_events: &'a Cell<u64>,
}

impl Observers<'_> {
  #[cold]
  #[inline(never)]
  pub(super) fn reject(&self, free: Option<NonNull<u8>>, root: usize, len: usize) {
    self
      .reentry_rejected_events
      .set(self.reentry_rejected_events.get().saturating_add(1));
    if let Some(ptr) = free {
      let counter = if ptr.addr().get().wrapping_sub(root) < len {
        self.retained_region_frees
      } else {
        self.retained_fallback_frees
      };
      counter.set(counter.get().saturating_add(1));
    }
  }

  pub(super) fn can_destroy(&self, live_allocs: usize) -> bool {
    // The saturating sum is zero iff both live gauges are zero.
    live_allocs == 0
      && self.retained_region_frees.get() == 0
      && self.retained_fallback_frees.get() == 0
  }
}

#[repr(C)]
pub(crate) struct LocalCell<A: LocalArenaBackend> {
  state: Cell<LocalBorrowState>,
  inner: UnsafeCell<A>,
  region_root_addr: usize,
  region_usable_len: usize,
  retained_region_frees: Cell<usize>,
  retained_fallback_frees: Cell<usize>,
  reentry_rejected_events: Cell<u64>,
}

impl<A: LocalArenaBackend> LocalCell<A> {
  fn new(inner: A) -> Self {
    let (root, len) = inner.bounds();
    Self {
      state: Cell::new(LocalBorrowState::Ready),
      inner: UnsafeCell::new(inner),
      region_root_addr: root.addr().get(),
      region_usable_len: len,
      retained_region_frees: Cell::new(0),
      retained_fallback_frees: Cell::new(0),
      reentry_rejected_events: Cell::new(0),
    }
  }

  #[inline]
  fn observers(&self) -> Observers<'_> {
    Observers {
      retained_region_frees: &self.retained_region_frees,
      retained_fallback_frees: &self.retained_fallback_frees,
      reentry_rejected_events: &self.reentry_rejected_events,
    }
  }
}

impl<A: LocalArenaBackend> Drop for LocalCell<A> {
  fn drop(&mut self) {
    // Last-owner access is exclusive. A forgotten owned allocation keeps its mapping
    // alive, while borrowed storage always returns to its original owner.
    let live_allocs = self.inner.get_mut().total_live_allocs();
    let observers = Observers {
      retained_region_frees: &self.retained_region_frees,
      retained_fallback_frees: &self.retained_fallback_frees,
      reentry_rejected_events: &self.reentry_rejected_events,
    };
    if !observers.can_destroy(live_allocs) {
      self.inner.get_mut().leak_backing();
    }
  }
}

/// A direct borrow or a native TLS slot already spans the entire operation.
/// Only a shared handle needs to retain an extra owner across a Global call.
pub(super) trait AccessOwner {
  #[cfg(any(feature = "std", feature = "alloc"))]
  fn retain(&mut self);
}

impl AccessOwner for () {
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn retain(&mut self) {}
}

#[cfg(any(feature = "std", feature = "alloc"))]
pub(super) struct SharedOwner<'a, A: LocalArenaBackend> {
  shared: &'a Rc<LocalCell<A>>,
  keep_alive: Option<Rc<LocalCell<A>>>,
}

#[cfg(any(feature = "std", feature = "alloc"))]
impl<A: LocalArenaBackend> AccessOwner for SharedOwner<'_, A> {
  #[inline]
  fn retain(&mut self) {
    self.keep_alive = Some(Rc::clone(self.shared));
  }
}

/// An admitted operation. The raw backend pointer is reborrowed only between
/// external calls. The shell and its independent counters stay shared throughout.
pub(super) struct Access<'a, E: Entry + 'a> {
  inner: NonNull<E::Arena>,
  state: &'a Cell<E::State>,
  observers: Observers<'a>,
  _owner: E::Owner<'a>,
}

impl<E: Entry> Drop for Access<'_, E> {
  #[inline(always)]
  fn drop(&mut self) {
    if E::NEED_STATE_GUARD {
      self.state.set(LocalBorrowState::Ready.into());
    }
    // Any keep-alive Rc drops only after Ready has been restored.
  }
}

impl<'a, E: Entry> Access<'a, E> {
  const METRICS_ENABLED: bool = <<E::Arena as Backend>::Tracker as MetricsTracker>::ENABLED;
  const FALLBACK_GLOBAL: bool = <E::Arena as Backend>::FALLBACK_GLOBAL;

  /// # Safety
  /// The owner must be Ready and the pointer must remain valid throughout
  /// the operation. When the state guard is elided, the entire operation
  /// must exclude reentry by construction.
  #[inline(always)]
  pub(super) unsafe fn borrow(
    inner: NonNull<E::Arena>,
    state: &'a Cell<E::State>,
    observers: Observers<'a>,
    owner: E::Owner<'a>,
  ) -> Self {
    if E::NEED_STATE_GUARD {
      state.set(LocalBorrowState::Borrowed.into());
    }
    Self {
      inner,
      state,
      observers,
      _owner: owner,
    }
  }

  #[inline(always)]
  pub(super) fn backend(&mut self) -> &mut E::Arena {
    // SAFETY: Admission excludes overlapping access through the state guard
    // or a callback-free local operation. The borrow prevents external()
    // and dropping this access while the backend is borrowed.
    unsafe { self.inner.as_mut() }
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn external<U>(&mut self, call: impl FnOnce() -> U) -> U {
    self._owner.retain();
    self.state.set(LocalBorrowState::PinnedExternal.into());
    let result = call();
    self.state.set(LocalBorrowState::Borrowed.into());
    result
  }

  pub(super) fn stats(&mut self) -> ArenaStats {
    let mut stats = self.backend().stats();
    stats.retained_region_frees = self.observers.retained_region_frees.get();
    stats.retained_fallback_frees = self.observers.retained_fallback_frees.get();
    stats
  }

  pub(super) fn take_diagnostics(&mut self) -> DiagnosticsSnapshot {
    let reentry = self.observers.reentry_rejected_events.replace(0);
    let backend = self.backend();
    let ignored = backend.take_ignored_frees();
    backend.counts_mut().diagnostics.take(reentry, ignored)
  }

  // Pass only the accounting state so the hot caller need not materialize
  // the entire admission guard just to handle an allocation failure.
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
    if Self::FALLBACK_GLOBAL {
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
    // Pass the absolute address. Only FallbackGlobal needs the region bounds.
    let off = ptr.addr().get();
    #[cfg(any(feature = "std", feature = "alloc"))]
    if Self::FALLBACK_GLOBAL && !self.backend().in_region(off) {
      if self.backend().zero_on_free() {
        // SAFETY: old fits this block and the caller transferred exclusive ownership.
        unsafe { ptr.as_ptr().write_bytes(0, old.size()) };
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
    // SAFETY: every live nonzero block under ReturnError is a region block.
    // Under FallbackGlobal we excluded Global blocks above.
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
      {
        // SAFETY: Global owns this exact incoming pointer. The caller guarantees
        // a fitting old layout and the size relation required by kind.
        let result = self.external(|| unsafe {
          match kind {
            Resize::Grow => Global.grow(ptr, old, new),
            Resize::GrowZeroed => Global.grow_zeroed(ptr, old, new),
            Resize::Shrink => Global.shrink(ptr, old, new),
          }
        });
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
    unsafe { self.relocate(addr, old, new, kind) }
  }

  /// # Safety
  /// The exclusively owned region block at absolute address off fits old. Both layouts
  /// are nonzero and satisfy the size relation for kind.
  #[inline(never)]
  unsafe fn relocate(
    &mut self,
    off: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // No mutation of the source is permitted until a disjoint destination exists.
    let dest = if E::EPOCH_VIEW {
      self.backend().allocate_epoch_region(new, false)
    } else {
      self.backend().allocate_region(new, false)
    };
    let (block, fallback) = match dest {
      Ok(block) => (block, false),
      #[cfg(any(feature = "std", feature = "alloc"))]
      Err(_) if Self::FALLBACK_GLOBAL => match self.external(|| Global.allocate(new)) {
        Ok(block) => (block, true),
        Err(_) => return Self::failed(self.backend().counts_mut()),
      },
      Err(_) => return Self::failed(self.backend().counts_mut()),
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
    if fallback {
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
      if fallback {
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

/// Shared allocator front end. Pure zero-size cases precede even TLS lookup.
pub(super) trait Entry: Sized {
  // Only single-threaded local operations without callbacks can elide the
  // state transitions. TLS always needs its slot lifecycle enforced.
  const NEED_STATE_GUARD: bool;
  const EPOCH_VIEW: bool;
  type Arena: LocalArenaBackend;
  type State: From<LocalBorrowState>;
  type Error;
  type Owner<'a>: AccessOwner
  where
    Self: 'a;

  fn with_access<U>(
    &self,
    free: Option<NonNull<u8>>,
    f: impl FnOnce(&mut Access<'_, Self>) -> U,
  ) -> Result<U, Self::Error>;

  #[inline(always)]
  fn allocate_impl(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() == 0 {
      return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
    }
    self
      .with_access(
        None,
        // Here and in the free below. Without the attribute, whether LLVM inlines the hot path depends on
        // how much code stands behind it.
        #[inline(always)]
        |access| access.allocate(layout, zeroed),
      )
      .map_err(|_| AllocError)?
  }

  #[inline(always)]
  unsafe fn deallocate_impl(&self, ptr: NonNull<u8>, old: Layout) {
    if old.size() != 0 {
      // SAFETY: the caller supplied a live allocation with a fitting layout.
      let _ = self.with_access(
        Some(ptr),
        #[inline(always)]
        |access| unsafe { access.deallocate(ptr, old) },
      );
    }
  }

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
      // SAFETY: shrinking a live nonempty block to zero transfers the same ownership as a free.
      unsafe { self.deallocate_impl(ptr, old) };
      return Ok(NonNull::slice_from_raw_parts(new.dangling_ptr(), 0));
    }
    // SAFETY: the caller supplied the live pointer, fitting layout and legal resize direction.
    self
      .with_access(None, |access| unsafe { access.resize(ptr, old, new, kind) })
      .map_err(|_| AllocError)?
  }
}

// Keep every Allocator implementation on the same six entry points.
macro_rules! allocator_methods {
  () => {
    #[inline(always)]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
      self.allocate_impl(layout, false)
    }
    #[inline(always)]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
      self.allocate_impl(layout, true)
    }
    #[inline(always)]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, old: Layout) {
      // SAFETY: forwarded unchanged under the Allocator contract.
      unsafe { self.deallocate_impl(ptr, old) }
    }
    #[inline(always)]
    unsafe fn grow(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: the caller satisfies the grow contract.
      unsafe { self.resize_impl(ptr, old, new, $crate::mem::local::Resize::Grow) }
    }
    #[inline(always)]
    unsafe fn grow_zeroed(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: the caller satisfies the grow_zeroed contract.
      unsafe { self.resize_impl(ptr, old, new, $crate::mem::local::Resize::GrowZeroed) }
    }
    #[inline(always)]
    unsafe fn shrink(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: the caller satisfies the shrink contract.
      unsafe { self.resize_impl(ptr, old, new, $crate::mem::local::Resize::Shrink) }
    }
  };
}
pub(super) use allocator_methods;

pub(super) trait LocalOwner {
  const EPOCH_VIEW: bool = false;
  type Target: LocalArenaBackend;
  type Owner<'a>: AccessOwner
  where
    Self: 'a;
  fn cell(&self) -> &LocalCell<Self::Target>;
  fn access_owner(&self) -> Self::Owner<'_>;
}

impl<H: LocalOwner> Entry for H {
  const NEED_STATE_GUARD: bool = H::Target::FALLBACK_GLOBAL;
  const EPOCH_VIEW: bool = H::EPOCH_VIEW;
  type Arena = H::Target;
  type State = LocalBorrowState;
  type Error = ControlError;
  type Owner<'a>
    = <H as LocalOwner>::Owner<'a>
  where
    Self: 'a;

  #[inline(always)]
  fn with_access<U>(
    &self,
    free: Option<NonNull<u8>>,
    f: impl FnOnce(&mut Access<'_, Self>) -> U,
  ) -> Result<U, ControlError> {
    let cell = self.cell();
    if Self::NEED_STATE_GUARD && cell.state.get() != LocalBorrowState::Ready {
      cell
        .observers()
        .reject(free, cell.region_root_addr, cell.region_usable_len);
      return Err(ControlError::InFlight);
    }
    // SAFETY: All views share this single-threaded cell. FallbackGlobal
    // checks Ready and enters Borrowed before any possible Global callback.
    // With ReturnError the private operation closures and sealed backends
    // and trackers call no user code or Global, including during purge
    // (synchronous OS advice only). Keep these operations callback-free
    // or restore the guard before introducing a reentrant path.
    let mut access = unsafe {
      Access::<Self>::borrow(
        NonNull::new_unchecked(cell.inner.get()),
        &cell.state,
        cell.observers(),
        self.access_owner(),
      )
    };
    Ok(f(&mut access))
  }
}

macro_rules! control_methods {
  () => {
    /// Snapshot capacity, ownership and any enabled metrics.
    pub fn stats(&self) -> Result<ArenaStats, ControlError> {
      self.with_access(None, |access| access.stats())
    }

    /// Drain diagnostic events without resetting allocation gauges or metrics.
    pub fn take_diagnostics(&self) -> Result<DiagnosticsSnapshot, ControlError> {
      self.with_access(None, |access| access.take_diagnostics())
    }

    /// Drain caches and optionally release free pages. Standalone TLSF returns an empty report.
    pub fn purge(&self, mode: PurgeMode) -> Result<PurgeReport, ControlError> {
      self.with_access(None, |access| access.backend().purge(mode))
    }
  };
}

macro_rules! epoch_methods {
  () => {
    /// Seal the active epoch. Its live allocations remain valid.
    pub fn advance_epoch(&self) -> Result<(), ControlError> {
      self.with_access(None, |access| access.backend().advance_epoch())
    }

    /// Recycle only chunks that have no live allocations.
    pub fn reset_idle(&self) -> Result<(), ControlError> {
      self.with_access(None, |access| access.backend().reset_idle())
    }

    /// Reset every epoch chunk, failing without mutation while any epoch block is live.
    pub fn try_reset_all(&self) -> Result<(), ResetError> {
      self
        .with_access(None, |access| access.backend().try_reset_all())
        .map_err(|_| ResetError::InFlight)?
    }
  };
}

macro_rules! slab_methods {
  () => {
    /// Update the per-class cached empty-page limit and immediately return any excess cached empty
    /// slab pages to `GranulePool`.
    pub fn set_slab_empty_page_cache_limit(&self, limit: usize) -> Result<(), ControlError> {
      self.with_access(None, |access| {
        access.backend().set_slab_empty_page_cache_limit(limit)
      })
    }
  };
}

macro_rules! tlsf_composite_methods {
  () => {
    /// Update the composite TLSF cached empty-span limit and immediately retire any excess cached
    /// spans back into `GranulePool`.
    pub fn set_tlsf_empty_span_cache_limit(&self, limit: usize) -> Result<(), ControlError> {
      self.with_access(None, |access| {
        access.backend().set_tlsf_empty_span_cache_limit(limit)
      })
    }
  };
}

type LocalOf<'a, C> = <<C as Config>::Engines as Engines>::Local<'a, C>;

/// Single-threaded arena with the engines that its configuration names.
///
/// Allocations live in separate backing storage and survive moves of the arena.
/// Its borrowed view and owned handles share the same allocation domain. Reentrant
/// frees are conservatively retained, so their storage remains live indefinitely.
pub struct LocalArena<'a, C: Config> {
  cell: LocalCell<LocalOf<'a, C>>,
  // Says `!Send` and `!Sync` in the type itself, whatever the engines hold.
  _thread: PhantomData<*mut ()>,
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<C: Config> LocalArena<'static, C> {
  /// Reserve owned backing storage and initialize the engines.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    LocalOf::<'static, C>::try_owned(opts, OwnerToken(())).map(Self::over)
  }
}

impl<'a, C: Config> LocalArena<'a, C> {
  fn over(inner: LocalOf<'a, C>) -> Self {
    Self {
      cell: LocalCell::new(inner),
      _thread: PhantomData,
    }
  }

  /// Exclusively borrow an uninitialized byte slice for the arena's full lifetime.
  ///
  /// The slice determines capacity. Both edges are aligned inward to a granule, or to
  /// [`TlsfProfile::MIN_ALIGN`](super::TlsfProfile::MIN_ALIGN) if the arena has TLSF alone. Locking
  /// and huge-page requests are unsupported with borrowed storage.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    LocalOf::<'a, C>::try_borrowed(buf, opts, OwnerToken(())).map(Self::over)
  }

  /// Destroy the arena if none of its blocks is live. Otherwise it comes back with their number.
  ///
  /// Dropping an arena with a live block cannot tell, and the memory of the arena is lost:
  /// `losses()` counts it.
  #[allow(
    clippy::result_large_err,
    reason = "The arena comes back by value, as with the shared arenas"
  )]
  pub fn try_destroy(mut self) -> Result<(), (Self, DestroyError)> {
    let live_allocs = self.cell.inner.get_mut().total_live_allocs();
    if live_allocs != 0 {
      return Err((self, DestroyError::Busy { live_allocs }));
    }
    Ok(())
  }

  /// Move the arena into a cloneable local handle. All existing blocks keep their addresses.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub fn into_handle(self) -> LocalHandle<LocalOf<'a, C>> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
}

impl<'a, C: Config> LocalArena<'a, C>
where
  LocalOf<'a, C>: LocalEpochBackend,
{
  /// Borrow the epoch view sharing this arena's backing and admission guard.
  pub fn epoch(&self) -> LocalEpochRef<'_, LocalOf<'a, C>> {
    LocalEpochRef { cell: &self.cell }
  }

  epoch_methods!();
}

impl<'a, C: Config> LocalArena<'a, C>
where
  LocalOf<'a, C>: LocalSlabBackend,
{
  slab_methods!();
}

impl<'a, C: Config> LocalArena<'a, C>
where
  LocalOf<'a, C>: LocalTlsfCompositeBackend,
{
  tlsf_composite_methods!();
}

impl<'a, C: Config> LocalOwner for LocalArena<'a, C> {
  type Target = LocalOf<'a, C>;
  type Owner<'b>
    = ()
  where
    Self: 'b;
  #[inline(always)]
  fn access_owner(&self) {}
  #[inline(always)]
  fn cell(&self) -> &LocalCell<Self::Target> {
    &self.cell
  }
}

// SAFETY: Single-threaded admission preserves exclusive backend access. Moving this owner
// preserves the backing region and every root-derived allocation address. References also
// implement Allocator through core's blanket implementation.
unsafe impl<C: Config> Allocator for LocalArena<'_, C> {
  self::allocator_methods!();
}

#[cfg(test)]
impl<C: Config> LocalArena<'_, C> {
  pub(crate) fn verify_invariants(&mut self) {
    self.cell.inner.get_mut().verify_invariants();
  }
}

type EpochParams<const PAGE_SHIFT: u32, const TAIL_LIFO: bool, const AUTO_RESET: bool, O, M> =
  Params<Epoch, DefaultSlabClasses, IntrusiveFreelist, PAGE_SHIFT, 13, TAIL_LIFO, AUTO_RESET, O, M>;

/// Backend of a standalone epoch arena, for local views and TLS handles.
pub type LocalEpochInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalInner<'a, EpochParams<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Single-threaded bump arena with epoch retirement and optional tail reuse.
pub type LocalEpochArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalArena<'a, EpochParams<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

type TlsfParams<P, O, M> =
  Params<Tlsf<P>, DefaultSlabClasses, IntrusiveFreelist, 16, 13, true, true, O, M>;

/// Backend of a standalone TLSF arena, for local views and TLS handles.
pub type LocalTlsfInner<'a, P = DefaultTlsfProfile, O = ReturnError, M = NoMetrics> =
  LocalTlsf<'a, P, TlsfParams<P, O, M>>;

/// Single-threaded two-level segregated fit allocator over one contiguous span.
///
/// The arena coalesces neighboring free blocks and returns the full usable
/// payload of each allocation. The profile controls block alignment, size
/// limits and the inline free-list tables. It does not require a granule pool.
///
/// For over-aligned requests the bounded search can report exhaustion even
/// if a block in an intermediate size class happens to have suitable alignment.
/// With [`ReturnError`] such a miss returns [`AllocError`].
pub type LocalTlsfArena<'a, P = DefaultTlsfProfile, O = ReturnError, M = NoMetrics> =
  LocalArena<'a, TlsfParams<P, O, M>>;

type SlabParams<C, T, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32, O, M> =
  Params<Slab, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, true, true, O, M>;

/// Backend of a standalone slab arena, for local views and TLS handles.
pub type LocalSlabInner<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O = ReturnError,
  M = NoMetrics,
> = LocalInner<'a, SlabParams<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>;

/// Single-threaded small-object slab arena backed by `GranulePool`.
///
/// Requests matching the configured [`SizeClassTable`](super::SizeClassTable) are served from
/// uniform per-class slab pages using either [`IntrusiveFreelist`] or
/// [`BitmapTracker`](super::BitmapTracker). Requests that exceed `1 << SMALL_MAX_SHIFT` or require
/// stricter alignment than any configured class satisfy route to `O` ([`ReturnError`] or
/// `FallbackGlobal`).
pub type LocalSlabArena<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O = ReturnError,
  M = NoMetrics,
> = LocalArena<'a, SlabParams<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>;

type SlabTlsfParams<C, T, TP, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32, O, M> =
  Params<SlabTlsf<TP>, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, true, true, O, M>;

/// Backend of a composite slab and TLSF arena, for local views and TLS handles.
pub type LocalSlabTlsfInner<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O = ReturnError,
  M = NoMetrics,
> = LocalInner<'a, SlabTlsfParams<C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>;

/// Single-threaded composite arena combining small-object Slab, direct `HugeSpan`, and composite
/// TLSF over one shared `GranulePool`.
///
/// Allocations route `Slab` (if fits) -> `HugeSpan` (if `>= huge_direct_threshold`) -> `Tlsf` ->
/// `OomPolicy`, with unified `PageMap` dispatch on deallocation and resize.
pub type LocalSlabTlsfArena<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O = ReturnError,
  M = NoMetrics,
> = LocalArena<'a, SlabTlsfParams<C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>;

type TlsfEpochParams<
  TP,
  const PAGE_SHIFT: u32,
  const TAIL_LIFO: bool,
  const AUTO_RESET: bool,
  O,
  M,
> = Params<
  TlsfEpoch<TP>,
  DefaultSlabClasses,
  IntrusiveFreelist,
  PAGE_SHIFT,
  13,
  TAIL_LIFO,
  AUTO_RESET,
  O,
  M,
>;

/// Backend of a dual-view TLSF and epoch arena, for local views and TLS handles.
pub type LocalTlsfEpochInner<
  'a,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalInner<'a, TlsfEpochParams<TP, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Single-threaded dual-view arena combining TLSF + direct `HugeSpan` (primary view) and Epoch
/// bump allocation (`.epoch()` view) over one shared `GranulePool`.
pub type LocalTlsfEpochArena<
  'a,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalArena<'a, TlsfEpochParams<TP, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

type SlabEpochParams<
  C,
  T,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
  const TAIL_LIFO: bool,
  const AUTO_RESET: bool,
  O,
  M,
> = Params<SlabEpoch, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>;

/// Backend of a dual-view slab and epoch arena, for local views and TLS handles.
pub type LocalSlabEpochInner<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalInner<'a, SlabEpochParams<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Single-threaded dual-view arena combining small-object Slab (primary view) and Epoch bump
/// allocation (`.epoch()` view) over one shared `GranulePool`.
///
/// Sizes or alignments that do not fit the configured [`SizeClassTable`](super::SizeClassTable)
/// route strictly to `O` on the primary view and never spill into `Epoch`.
pub type LocalSlabEpochArena<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalArena<'a, SlabEpochParams<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

type HybridParams<
  C,
  T,
  TP,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
  const TAIL_LIFO: bool,
  const AUTO_RESET: bool,
  O,
  M,
> = Params<Hybrid<TP>, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>;

/// Backend of a hybrid arena, for local views and TLS handles.
pub type LocalHybridInner<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> =
  LocalInner<'a, HybridParams<C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Full single-threaded hybrid dual-view arena combining small-object Slab, direct `HugeSpan`,
/// composite TLSF, and Epoch bump allocation over one shared `GranulePool`.
///
/// Primary allocations route `Slab` (if fits) -> `HugeSpan` (if `>= huge_direct_threshold`) ->
/// `Tlsf` -> `OomPolicy`, while `.epoch()` routes `Epoch` -> `OomPolicy`. Both views dispatch
/// deallocations and in-place resizes across all four `PageMap` owners plus `Global`, and
/// cross-view relocations target the called handle's view.
pub type LocalHybridArena<
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> =
  LocalArena<'a, HybridParams<C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// A copyable epoch view borrowing its owner's admission guard and backing.
pub struct LocalEpochRef<'b, A: LocalEpochBackend> {
  cell: &'b LocalCell<A>,
}

impl<A: LocalEpochBackend> Copy for LocalEpochRef<'_, A> {}

impl<A: LocalEpochBackend> Clone for LocalEpochRef<'_, A> {
  fn clone(&self) -> Self {
    *self
  }
}

impl<A: LocalEpochBackend> LocalEpochRef<'_, A> {
  control_methods!();
  epoch_methods!();
}

impl<A: LocalEpochBackend> LocalOwner for LocalEpochRef<'_, A> {
  const EPOCH_VIEW: bool = true;
  type Target = A;
  type Owner<'a>
    = ()
  where
    Self: 'a;
  #[inline(always)]
  fn access_owner(&self) {}
  #[inline(always)]
  fn cell(&self) -> &LocalCell<A> {
    self.cell
  }
}

// SAFETY: every copy borrows the same cell and uses its owner's admission rules.
unsafe impl<A: LocalEpochBackend> Allocator for LocalEpochRef<'_, A> {
  self::allocator_methods!();
}

/// Borrowed view of a standalone epoch arena.
pub type LocalEpochArenaRef<
  'b,
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalEpochRef<'b, LocalEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Borrowed epoch view of a dual-view TLSF + Epoch arena.
pub type LocalTlsfEpochArenaRef<
  'b,
  'a,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalEpochRef<'b, LocalTlsfEpochInner<'a, TP, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Borrowed epoch view of a dual-view Slab + Epoch arena.
pub type LocalSlabEpochArenaRef<
  'b,
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalEpochRef<
  'b,
  LocalSlabEpochInner<'a, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
>;

/// Borrowed epoch view of a full hybrid arena.
pub type LocalHybridRef<
  'b,
  'a,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  TP = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = LocalEpochRef<
  'b,
  LocalHybridInner<'a, C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
>;

#[cfg(any(feature = "std", feature = "alloc"))]
mod handles {
  use super::*;

  /// A cloneable local allocator sharing a single backing and admission guard.
  pub struct LocalHandle<A: LocalArenaBackend> {
    pub(super) cell: Rc<LocalCell<A>>,
  }

  /// A cloneable epoch view of the same allocation domain as its primary handle.
  pub struct LocalEpochHandle<A: LocalEpochBackend> {
    cell: Rc<LocalCell<A>>,
  }

  macro_rules! handle_impl {
    ($handle:ident, $bound:ident, $epoch_view:expr) => {
      impl<A: $bound> Clone for $handle<A> {
        fn clone(&self) -> Self {
          Self {
            cell: Rc::clone(&self.cell),
          }
        }
      }

      impl<A: $bound> LocalOwner for $handle<A> {
        const EPOCH_VIEW: bool = $epoch_view;
        type Target = A;
        type Owner<'a>
          = SharedOwner<'a, A>
        where
          Self: 'a;
        #[inline(always)]
        fn cell(&self) -> &LocalCell<A> {
          &self.cell
        }
        #[inline(always)]
        fn access_owner(&self) -> SharedOwner<'_, A> {
          SharedOwner {
            shared: &self.cell,
            keep_alive: None,
          }
        }
      }

      impl<A: $bound> $handle<A> {
        control_methods!();
      }

      // SAFETY: every clone shares the same admission rules and cell, kept alive
      // through external allocator callbacks and subsequent accounting.
      unsafe impl<A: $bound> Allocator for $handle<A> {
        super::allocator_methods!();
      }
    };
  }

  handle_impl!(LocalHandle, LocalArenaBackend, false);
  handle_impl!(LocalEpochHandle, LocalEpochBackend, true);

  impl<A: LocalEpochBackend> LocalHandle<A> {
    /// Clone the shared cell into an epoch view.
    pub fn epoch(&self) -> LocalEpochHandle<A> {
      LocalEpochHandle {
        cell: Rc::clone(&self.cell),
      }
    }

    epoch_methods!();
  }

  impl<A: LocalEpochBackend> LocalEpochHandle<A> {
    epoch_methods!();
  }

  impl<A: LocalSlabBackend> LocalHandle<A> {
    slab_methods!();
  }

  impl<A: LocalTlsfCompositeBackend> LocalHandle<A> {
    tlsf_composite_methods!();
  }

  /// Owned primary handle for a standalone epoch arena.
  pub type LocalEpochArenaHandle<
    'a,
    const PAGE_SHIFT: u32 = 16,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalHandle<LocalEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

  /// Cloneable local handle for a standalone TLSF arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalTlsfArenaHandle<'a, P = DefaultTlsfProfile, O = ReturnError, M = NoMetrics> =
    LocalHandle<LocalTlsfInner<'a, P, O, M>>;

  /// Cloneable local handle for a standalone slab arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalSlabArenaHandle<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    const PAGE_SHIFT: u32 = 16,
    const SMALL_MAX_SHIFT: u32 = 13,
    O = ReturnError,
    M = NoMetrics,
  > = LocalHandle<LocalSlabInner<'a, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>;

  /// Cloneable local handle for a composite Slab + TLSF arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalSlabTlsfArenaHandle<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const PAGE_SHIFT: u32 = 16,
    const SMALL_MAX_SHIFT: u32 = 13,
    O = ReturnError,
    M = NoMetrics,
  > = LocalHandle<LocalSlabTlsfInner<'a, C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>;

  /// Cloneable primary handle for a dual-view TLSF + Epoch arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalTlsfEpochArenaHandle<
    'a,
    TP = DefaultTlsfProfile,
    const PAGE_SHIFT: u32 = 16,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalHandle<LocalTlsfEpochInner<'a, TP, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

  /// Cloneable epoch-view handle for a dual-view TLSF + Epoch arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalTlsfEpochArenaEpochHandle<
    'a,
    TP = DefaultTlsfProfile,
    const PAGE_SHIFT: u32 = 16,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalEpochHandle<LocalTlsfEpochInner<'a, TP, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

  /// Cloneable primary handle for a dual-view Slab + Epoch arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalSlabEpochArenaHandle<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    const PAGE_SHIFT: u32 = 16,
    const SMALL_MAX_SHIFT: u32 = 13,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalHandle<
    LocalSlabEpochInner<'a, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
  >;

  /// Cloneable epoch-view handle for a dual-view Slab + Epoch arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalSlabEpochArenaEpochHandle<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    const PAGE_SHIFT: u32 = 16,
    const SMALL_MAX_SHIFT: u32 = 13,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalEpochHandle<
    LocalSlabEpochInner<'a, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
  >;

  /// Cloneable primary handle for a full hybrid arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalHybridHandle<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const PAGE_SHIFT: u32 = 16,
    const SMALL_MAX_SHIFT: u32 = 13,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalHandle<
    LocalHybridInner<'a, C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
  >;

  /// Cloneable epoch-view handle for a full hybrid arena.
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub type LocalHybridEpochHandle<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const PAGE_SHIFT: u32 = 16,
    const SMALL_MAX_SHIFT: u32 = 13,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalEpochHandle<
    LocalHybridInner<'a, C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
  >;

  /// Owned epoch view for a standalone epoch arena.
  pub type LocalEpochArenaEpochHandle<
    'a,
    const PAGE_SHIFT: u32 = 16,
    const TAIL_LIFO: bool = true,
    const AUTO_RESET: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalEpochHandle<LocalEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;
}

#[cfg(any(feature = "std", feature = "alloc"))]
pub use handles::{
  LocalEpochArenaEpochHandle, LocalEpochArenaHandle, LocalEpochHandle, LocalHandle,
  LocalHybridEpochHandle, LocalHybridHandle, LocalSlabArenaHandle, LocalSlabEpochArenaEpochHandle,
  LocalSlabEpochArenaHandle, LocalSlabTlsfArenaHandle, LocalTlsfArenaHandle,
  LocalTlsfEpochArenaEpochHandle, LocalTlsfEpochArenaHandle,
};

#[cfg(test)]
#[test]
fn tlsf_fitting_layouts_account_for_the_entire_physical_payload() {
  use super::{DetailedMetrics, TlsfOptions};

  #[repr(align(64))]
  struct Storage([MaybeUninit<u8>; 4096]);
  type Arena<'a> = LocalTlsfArena<'a, DefaultTlsfProfile, ReturnError, DetailedMetrics>;
  let snapshot = |arena: &Arena<'_>| {
    let ArenaStats { metrics, .. } = arena.stats().unwrap();
    metrics.unwrap()
  };
  let mut storage = Storage([MaybeUninit::uninit(); 4096]);
  let opts = Options::new().with_tlsf(TlsfOptions::new().with_in_place_grow(false));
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
    let arena =
      LocalTlsfArena::<DefaultTlsfProfile>::try_from_slice(&mut storage.0, Options::new()).unwrap();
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

  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(4096),
  );
  let mut arena = LocalTlsfArena::<DefaultTlsfProfile>::try_new(opts).unwrap();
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
