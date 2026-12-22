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
  config::{
    DefaultSlabClasses, DefaultTlsfProfile, FreeTracker, IntrusiveFreelist, SizeClassTable,
    TlsfProfile,
  },
  epoch::EpochCore,
  error::{ControlError, InitError, ResetError},
  granule::{GranuleSpanPool, MetadataLayout, PageMapEntry, PageOwner},
  math::{checked_align_up, granule_size, granules_to_bytes},
  options::{MetricsPolicy, NoMetrics, OomPolicy, Options, PurgeMode, ReturnError},
  region::Region,
  sealed,
  slab::SlabCore,
  stats::{
    ArenaStats, DiagnosticsCounters, DiagnosticsSnapshot, MetricsTracker, PoolStats, PurgeReport,
  },
  tlsf::{CompositeTlsf, SpanBounds, TlsfCore},
};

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
#[cfg(any(feature = "std", feature = "alloc"))]
#[doc(hidden)]
pub struct OwnerToken(pub(super) ());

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
  /// Return whether releasing the block rewound the active tail.
  ///
  /// # Safety
  /// The address must identify a live, exclusively owned region block fitting old.
  unsafe fn deallocate_region(&mut self, addr: usize, old: Layout) -> bool;
  /// Epoch-view entry point for releasing any live region block.
  ///
  /// # Safety
  /// The address must identify a live, exclusively owned region block fitting old.
  #[inline(always)]
  unsafe fn deallocate_epoch_region(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: forwarded to the backend's unified deallocation routine.
    unsafe { self.deallocate_region(addr, old) }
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

#[inline]
const fn rounded_huge_threshold<const P: u32>(threshold: usize) -> usize {
  match checked_align_up(threshold, granule_size(P)) {
    Some(rounded) => rounded,
    None => usize::MAX,
  }
}

#[cfg(rarena_asan_poison)]
#[inline]
fn unpoison_owned_on_init_err(region: &Region<'_>) {
  if region.is_owned() {
    // SAFETY: Initialization failed before publication; restore accessibility before Region::drop.
    unsafe { super::granule::restore(region.usable_base, region.usable_len) };
  }
}

fn build_pool_stats<const P: u32>(
  region: &Region<'_>,
  pool: &GranuleSpanPool<P>,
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

fn finish_pool_purge<const P: u32>(
  region: &Region<'_>,
  pool: &GranuleSpanPool<P>,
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
        P,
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
  diagnostics: DiagnosticsCounters,
  metrics: M,
}

/// Engine state used as the backend parameter of local views and TLS handles.
///
/// The region and all the structures addressing it move together. No pointer in
/// those structures points to the address of this value.
#[repr(C)]
pub struct LocalEpochInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  epoch: EpochCore<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
  counts: Accounting<M::Storage>,
  region: Region<'a>,
  _policy: PhantomData<O>,
  // Keep the large free-run index behind the active chunk and accounting.
  pool: GranuleSpanPool<PAGE_SHIFT>,
}

impl<'a, const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy>
  LocalEpochInner<'a, P, T, R, O, M>
{
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let layout = EpochCore::<P, T, R>::layout(region.usable_len, opts.epoch())?;
    region.initialize(layout.metadata_reserved_bytes, opts.memory())?;
    // SAFETY: capacity was validated against this exact window and its prefix was
    // just zeroed. The pool is used only together with its owning region.
    let mut pool = unsafe {
      GranuleSpanPool::<P>::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    // SAFETY: this fresh pool supplies one exclusive descriptor directory. Both
    // the pool and its backing outlive the resulting epoch engine.
    let epoch =
      match unsafe { EpochCore::new(&mut pool, opts.epoch(), opts.memory().zero_on_free()) } {
        Ok(epoch) => epoch,
        Err(err) => {
          #[cfg(rarena_asan_poison)]
          unpoison_owned_on_init_err(&region);
          return Err(err);
        }
      };
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      epoch,
      counts,
      region,
      _policy: PhantomData,
      pool,
    })
  }
}

#[cfg(rarena_asan_poison)]
impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> Drop
  for LocalEpochInner<'_, P, T, R, O, M>
{
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: The last owner has exclusive access to this still-backed window.
      unsafe { super::granule::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> sealed::Sealed
  for LocalEpochInner<'_, P, T, R, O, M>
{
}
impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> LocalArenaBackend
  for LocalEpochInner<'_, P, T, R, O, M>
{
}
impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> LocalEpochBackend
  for LocalEpochInner<'_, P, T, R, O, M>
{
}

impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> Backend
  for LocalEpochInner<'_, P, T, R, O, M>
{
  type Tracker = M::Storage;

  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate::<P>()?;
    let region = Region::try_new(opts.memory(), granule_size(P))?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.epoch.zero_on_free()
  }

  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }

  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }

  #[inline]
  fn total_live_allocs(&self) -> usize {
    // Every region allocation in this standalone arena is an epoch allocation.
    // Use the same authoritative gauge for stats, reset and destruction.
    self
      .epoch
      .epoch_region_live_allocs()
      .saturating_add(self.counts.fallback_live_allocs)
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn stats(&self) -> ArenaStats {
    ArenaStats {
      pool: build_pool_stats(
        &self.region,
        &self.pool,
        self.epoch.internal_meta_active_bytes(),
      ),
      epoch: Some(self.epoch.stats(&self.pool)),
      tlsf: None,
      slab: None,
      region_live_allocs: self.epoch.epoch_region_live_allocs(),
      fallback_live_allocs: self.counts.fallback_live_allocs,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      sync: None,
      metrics: self.counts.metrics.snapshot(),
    }
  }

  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    let returned = self.epoch.purge_to_pool(&mut self.pool);
    finish_pool_purge(
      &self.region,
      &self.pool,
      returned,
      mode,
      &mut self.counts.diagnostics,
    )
  }

  #[inline]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    if zeroed {
      self.epoch.allocate_zeroed(&mut self.pool, layout)
    } else {
      self.epoch.allocate(&mut self.pool, layout)
    }
  }

  #[inline]
  unsafe fn live_block_phys_len(&self, _addr: usize, old: Layout) -> usize {
    // Epoch returns exactly the requested size, so there is only one fitting size.
    old.size()
  }

  #[inline]
  unsafe fn deallocate_region(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: addr and old identify the caller's live epoch block in this pool.
    unsafe { self.epoch.deallocate_addr(&mut self.pool, addr, old) }
  }

  #[inline]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: the caller guarantees a live block, fitting old layout and valid resize direction.
    unsafe {
      self
        .epoch
        .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
        .map(|block| (block, true))
    }
  }
}

impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> EpochBackend
  for LocalEpochInner<'_, P, T, R, O, M>
{
  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
  }

  fn reset_idle(&mut self) {
    self.epoch.reset_idle(&mut self.pool);
  }

  fn try_reset_all(&mut self) -> Result<(), ResetError> {
    self.epoch.try_reset_all(&mut self.pool)
  }
}

/// Standalone TLSF backend for local handles and native thread-local slots.
///
/// The entire usable window is one span. Its free lists store offsets from
/// the backing's aligned root, so moving the backend preserves every block.
#[repr(C)]
pub struct LocalTlsfInner<
  'a,
  P: TlsfProfile = DefaultTlsfProfile,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region_live_allocs: usize,
  split_threshold: usize,
  in_place_grow: bool,
  zero_on_free: bool,
  _policy: PhantomData<O>,
  region: Region<'a>,
  core: TlsfCore<P>,
  counts: Accounting<M::Storage>,
}

impl<'a, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> LocalTlsfInner<'a, P, O, M> {
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let root = region.usable_base;
    let bounds = SpanBounds::new::<P>(root, region.usable_len, 0, region.usable_len)?;
    region.initialize(0, opts.memory())?;
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    // SAFETY: bounds describes this exact initialized window. The core owns
    // the whole span exclusively and stays paired with region until drop.
    let core = unsafe {
      TlsfCore::standalone(
        root,
        bounds,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    Ok(Self {
      region_live_allocs: 0,
      split_threshold: opts.tlsf().split_threshold(),
      in_place_grow: opts.tlsf().in_place_grow(),
      zero_on_free: opts.memory().zero_on_free(),
      _policy: PhantomData,
      region,
      core,
      counts,
    })
  }
}

#[cfg(rarena_asan_poison)]
impl<P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> Drop for LocalTlsfInner<'_, P, O, M> {
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: the last owner has exclusive access to this still-backed
      // window. Restore it before the region releases the allocation.
      unsafe { super::tlsf::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> sealed::Sealed
  for LocalTlsfInner<'_, P, O, M>
{
}
impl<P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> LocalArenaBackend
  for LocalTlsfInner<'_, P, O, M>
{
}

impl<P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> Backend for LocalTlsfInner<'_, P, O, M> {
  type Tracker = M::Storage;

  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate_tlsf_standalone::<P>()?;
    let region = Region::try_new(opts.memory(), P::MIN_ALIGN)?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }

  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }

  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }

  #[inline]
  fn total_live_allocs(&self) -> usize {
    self
      .region_live_allocs
      .saturating_add(self.counts.fallback_live_allocs)
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn stats(&self) -> ArenaStats {
    let region = &self.region;
    // SAFETY: the shared guard keeps the single span and its free lists stable.
    let tlsf = unsafe { self.core.stats(region.usable_base, 1, 0, 0) };
    ArenaStats {
      pool: PoolStats {
        requested_capacity: region.requested_capacity,
        raw_reserved_bytes: region.raw_len,
        committed_bytes: region.committed_len,
        usable_window_bytes: region.usable_len,
        user_data_bytes: region.usable_len,
        locked_bytes: region.locked_len,
        ..PoolStats::default()
      },
      epoch: None,
      tlsf: Some(tlsf),
      slab: None,
      region_live_allocs: self.region_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      sync: None,
      metrics: self.counts.metrics.snapshot(),
    }
  }

  fn purge(&mut self, _mode: PurgeMode) -> PurgeReport {
    // This span is permanent. There is no cache or granule pool to drain.
    self.counts.diagnostics.record_purge();
    PurgeReport::default()
  }

  #[inline(always)]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    let root = self.region.usable_base;
    // SAFETY: admission establishes a nonempty request and exclusive access
    // to the index paired with this live backing.
    let block = unsafe {
      if zeroed {
        self
          .core
          .allocate_zeroed(root, layout, self.split_threshold)
      } else {
        self.core.allocate(root, layout, self.split_threshold)
      }
    }?;
    // Each live block consumes at least one disjoint byte of the isize-bounded span.
    self.region_live_allocs += 1;
    Ok(block)
  }

  #[inline(always)]
  unsafe fn live_block_phys_len(&self, addr: usize, _old: Layout) -> usize {
    // SAFETY: The live block belongs to the span backed by this region.
    unsafe { self.core.usable_len(self.region.usable_base, addr) }
  }

  #[inline(always)]
  unsafe fn deallocate_region(&mut self, addr: usize, _old: Layout) -> bool {
    // SAFETY: The caller relinquishes the entire live block in this span.
    unsafe {
      self
        .core
        .deallocate(self.region.usable_base, addr, self.zero_on_free)
    };
    self.region_live_allocs -= 1;
    false
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: addr names an exclusively owned block in this region, old
    // fits, and the caller supplies nonzero layouts valid for kind.
    unsafe {
      self
        .core
        .resize_in_place(
          self.region.usable_base,
          addr,
          old,
          new,
          kind,
          self.split_threshold,
          self.in_place_grow,
          self.zero_on_free,
        )
        .map(|block| (block, false))
    }
  }
}

/// Standalone small-object slab backend for local handles and native thread-local slots.
///
/// Pages are acquired lazily from `GranuleSpanPool` and tracked via `PageMapEntry::SmallSlab`.
/// All descriptor and slot pointers derive from `Region::usable_base`, so moving the backend
/// preserves every live allocation.
#[repr(C)]
pub struct LocalSlabInner<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  pool: GranuleSpanPool<PAGE_SHIFT>,
  slab: SlabCore<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
  _policy: PhantomData<O>,
  counts: Accounting<M::Storage>,
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabInner<'a, C, T, P, S, O, M>
{
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let layout = SlabCore::<C, T, P, S>::layout(region.usable_len)?;
    region.initialize(layout.metadata_reserved_bytes, opts.memory())?;
    // SAFETY: Capacity was validated against this exact window and its prefix was
    // just zeroed. The pool is used only together with its owning region.
    let pool = unsafe {
      GranuleSpanPool::<P>::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    // SAFETY: This fresh pool supplies one exclusive descriptor directory, and
    // both the pool and its backing outlive the resulting slab engine.
    let slab = match unsafe {
      SlabCore::new(
        &pool,
        opts.slab(),
        opts.memory().zero_on_free(),
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    } {
      Ok(slab) => slab,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_init_err(&region);
        return Err(err);
      }
    };
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      region,
      pool,
      slab,
      _policy: PhantomData,
      counts,
    })
  }
}

#[cfg(rarena_asan_poison)]
impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  Drop for LocalSlabInner<'_, C, T, P, S, O, M>
{
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: The last owner has exclusive access to this still-backed window.
      // Restore accessibility before Region::drop releases the allocation.
      unsafe { super::slab::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  sealed::Sealed for LocalSlabInner<'_, C, T, P, S, O, M>
{
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  LocalArenaBackend for LocalSlabInner<'_, C, T, P, S, O, M>
{
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  LocalSlabBackend for LocalSlabInner<'_, C, T, P, S, O, M>
{
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  Backend for LocalSlabInner<'_, C, T, P, S, O, M>
{
  type Tracker = M::Storage;

  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate_slab::<P, S>()?;
    let region = Region::try_new(opts.memory(), granule_size(P))?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.slab.zero_on_free()
  }

  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }

  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }

  #[inline]
  fn total_live_allocs(&self) -> usize {
    self
      .slab
      .slab_region_live_allocs()
      .saturating_add(self.counts.fallback_live_allocs)
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn stats(&self) -> ArenaStats {
    let slab_stats = self.slab.stats();
    let region_live_allocs = slab_stats.live_slots();
    ArenaStats {
      pool: build_pool_stats(
        &self.region,
        &self.pool,
        self.slab.internal_meta_active_bytes(),
      ),
      epoch: None,
      tlsf: None,
      slab: Some(slab_stats),
      region_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      sync: None,
      metrics: self.counts.metrics.snapshot(),
    }
  }

  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    let returned = self.slab.purge_to_pool(&mut self.pool);
    finish_pool_purge(
      &self.region,
      &self.pool,
      returned,
      mode,
      &mut self.counts.diagnostics,
    )
  }

  #[inline(always)]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    self.slab.allocate(&mut self.pool, layout, zeroed)
  }

  #[inline(always)]
  unsafe fn live_block_phys_len(&self, addr: usize, _old: Layout) -> usize {
    // SAFETY: `addr` names a live slab allocation owned by this engine in `self.pool`.
    unsafe { self.slab.live_slot_size(&self.pool, addr) }
  }

  #[inline(always)]
  unsafe fn deallocate_region(&mut self, addr: usize, _old: Layout) -> bool {
    // SAFETY: `addr` names a live, exclusively owned slab slot in `self.pool`.
    unsafe { self.slab.deallocate_addr(&mut self.pool, addr) };
    false
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: `addr` names a live slab slot fitting `old`, and `new` satisfies `kind`.
    unsafe {
      self
        .slab
        .resize_in_place(&self.pool, addr, old, new, kind == Resize::GrowZeroed)
        .map(|block| (block, false))
    }
  }
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  SlabBackend for LocalSlabInner<'_, C, T, P, S, O, M>
{
  fn set_slab_empty_page_cache_limit(&mut self, limit: usize) {
    self.slab.set_empty_page_cache_limit(&mut self.pool, limit);
  }
}

/// Composite slab, direct huge-span, and TLSF backend sharing one `GranuleSpanPool`.
///
/// Primary allocations route `Slab` (if fits) -> `HugeSpan` (if `>= huge_direct_threshold`) ->
/// `Tlsf` -> `OomPolicy`, while deallocation and resize dispatch through `PageMap`.
#[repr(C)]
pub struct LocalSlabTlsfInner<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  TP: TlsfProfile = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  huge_direct_threshold: usize,
  huge_live_allocs: usize,
  zero_on_free: bool,
  _policy: PhantomData<O>,
  counts: Accounting<M::Storage>,
  pool: GranuleSpanPool<PAGE_SHIFT>,
  slab: SlabCore<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
  tlsf: CompositeTlsf<TP, PAGE_SHIFT>,
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabTlsfInner<'a, C, T, TP, P, S, O, M>
{
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let span_g = opts.tlsf().validate_composite_span::<P, TP>()?;
    let slab_min = SlabCore::<C, T, P, S>::min_data_granules()?;
    let tlsf_min = CompositeTlsf::<TP, P>::min_data_granules(span_g)?;
    let minimum = slab_min
      .checked_add(tlsf_min)
      .ok_or(InitError::CapacityTooSmall)?;
    let layout = MetadataLayout::new::<P>(region.usable_len, 2)?;
    if (layout.num_data_granules() as usize) < minimum {
      return Err(InitError::CapacityTooSmall);
    }
    region.initialize(layout.metadata_reserved_bytes, opts.memory())?;
    // SAFETY: Capacity was validated against this exact window and its prefix was just zeroed.
    let pool = unsafe {
      GranuleSpanPool::<P>::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    let zero_on_free = opts.memory().zero_on_free();
    // SAFETY: Directory 0 belongs exclusively to `slab` in this fresh pool.
    let slab = match unsafe {
      SlabCore::new_with_directory(
        &pool,
        0,
        opts.slab(),
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    } {
      Ok(slab) => slab,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_init_err(&region);
        return Err(err);
      }
    };
    // SAFETY: Directory 1 belongs exclusively to `tlsf` in this fresh pool.
    let tlsf = match unsafe {
      CompositeTlsf::new(
        &pool,
        1,
        opts.tlsf(),
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    } {
      Ok(tlsf) => tlsf,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_init_err(&region);
        return Err(err);
      }
    };
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      region,
      huge_direct_threshold: rounded_huge_threshold::<P>(opts.tlsf().huge_direct_threshold()),
      huge_live_allocs: 0,
      zero_on_free,
      _policy: PhantomData,
      counts,
      pool,
      slab,
      tlsf,
    })
  }

  #[cold]
  #[inline(never)]
  fn allocate_non_slab(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() >= self.huge_direct_threshold
      && let Ok(block) = self.pool.alloc_huge(layout, zeroed)
    {
      self.huge_live_allocs += 1;
      return Ok(block);
    }
    self.tlsf.allocate(&mut self.pool, layout, zeroed)
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_non_slab(&mut self, granule: u32, entry: PageMapEntry, addr: usize) {
    match entry.owner(granule) {
      Some(PageOwner::TlsfSpan(id)) => {
        // SAFETY: `id` came from `PageMapEntry::TlsfSpan(id)` for this live block.
        unsafe { self.tlsf.deallocate_with_id(&mut self.pool, id, addr) };
      }
      Some(PageOwner::HugeSpan { start, count }) => {
        // SAFETY: `[start, start + count)` is the live `HugeSpan` starting at `addr`.
        unsafe { self.pool.deallocate_huge(start, count, self.zero_on_free) };
        self.huge_live_allocs -= 1;
      }
      _ => {}
    }
  }

  #[inline(never)]
  unsafe fn resize_in_place_non_slab(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    let block = match entry.owner(granule)? {
      PageOwner::TlsfSpan(_) => {
        // SAFETY: `addr` names a live TLSF block fitting `old`.
        unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }
      }
      PageOwner::HugeSpan { start, .. } => {
        // SAFETY: `start` names the live `HugeSpan` at `addr` fitting `old`.
        unsafe {
          self.pool.resize_huge_in_place(
            start,
            old,
            new,
            kind == Resize::GrowZeroed,
            self.zero_on_free,
          )
        }
      }
      PageOwner::SmallSlab(_) | PageOwner::BumpEpoch(_) => None,
    }?;
    Some((block, false))
  }
}

#[cfg(rarena_asan_poison)]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> Drop for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: The last owner has exclusive access to this still-backed window.
      unsafe { super::granule::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> sealed::Sealed for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalArenaBackend for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabBackend for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalTlsfCompositeBackend for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> Backend for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
  type Tracker = M::Storage;

  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate_slab_tlsf::<P, S, TP>()?;
    let region = Region::try_new(opts.memory(), granule_size(P))?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }

  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }

  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }

  #[inline]
  fn total_live_allocs(&self) -> usize {
    self
      .slab
      .slab_region_live_allocs()
      .saturating_add(self.tlsf.live_allocs())
      .saturating_add(self.huge_live_allocs)
      .saturating_add(self.counts.fallback_live_allocs)
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn stats(&self) -> ArenaStats {
    let slab_stats = self.slab.stats();
    let tlsf_stats = self.tlsf.stats();
    let region_live_allocs = slab_stats
      .live_slots()
      .saturating_add(self.tlsf.live_allocs())
      .saturating_add(self.huge_live_allocs);
    let internal_meta = self
      .slab
      .internal_meta_active_bytes()
      .saturating_add(self.tlsf.internal_meta_active_bytes());
    ArenaStats {
      pool: build_pool_stats(&self.region, &self.pool, internal_meta),
      epoch: None,
      tlsf: Some(tlsf_stats),
      slab: Some(slab_stats),
      region_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      sync: None,
      metrics: self.counts.metrics.snapshot(),
    }
  }

  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    let returned = self
      .slab
      .purge_to_pool(&mut self.pool)
      .saturating_add(self.tlsf.purge_to_pool(&mut self.pool));
    finish_pool_purge(
      &self.region,
      &self.pool,
      returned,
      mode,
      &mut self.counts.diagnostics,
    )
  }

  #[inline(always)]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    if let Ok(block) = self.slab.allocate(&mut self.pool, layout, zeroed) {
      return Ok(block);
    }
    self.allocate_non_slab(layout, zeroed)
  }

  #[inline]
  unsafe fn live_block_phys_len(&self, addr: usize, _old: Layout) -> usize {
    match self.pool.owner_for_addr(addr) {
      // SAFETY: `pid` identifies the live slab page owning `addr`.
      Some(PageOwner::SmallSlab(pid)) => unsafe { self.slab.live_slot_size_by_id(pid) },
      // SAFETY: `addr` identifies a live TLSF block in `self.tlsf`.
      Some(PageOwner::TlsfSpan(_)) => unsafe { self.tlsf.usable_len(addr) },
      Some(PageOwner::HugeSpan { count, .. }) => granules_to_bytes(count, P).unwrap_or(0),
      _ => 0,
    }
  }

  #[inline(always)]
  unsafe fn deallocate_region(&mut self, addr: usize, _old: Layout) -> bool {
    let Some((granule, entry)) = self.pool.page_entry_for_addr(addr) else {
      return false;
    };
    if let Some(pid) = entry.slab_id() {
      // SAFETY: `pid` came from `PageMapEntry::SmallSlab(pid)` for this live slot.
      unsafe { self.slab.deallocate_with_id(&mut self.pool, pid, addr) };
      return false;
    }
    // SAFETY: `entry` is the non-slab `PageMap` entry at `granule` for live block `addr`.
    unsafe { self.deallocate_non_slab(granule, entry, addr) };
    false
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    let (granule, entry) = self.pool.page_entry_for_addr(addr)?;
    if let Some(pid) = entry.slab_id() {
      // SAFETY: `pid` names the live slab page owning `addr`.
      return unsafe {
        self
          .slab
          .resize_in_place_by_id(pid, addr, old, new, kind == Resize::GrowZeroed)
      }
      .map(|b| (b, false));
    }
    // SAFETY: `entry` is the non-slab `PageMap` entry at `granule` for live block `addr`.
    unsafe { self.resize_in_place_non_slab(granule, entry, addr, old, new, kind) }
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> SlabBackend for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
  fn set_slab_empty_page_cache_limit(&mut self, limit: usize) {
    self.slab.set_empty_page_cache_limit(&mut self.pool, limit);
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> TlsfCompositeBackend for LocalSlabTlsfInner<'_, C, T, TP, P, S, O, M>
{
  fn set_tlsf_empty_span_cache_limit(&mut self, limit: usize) {
    let _ = self.tlsf.set_empty_span_cache_limit(&mut self.pool, limit);
  }
}

/// Composite dual-view TLSF + HugeSpan and Epoch backend sharing one `GranuleSpanPool`.
///
/// Primary allocations route `HugeSpan` (if `>= huge_direct_threshold`) -> `Tlsf` -> `OomPolicy`,
/// while epoch-view allocations route `Epoch` -> `OomPolicy`. Both views deallocate uniformly via
/// `PageMap`, and cross-view relocations target the called handle's view.
#[repr(C)]
pub struct LocalTlsfEpochInner<
  'a,
  TP: TlsfProfile = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  epoch: EpochCore<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
  region: Region<'a>,
  huge_direct_threshold: usize,
  huge_live_allocs: usize,
  zero_on_free: bool,
  _policy: PhantomData<O>,
  counts: Accounting<M::Storage>,
  pool: GranuleSpanPool<PAGE_SHIFT>,
  tlsf: CompositeTlsf<TP, PAGE_SHIFT>,
}

impl<
  'a,
  TP: TlsfProfile,
  const P: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalTlsfEpochInner<'a, TP, P, TL, AR, O, M>
{
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let span_g = opts.tlsf().validate_composite_span::<P, TP>()?;
    let tlsf_min = CompositeTlsf::<TP, P>::min_data_granules(span_g)?;
    let epoch_min = EpochCore::<P, TL, AR>::min_data_granules(opts.epoch())?;
    let minimum = tlsf_min
      .checked_add(epoch_min)
      .ok_or(InitError::CapacityTooSmall)?;
    let layout = MetadataLayout::new::<P>(region.usable_len, 2)?;
    if (layout.num_data_granules() as usize) < minimum {
      return Err(InitError::CapacityTooSmall);
    }
    region.initialize(layout.metadata_reserved_bytes, opts.memory())?;
    // SAFETY: Capacity was validated against this exact window and its prefix was just zeroed.
    let mut pool = unsafe {
      GranuleSpanPool::<P>::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    let zero_on_free = opts.memory().zero_on_free();
    // SAFETY: Directory 0 belongs exclusively to `tlsf` in this fresh pool.
    let tlsf = match unsafe {
      CompositeTlsf::new(
        &pool,
        0,
        opts.tlsf(),
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    } {
      Ok(tlsf) => tlsf,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_init_err(&region);
        return Err(err);
      }
    };
    // SAFETY: Directory 1 belongs exclusively to `epoch` in this fresh pool.
    let epoch =
      match unsafe { EpochCore::new_with_directory(&mut pool, 1, opts.epoch(), zero_on_free) } {
        Ok(epoch) => epoch,
        Err(err) => {
          #[cfg(rarena_asan_poison)]
          unpoison_owned_on_init_err(&region);
          return Err(err);
        }
      };
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      epoch,
      region,
      huge_direct_threshold: rounded_huge_threshold::<P>(opts.tlsf().huge_direct_threshold()),
      huge_live_allocs: 0,
      zero_on_free,
      _policy: PhantomData,
      counts,
      pool,
      tlsf,
    })
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_epoch_cold(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: Caller guarantees `addr` and `old` identify a live region block outside active epoch.
    unsafe { self.deallocate_region(addr, old) }
  }

  #[cold]
  #[inline(never)]
  unsafe fn resize_in_place_epoch_cold(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    match self.pool.owner_for_addr(addr)? {
      PageOwner::TlsfSpan(_) => {
        // SAFETY: `addr` names a live TLSF block fitting `old`.
        unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }.map(|b| (b, false))
      }
      PageOwner::HugeSpan { start, .. } => {
        // SAFETY: `start` names the live `HugeSpan` at `addr` fitting `old`.
        unsafe {
          self.pool.resize_huge_in_place(
            start,
            old,
            new,
            kind == Resize::GrowZeroed,
            self.zero_on_free,
          )
        }
        .map(|b| (b, false))
      }
      PageOwner::SmallSlab(_) | PageOwner::BumpEpoch(_) => None,
    }
  }
}

#[cfg(rarena_asan_poison)]
impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  Drop for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: The last owner has exclusive access to this still-backed window.
      unsafe { super::granule::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  sealed::Sealed for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  LocalArenaBackend for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  LocalEpochBackend for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  LocalTlsfCompositeBackend for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  Backend for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
  type Tracker = M::Storage;

  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate_tlsf_epoch::<P, TP>()?;
    let region = Region::try_new(opts.memory(), granule_size(P))?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }

  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }

  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }

  #[inline]
  fn total_live_allocs(&self) -> usize {
    self
      .tlsf
      .live_allocs()
      .saturating_add(self.huge_live_allocs)
      .saturating_add(self.epoch.epoch_region_live_allocs())
      .saturating_add(self.counts.fallback_live_allocs)
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn stats(&self) -> ArenaStats {
    let epoch_stats = self.epoch.stats(&self.pool);
    let tlsf_stats = self.tlsf.stats();
    let region_live_allocs = self
      .tlsf
      .live_allocs()
      .saturating_add(self.huge_live_allocs)
      .saturating_add(epoch_stats.epoch_region_live_allocs());
    let internal_meta = self
      .tlsf
      .internal_meta_active_bytes()
      .saturating_add(self.epoch.internal_meta_active_bytes());
    ArenaStats {
      pool: build_pool_stats(&self.region, &self.pool, internal_meta),
      epoch: Some(epoch_stats),
      tlsf: Some(tlsf_stats),
      slab: None,
      region_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      sync: None,
      metrics: self.counts.metrics.snapshot(),
    }
  }

  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    let returned = self
      .tlsf
      .purge_to_pool(&mut self.pool)
      .saturating_add(self.epoch.purge_to_pool(&mut self.pool));
    finish_pool_purge(
      &self.region,
      &self.pool,
      returned,
      mode,
      &mut self.counts.diagnostics,
    )
  }

  #[inline]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() >= self.huge_direct_threshold
      && let Ok(block) = self.pool.alloc_huge(layout, zeroed)
    {
      self.huge_live_allocs += 1;
      return Ok(block);
    }
    self.tlsf.allocate(&mut self.pool, layout, zeroed)
  }

  #[inline(always)]
  fn allocate_epoch_region(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if zeroed {
      self.epoch.allocate_zeroed(&mut self.pool, layout)
    } else {
      self.epoch.allocate(&mut self.pool, layout)
    }
  }

  #[inline]
  unsafe fn live_block_phys_len(&self, addr: usize, old: Layout) -> usize {
    match self.pool.owner_for_addr(addr) {
      // SAFETY: `addr` names a live TLSF block in `self.tlsf`.
      Some(PageOwner::TlsfSpan(_)) => unsafe { self.tlsf.usable_len(addr) },
      Some(PageOwner::HugeSpan { count, .. }) => granules_to_bytes(count, P).unwrap_or(0),
      Some(PageOwner::BumpEpoch(_)) => old.size(),
      _ => 0,
    }
  }

  #[inline]
  unsafe fn deallocate_region(&mut self, addr: usize, old: Layout) -> bool {
    match self.pool.owner_for_addr(addr) {
      Some(PageOwner::TlsfSpan(id)) => {
        // SAFETY: `id` came from `PageMapEntry::TlsfSpan(id)` for this live block.
        unsafe { self.tlsf.deallocate_with_id(&mut self.pool, id, addr) };
        false
      }
      Some(PageOwner::HugeSpan { start, count }) => {
        // SAFETY: `[start, start + count)` is the live `HugeSpan` starting at `addr`.
        unsafe { self.pool.deallocate_huge(start, count, self.zero_on_free) };
        self.huge_live_allocs -= 1;
        false
      }
      Some(PageOwner::BumpEpoch(_)) => {
        // SAFETY: `addr` and `old` identify a live epoch block in `self.pool`.
        unsafe { self.epoch.deallocate_addr(&mut self.pool, addr, old) }
      }
      _ => false,
    }
  }

  #[inline(always)]
  unsafe fn deallocate_epoch_region(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: Active chunk span is disjoint from all TLSF, HugeSpan, and inactive epoch spans.
    if let Some(rewound) = unsafe { self.epoch.try_deallocate_active(addr, old) } {
      return rewound;
    }
    // SAFETY: Not in active epoch chunk; dispatch out-of-line via unified PageMap.
    unsafe { self.deallocate_epoch_cold(addr, old) }
  }

  #[inline]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    match self.pool.owner_for_addr(addr)? {
      PageOwner::TlsfSpan(_) => {
        // SAFETY: `addr` names a live TLSF block fitting `old`.
        unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }.map(|b| (b, false))
      }
      PageOwner::HugeSpan { start, .. } => {
        // SAFETY: `start` names the live `HugeSpan` at `addr` fitting `old`.
        unsafe {
          self.pool.resize_huge_in_place(
            start,
            old,
            new,
            kind == Resize::GrowZeroed,
            self.zero_on_free,
          )
        }
        .map(|b| (b, false))
      }
      PageOwner::BumpEpoch(_) => {
        // SAFETY: `addr` names a live epoch block fitting `old`.
        unsafe {
          self
            .epoch
            .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
        }
        .map(|b| (b, true))
      }
      PageOwner::SmallSlab(_) => None,
    }
  }

  #[inline(always)]
  unsafe fn resize_in_place_epoch(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: Active tail check is disjoint from all TLSF and HugeSpan spans.
    if let Some(block) = unsafe {
      self
        .epoch
        .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
    } {
      return Some((block, true));
    }
    // SAFETY: Not at active epoch tail; dispatch cross-engine resize out-of-line.
    unsafe { self.resize_in_place_epoch_cold(addr, old, new, kind) }
  }
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  EpochBackend for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
  }

  fn reset_idle(&mut self) {
    self.epoch.reset_idle(&mut self.pool);
  }

  fn try_reset_all(&mut self) -> Result<(), ResetError> {
    self.epoch.try_reset_all(&mut self.pool)
  }
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  TlsfCompositeBackend for LocalTlsfEpochInner<'_, TP, P, TL, AR, O, M>
{
  fn set_tlsf_empty_span_cache_limit(&mut self, limit: usize) {
    let _ = self.tlsf.set_empty_span_cache_limit(&mut self.pool, limit);
  }
}

/// Composite dual-view Slab and Epoch backend sharing one `GranuleSpanPool`.
///
/// Primary allocations route strictly `Slab` (if fits) -> `OomPolicy` and never fall through into
/// `Epoch`. Epoch-view allocations route `Epoch` -> `OomPolicy`. Both views deallocate uniformly
/// via `PageMap`, and cross-view relocations target the called handle's view.
#[repr(C)]
pub struct LocalSlabEpochInner<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  epoch: EpochCore<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
  region: Region<'a>,
  _policy: PhantomData<O>,
  counts: Accounting<M::Storage>,
  pool: GranuleSpanPool<PAGE_SHIFT>,
  slab: SlabCore<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabEpochInner<'a, C, T, P, S, TL, AR, O, M>
{
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let slab_min = SlabCore::<C, T, P, S>::min_data_granules()?;
    let epoch_min = EpochCore::<P, TL, AR>::min_data_granules(opts.epoch())?;
    let minimum = slab_min
      .checked_add(epoch_min)
      .ok_or(InitError::CapacityTooSmall)?;
    let layout = MetadataLayout::new::<P>(region.usable_len, 2)?;
    if (layout.num_data_granules() as usize) < minimum {
      return Err(InitError::CapacityTooSmall);
    }
    region.initialize(layout.metadata_reserved_bytes, opts.memory())?;
    // SAFETY: Capacity was validated against this exact window and its prefix was just zeroed.
    let mut pool = unsafe {
      GranuleSpanPool::<P>::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    let zero_on_free = opts.memory().zero_on_free();
    // SAFETY: Directory 0 belongs exclusively to `slab` in this fresh pool.
    let slab = match unsafe {
      SlabCore::new_with_directory(
        &pool,
        0,
        opts.slab(),
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    } {
      Ok(slab) => slab,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_init_err(&region);
        return Err(err);
      }
    };
    // SAFETY: Directory 1 belongs exclusively to `epoch` in this fresh pool.
    let epoch =
      match unsafe { EpochCore::new_with_directory(&mut pool, 1, opts.epoch(), zero_on_free) } {
        Ok(epoch) => epoch,
        Err(err) => {
          #[cfg(rarena_asan_poison)]
          unpoison_owned_on_init_err(&region);
          return Err(err);
        }
      };
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      epoch,
      region,
      _policy: PhantomData,
      counts,
      pool,
      slab,
    })
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_non_slab(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
  ) -> bool {
    if matches!(entry.owner(granule), Some(PageOwner::BumpEpoch(_))) {
      // SAFETY: `addr` and `old` identify a live epoch block in `self.pool`.
      unsafe { self.epoch.deallocate_addr(&mut self.pool, addr, old) }
    } else {
      false
    }
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_epoch_cold(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: Caller guarantees `addr` and `old` identify a live region block outside active epoch.
    unsafe { self.deallocate_region(addr, old) }
  }

  #[cold]
  #[inline(never)]
  unsafe fn resize_in_place_epoch_cold(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    if let Some(PageOwner::SmallSlab(pid)) = self.pool.owner_for_addr(addr) {
      // SAFETY: `pid` names the live slab page owning `addr`.
      return unsafe {
        self
          .slab
          .resize_in_place_by_id(pid, addr, old, new, kind == Resize::GrowZeroed)
      }
      .map(|b| (b, false));
    }
    None
  }
}

#[cfg(rarena_asan_poison)]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Drop for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: The last owner has exclusive access to this still-backed window.
      unsafe { super::granule::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> sealed::Sealed for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalArenaBackend for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabBackend for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalEpochBackend for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Backend for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
  type Tracker = M::Storage;

  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate_slab_epoch::<P, S>()?;
    let region = Region::try_new(opts.memory(), granule_size(P))?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.slab.zero_on_free()
  }

  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }

  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }

  #[inline]
  fn total_live_allocs(&self) -> usize {
    self
      .slab
      .slab_region_live_allocs()
      .saturating_add(self.epoch.epoch_region_live_allocs())
      .saturating_add(self.counts.fallback_live_allocs)
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn stats(&self) -> ArenaStats {
    let slab_stats = self.slab.stats();
    let epoch_stats = self.epoch.stats(&self.pool);
    let region_live_allocs = slab_stats
      .live_slots()
      .saturating_add(epoch_stats.epoch_region_live_allocs());
    let internal_meta = self
      .slab
      .internal_meta_active_bytes()
      .saturating_add(self.epoch.internal_meta_active_bytes());
    ArenaStats {
      pool: build_pool_stats(&self.region, &self.pool, internal_meta),
      epoch: Some(epoch_stats),
      tlsf: None,
      slab: Some(slab_stats),
      region_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      sync: None,
      metrics: self.counts.metrics.snapshot(),
    }
  }

  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    let returned = self
      .slab
      .purge_to_pool(&mut self.pool)
      .saturating_add(self.epoch.purge_to_pool(&mut self.pool));
    finish_pool_purge(
      &self.region,
      &self.pool,
      returned,
      mode,
      &mut self.counts.diagnostics,
    )
  }

  #[inline(always)]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    // Non-fitting sizes must never route into the epoch engine on the primary view.
    self.slab.allocate(&mut self.pool, layout, zeroed)
  }

  #[inline(always)]
  fn allocate_epoch_region(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if zeroed {
      self.epoch.allocate_zeroed(&mut self.pool, layout)
    } else {
      self.epoch.allocate(&mut self.pool, layout)
    }
  }

  #[inline]
  unsafe fn live_block_phys_len(&self, addr: usize, old: Layout) -> usize {
    match self.pool.owner_for_addr(addr) {
      // SAFETY: `pid` identifies the live slab page owning `addr`.
      Some(PageOwner::SmallSlab(pid)) => unsafe { self.slab.live_slot_size_by_id(pid) },
      Some(PageOwner::BumpEpoch(_)) => old.size(),
      _ => 0,
    }
  }

  #[inline(always)]
  unsafe fn deallocate_region(&mut self, addr: usize, old: Layout) -> bool {
    let Some((granule, entry)) = self.pool.page_entry_for_addr(addr) else {
      return false;
    };
    if let Some(pid) = entry.slab_id() {
      // SAFETY: `pid` came from `PageMapEntry::SmallSlab(pid)` for this live slot.
      unsafe { self.slab.deallocate_with_id(&mut self.pool, pid, addr) };
      return false;
    }
    // SAFETY: `entry` is the non-slab `PageMap` entry at `granule` for live block `addr`.
    unsafe { self.deallocate_non_slab(granule, entry, addr, old) }
  }

  #[inline(always)]
  unsafe fn deallocate_epoch_region(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: Active chunk span is disjoint from all slab and inactive epoch spans.
    if let Some(rewound) = unsafe { self.epoch.try_deallocate_active(addr, old) } {
      return rewound;
    }
    // SAFETY: Not in active epoch chunk; dispatch out-of-line via unified PageMap.
    unsafe { self.deallocate_epoch_cold(addr, old) }
  }

  #[inline]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    match self.pool.owner_for_addr(addr)? {
      PageOwner::SmallSlab(pid) => {
        // SAFETY: `pid` names the live slab page owning `addr`.
        unsafe {
          self
            .slab
            .resize_in_place_by_id(pid, addr, old, new, kind == Resize::GrowZeroed)
        }
        .map(|b| (b, false))
      }
      PageOwner::BumpEpoch(_) => {
        // SAFETY: `addr` names a live epoch block fitting `old`.
        unsafe {
          self
            .epoch
            .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
        }
        .map(|b| (b, true))
      }
      PageOwner::TlsfSpan(_) | PageOwner::HugeSpan { .. } => None,
    }
  }

  #[inline(always)]
  unsafe fn resize_in_place_epoch(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: Active tail check is disjoint from all slab pages.
    if let Some(block) = unsafe {
      self
        .epoch
        .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
    } {
      return Some((block, true));
    }
    // SAFETY: Not at active epoch tail; dispatch cross-engine resize out-of-line.
    unsafe { self.resize_in_place_epoch_cold(addr, old, new, kind) }
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SlabBackend for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
  fn set_slab_empty_page_cache_limit(&mut self, limit: usize) {
    self.slab.set_empty_page_cache_limit(&mut self.pool, limit);
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> EpochBackend for LocalSlabEpochInner<'_, C, T, P, S, TL, AR, O, M>
{
  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
  }

  fn reset_idle(&mut self) {
    self.epoch.reset_idle(&mut self.pool);
  }

  fn try_reset_all(&mut self) -> Result<(), ResetError> {
    self.epoch.try_reset_all(&mut self.pool)
  }
}

/// Full hybrid dual-view backend combining Slab, direct HugeSpan, composite TLSF, and Epoch over
/// one shared `GranuleSpanPool`.
///
/// Primary allocations route `Slab` (if fits) -> `HugeSpan` (if `>= huge_direct_threshold`) ->
/// `Tlsf` -> `OomPolicy`, while epoch-view allocations route `Epoch` -> `OomPolicy`. Both views
/// dispatch deallocations and in-place resizes across all four `PageMap` owners plus `Global`,
/// and cross-view relocations route into the called handle's view.
#[repr(C)]
pub struct LocalHybridInner<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  TP: TlsfProfile = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  epoch: EpochCore<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
  region: Region<'a>,
  huge_direct_threshold: usize,
  huge_live_allocs: usize,
  zero_on_free: bool,
  _policy: PhantomData<O>,
  counts: Accounting<M::Storage>,
  pool: GranuleSpanPool<PAGE_SHIFT>,
  slab: SlabCore<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
  tlsf: CompositeTlsf<TP, PAGE_SHIFT>,
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalHybridInner<'a, C, T, TP, P, S, TL, AR, O, M>
{
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let span_g = opts.tlsf().validate_composite_span::<P, TP>()?;
    let slab_min = SlabCore::<C, T, P, S>::min_data_granules()?;
    let tlsf_min = CompositeTlsf::<TP, P>::min_data_granules(span_g)?;
    let epoch_min = EpochCore::<P, TL, AR>::min_data_granules(opts.epoch())?;
    let minimum = slab_min
      .checked_add(tlsf_min)
      .and_then(|v| v.checked_add(epoch_min))
      .ok_or(InitError::CapacityTooSmall)?;
    let layout = MetadataLayout::new::<P>(region.usable_len, 3)?;
    if (layout.num_data_granules() as usize) < minimum {
      return Err(InitError::CapacityTooSmall);
    }
    region.initialize(layout.metadata_reserved_bytes, opts.memory())?;
    // SAFETY: Capacity was validated against this exact window and its prefix was just zeroed.
    let mut pool = unsafe {
      GranuleSpanPool::<P>::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    let zero_on_free = opts.memory().zero_on_free();
    // SAFETY: Directory 0 belongs exclusively to `slab` in this fresh pool.
    let slab = match unsafe {
      SlabCore::new_with_directory(
        &pool,
        0,
        opts.slab(),
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    } {
      Ok(slab) => slab,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_init_err(&region);
        return Err(err);
      }
    };
    // SAFETY: Directory 1 belongs exclusively to `tlsf` in this fresh pool.
    let tlsf = match unsafe {
      CompositeTlsf::new(
        &pool,
        1,
        opts.tlsf(),
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    } {
      Ok(tlsf) => tlsf,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_init_err(&region);
        return Err(err);
      }
    };
    // SAFETY: Directory 2 belongs exclusively to `epoch` in this fresh pool.
    let epoch =
      match unsafe { EpochCore::new_with_directory(&mut pool, 2, opts.epoch(), zero_on_free) } {
        Ok(epoch) => epoch,
        Err(err) => {
          #[cfg(rarena_asan_poison)]
          unpoison_owned_on_init_err(&region);
          return Err(err);
        }
      };
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      epoch,
      region,
      huge_direct_threshold: rounded_huge_threshold::<P>(opts.tlsf().huge_direct_threshold()),
      huge_live_allocs: 0,
      zero_on_free,
      _policy: PhantomData,
      counts,
      pool,
      slab,
      tlsf,
    })
  }

  #[cold]
  #[inline(never)]
  fn allocate_primary_large(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() >= self.huge_direct_threshold
      && let Ok(block) = self.pool.alloc_huge(layout, zeroed)
    {
      self.huge_live_allocs += 1;
      return Ok(block);
    }
    self.tlsf.allocate(&mut self.pool, layout, zeroed)
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_non_slab(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
  ) -> bool {
    match entry.owner(granule) {
      Some(PageOwner::TlsfSpan(id)) => {
        // SAFETY: `id` came from `PageMapEntry::TlsfSpan(id)` for this live block.
        unsafe { self.tlsf.deallocate_with_id(&mut self.pool, id, addr) };
        false
      }
      Some(PageOwner::HugeSpan { start, count }) => {
        // SAFETY: `[start, start + count)` is the live `HugeSpan` starting at `addr`.
        unsafe { self.pool.deallocate_huge(start, count, self.zero_on_free) };
        self.huge_live_allocs -= 1;
        false
      }
      Some(PageOwner::BumpEpoch(_)) => {
        // SAFETY: `addr` and `old` identify a live epoch block in `self.pool`.
        unsafe { self.epoch.deallocate_addr(&mut self.pool, addr, old) }
      }
      _ => false,
    }
  }

  #[inline(never)]
  unsafe fn resize_in_place_non_slab(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    match entry.owner(granule)? {
      PageOwner::TlsfSpan(_) => {
        // SAFETY: `addr` names a live TLSF block fitting `old`.
        unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }.map(|b| (b, false))
      }
      PageOwner::HugeSpan { start, .. } => {
        // SAFETY: `start` names the live `HugeSpan` at `addr` fitting `old`.
        unsafe {
          self.pool.resize_huge_in_place(
            start,
            old,
            new,
            kind == Resize::GrowZeroed,
            self.zero_on_free,
          )
        }
        .map(|b| (b, false))
      }
      PageOwner::BumpEpoch(_) => {
        // SAFETY: `addr` names a live epoch block fitting `old`.
        unsafe {
          self
            .epoch
            .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
        }
        .map(|b| (b, true))
      }
      PageOwner::SmallSlab(_) => None,
    }
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_epoch_cold(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: Caller guarantees `addr` and `old` identify a live region block outside active epoch.
    unsafe { self.deallocate_region(addr, old) }
  }

  #[cold]
  #[inline(never)]
  unsafe fn resize_in_place_epoch_cold(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    match self.pool.owner_for_addr(addr)? {
      PageOwner::SmallSlab(pid) => {
        // SAFETY: `pid` names the live slab page owning `addr`.
        unsafe {
          self
            .slab
            .resize_in_place_by_id(pid, addr, old, new, kind == Resize::GrowZeroed)
        }
        .map(|b| (b, false))
      }
      PageOwner::TlsfSpan(_) => {
        // SAFETY: `addr` names a live TLSF block fitting `old`.
        unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }.map(|b| (b, false))
      }
      PageOwner::HugeSpan { start, .. } => {
        // SAFETY: `start` names the live `HugeSpan` at `addr` fitting `old`.
        unsafe {
          self.pool.resize_huge_in_place(
            start,
            old,
            new,
            kind == Resize::GrowZeroed,
            self.zero_on_free,
          )
        }
        .map(|b| (b, false))
      }
      PageOwner::BumpEpoch(_) => None,
    }
  }
}

#[cfg(rarena_asan_poison)]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Drop for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: The last owner has exclusive access to this still-backed window.
      unsafe { super::granule::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> sealed::Sealed for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalArenaBackend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabBackend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalTlsfCompositeBackend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalEpochBackend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Backend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
  type Tracker = M::Storage;

  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate_hybrid::<P, S, TP>()?;
    let region = Region::try_new(opts.memory(), granule_size(P))?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }

  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }

  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }

  #[inline]
  fn total_live_allocs(&self) -> usize {
    self
      .slab
      .slab_region_live_allocs()
      .saturating_add(self.tlsf.live_allocs())
      .saturating_add(self.huge_live_allocs)
      .saturating_add(self.epoch.epoch_region_live_allocs())
      .saturating_add(self.counts.fallback_live_allocs)
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn stats(&self) -> ArenaStats {
    let slab_stats = self.slab.stats();
    let tlsf_stats = self.tlsf.stats();
    let epoch_stats = self.epoch.stats(&self.pool);
    let region_live_allocs = slab_stats
      .live_slots()
      .saturating_add(self.tlsf.live_allocs())
      .saturating_add(self.huge_live_allocs)
      .saturating_add(epoch_stats.epoch_region_live_allocs());
    let internal_meta = self
      .slab
      .internal_meta_active_bytes()
      .saturating_add(self.tlsf.internal_meta_active_bytes())
      .saturating_add(self.epoch.internal_meta_active_bytes());
    ArenaStats {
      pool: build_pool_stats(&self.region, &self.pool, internal_meta),
      epoch: Some(epoch_stats),
      tlsf: Some(tlsf_stats),
      slab: Some(slab_stats),
      region_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      sync: None,
      metrics: self.counts.metrics.snapshot(),
    }
  }

  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    let returned = self
      .slab
      .purge_to_pool(&mut self.pool)
      .saturating_add(self.tlsf.purge_to_pool(&mut self.pool))
      .saturating_add(self.epoch.purge_to_pool(&mut self.pool));
    finish_pool_purge(
      &self.region,
      &self.pool,
      returned,
      mode,
      &mut self.counts.diagnostics,
    )
  }

  #[inline(always)]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    if let Ok(block) = self.slab.allocate(&mut self.pool, layout, zeroed) {
      return Ok(block);
    }
    self.allocate_primary_large(layout, zeroed)
  }

  #[inline(always)]
  fn allocate_epoch_region(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if zeroed {
      self.epoch.allocate_zeroed(&mut self.pool, layout)
    } else {
      self.epoch.allocate(&mut self.pool, layout)
    }
  }

  #[inline]
  unsafe fn live_block_phys_len(&self, addr: usize, old: Layout) -> usize {
    match self.pool.owner_for_addr(addr) {
      // SAFETY: `pid` identifies the live slab page owning `addr`.
      Some(PageOwner::SmallSlab(pid)) => unsafe { self.slab.live_slot_size_by_id(pid) },
      // SAFETY: `addr` names a live TLSF block in `self.tlsf`.
      Some(PageOwner::TlsfSpan(_)) => unsafe { self.tlsf.usable_len(addr) },
      Some(PageOwner::HugeSpan { count, .. }) => granules_to_bytes(count, P).unwrap_or(0),
      Some(PageOwner::BumpEpoch(_)) => old.size(),
      None => 0,
    }
  }

  #[inline(always)]
  unsafe fn deallocate_region(&mut self, addr: usize, old: Layout) -> bool {
    let Some((granule, entry)) = self.pool.page_entry_for_addr(addr) else {
      return false;
    };
    if let Some(pid) = entry.slab_id() {
      // SAFETY: `pid` came from `PageMapEntry::SmallSlab(pid)` for this live slot.
      unsafe { self.slab.deallocate_with_id(&mut self.pool, pid, addr) };
      return false;
    }
    // SAFETY: `entry` is the non-slab `PageMap` entry at `granule` for live block `addr`.
    unsafe { self.deallocate_non_slab(granule, entry, addr, old) }
  }

  #[inline(always)]
  unsafe fn deallocate_epoch_region(&mut self, addr: usize, old: Layout) -> bool {
    // SAFETY: Active chunk span is disjoint from all slab, TLSF, HugeSpan, and inactive epoch spans.
    if let Some(rewound) = unsafe { self.epoch.try_deallocate_active(addr, old) } {
      return rewound;
    }
    // SAFETY: Not in active epoch chunk; dispatch out-of-line via unified PageMap.
    unsafe { self.deallocate_epoch_cold(addr, old) }
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    let (granule, entry) = self.pool.page_entry_for_addr(addr)?;
    if let Some(pid) = entry.slab_id() {
      // SAFETY: `pid` names the live slab page owning `addr`.
      return unsafe {
        self
          .slab
          .resize_in_place_by_id(pid, addr, old, new, kind == Resize::GrowZeroed)
      }
      .map(|b| (b, false));
    }
    // SAFETY: `entry` is the non-slab `PageMap` entry at `granule` for live block `addr`.
    unsafe { self.resize_in_place_non_slab(granule, entry, addr, old, new, kind) }
  }

  #[inline(always)]
  unsafe fn resize_in_place_epoch(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: Active tail check is disjoint from all slab, TLSF, and HugeSpan spans.
    if let Some(block) = unsafe {
      self
        .epoch
        .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
    } {
      return Some((block, true));
    }
    // SAFETY: Not at active epoch tail; dispatch cross-engine resize out-of-line.
    unsafe { self.resize_in_place_epoch_cold(addr, old, new, kind) }
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SlabBackend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
  fn set_slab_empty_page_cache_limit(&mut self, limit: usize) {
    self.slab.set_empty_page_cache_limit(&mut self.pool, limit);
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> TlsfCompositeBackend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
  fn set_tlsf_empty_span_cache_limit(&mut self, limit: usize) {
    let _ = self.tlsf.set_empty_span_cache_limit(&mut self.pool, limit);
  }
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> EpochBackend for LocalHybridInner<'_, C, T, TP, P, S, TL, AR, O, M>
{
  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
  }

  fn reset_idle(&mut self) {
    self.epoch.reset_idle(&mut self.pool);
  }

  fn try_reset_all(&mut self) -> Result<(), ResetError> {
    self.epoch.try_reset_all(&mut self.pool)
  }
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
    self.backend().counts_mut().diagnostics.take(reentry)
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
      if Self::METRICS_ENABLED {
        counts.metrics.record_fallback_dealloc();
      }
      return;
    }
    let prev_phys = if Self::METRICS_ENABLED {
      // SAFETY: Global blocks were excluded above and the region block is still live.
      unsafe { self.backend().live_block_phys_len(off, old) }
    } else {
      0
    };
    // SAFETY: every live nonzero block under ReturnError is a region block.
    // Under FallbackGlobal we excluded Global blocks above.
    let tail_lifo_hit = if E::EPOCH_VIEW {
      unsafe { self.backend().deallocate_epoch_region(off, old) }
    } else {
      unsafe { self.backend().deallocate_region(off, old) }
    };
    if Self::METRICS_ENABLED {
      let counts = self.backend().counts_mut();
      counts.metrics.record_region_dealloc(prev_phys);
      if tail_lifo_hit {
        counts.metrics.record_tail_lifo_hit();
      }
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
      unsafe { self.backend().deallocate_epoch_region(off, old) }
    } else {
      unsafe { self.backend().deallocate_region(off, old) }
    };
    if fallback {
      let counts = self.backend().counts_mut();
      counts.fallback_live_allocs += 1;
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
      .with_access(None, |access| access.allocate(layout, zeroed))
      .map_err(|_| AllocError)?
  }

  #[inline(always)]
  unsafe fn deallocate_impl(&self, ptr: NonNull<u8>, old: Layout) {
    if old.size() != 0 {
      // SAFETY: the caller supplied a live allocation with a fitting layout.
      let _ = self.with_access(Some(ptr), |access| unsafe { access.deallocate(ptr, old) });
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

/// SPIKE, never merged.
#[cfg(feature = "std")]
#[path = "local/spike.rs"]
pub mod spike;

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
    /// slab pages to `GranuleSpanPool`.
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
    /// spans back into `GranuleSpanPool`.
    pub fn set_tlsf_empty_span_cache_limit(&self, limit: usize) -> Result<(), ControlError> {
      self.with_access(None, |access| {
        access.backend().set_tlsf_empty_span_cache_limit(limit)
      })
    }
  };
}

/// Single-threaded bump arena with epoch retirement and optional tail reuse.
///
/// Allocations live in separate backing storage and survive moves of the arena.
/// Its borrowed view and owned handles share the same allocation domain. Reentrant
/// frees are conservatively retained, so their storage remains live indefinitely.
pub struct LocalEpochArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: LocalCell<LocalEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>,
}

#[cfg(any(feature = "std", feature = "alloc"))]
impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy>
  LocalEpochArena<'static, P, T, R, O, M>
{
  /// Reserve owned storage and acquire the configured initial chunks.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    Ok(Self {
      cell: LocalCell::new(LocalEpochInner::try_owned(opts, OwnerToken(()))?),
    })
  }
}

impl<'a, const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy>
  LocalEpochArena<'a, P, T, R, O, M>
{
  /// Exclusively borrow an uninitialized byte slice for the arena's full lifetime.
  ///
  /// The slice determines capacity. Alignment may discard bytes at either edge.
  /// Locking and huge-page requests are unsupported with borrowed storage.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_external_slice::<P>()?;
    let region = Region::try_from_slice(buf, granule_size(P))?;
    Ok(Self {
      cell: LocalCell::new(LocalEpochInner::build(region, opts)?),
    })
  }

  /// Borrow the same allocator as an epoch view.
  pub fn epoch(&self) -> LocalEpochArenaRef<'_, 'a, P, T, R, O, M> {
    LocalEpochRef { cell: &self.cell }
  }

  /// Move the arena into a shared local handle without moving its backing.
  #[cfg(any(feature = "std", feature = "alloc"))]
  pub fn into_handle(self) -> LocalEpochArenaHandle<'a, P, T, R, O, M> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
  epoch_methods!();
}

impl<'a, const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> LocalOwner
  for LocalEpochArena<'a, P, T, R, O, M>
{
  type Target = LocalEpochInner<'a, P, T, R, O, M>;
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

// SAFETY: single-threaded admission preserves exclusive backend access. Moving
// this owner leaves allocation addresses unchanged. References also implement
// Allocator through core's blanket implementation.
unsafe impl<const P: u32, const T: bool, const R: bool, O: OomPolicy, M: MetricsPolicy> Allocator
  for LocalEpochArena<'_, P, T, R, O, M>
{
  self::allocator_methods!();
}

/// Single-threaded two-level segregated fit allocator over one contiguous span.
///
/// The arena coalesces neighboring free blocks and returns the full usable
/// payload of each allocation. The profile controls block alignment, size
/// limits and the inline free-list tables. It does not require a granule pool.
///
/// For over-aligned requests the bounded search can report exhaustion even
/// if a block in an intermediate size class happens to have suitable alignment.
/// With [`ReturnError`] such a miss returns [`AllocError`].
pub struct LocalTlsfArena<
  'a,
  P: TlsfProfile = DefaultTlsfProfile,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: LocalCell<LocalTlsfInner<'a, P, O, M>>,
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> LocalTlsfArena<'static, P, O, M> {
  /// Reserve owned backing storage and initialize one free TLSF block.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    Ok(Self {
      cell: LocalCell::new(LocalTlsfInner::try_owned(opts, OwnerToken(()))?),
    })
  }
}

impl<'a, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> LocalTlsfArena<'a, P, O, M> {
  /// Exclusively borrow storage for the arena's full lifetime.
  ///
  /// Both edges are aligned inward to [`TlsfProfile::MIN_ALIGN`]. The resulting
  /// span must fit the profile and hold a free block plus its sentinel.
  /// Borrowed storage does not support locking or huge-page requests.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_tlsf_standalone_external_slice()?;
    let region = Region::try_from_slice(buf, P::MIN_ALIGN)?;
    Ok(Self {
      cell: LocalCell::new(LocalTlsfInner::build(region, opts)?),
    })
  }

  /// Move the arena into a cloneable local handle. All existing blocks keep their addresses.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub fn into_handle(self) -> LocalTlsfArenaHandle<'a, P, O, M> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
}

impl<'a, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> LocalOwner
  for LocalTlsfArena<'a, P, O, M>
{
  type Target = LocalTlsfInner<'a, P, O, M>;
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

// SAFETY: every view enters through the same single-threaded guard. The
// backing and all root-relative block offsets survive moves of the owner.
unsafe impl<P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> Allocator
  for LocalTlsfArena<'_, P, O, M>
{
  self::allocator_methods!();
}

/// Single-threaded small-object slab arena backed by `GranuleSpanPool`.
///
/// Requests matching the configured [`SizeClassTable`] are served from uniform per-class slab
/// pages using either [`IntrusiveFreelist`] or [`BitmapTracker`](super::BitmapTracker). Requests
/// that exceed `1 << SMALL_MAX_SHIFT` or require stricter alignment than any configured class
/// satisfy route to `O` ([`ReturnError`] or `FallbackGlobal`).
pub struct LocalSlabArena<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: LocalCell<LocalSlabInner<'a, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>,
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  LocalSlabArena<'static, C, T, P, S, O, M>
{
  /// Reserve owned backing storage and initialize a lazy slab engine.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    Ok(Self {
      cell: LocalCell::new(LocalSlabInner::try_owned(opts, OwnerToken(()))?),
    })
  }
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabArena<'a, C, T, P, S, O, M>
{
  /// Exclusively borrow an uninitialized byte slice for the arena's full lifetime.
  ///
  /// The slice is aligned inward to `1 << PAGE_SHIFT`. Locking and huge-page requests are
  /// unsupported with borrowed storage.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_slab_external_slice::<P, S>()?;
    let region = Region::try_from_slice(buf, granule_size(P))?;
    Ok(Self {
      cell: LocalCell::new(LocalSlabInner::build(region, opts)?),
    })
  }

  /// Move the arena into a cloneable local handle without moving its backing.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub fn into_handle(self) -> LocalSlabArenaHandle<'a, C, T, P, S, O, M> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
  slab_methods!();
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalOwner for LocalSlabArena<'a, C, T, P, S, O, M>
{
  type Target = LocalSlabInner<'a, C, T, P, S, O, M>;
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

// SAFETY: Single-threaded admission preserves exclusive backend access. Moving this
// owner preserves the backing region and every root-derived allocation address.
unsafe impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for LocalSlabArena<'_, C, T, P, S, O, M>
{
  self::allocator_methods!();
}

/// Single-threaded composite arena combining small-object Slab, direct `HugeSpan`, and composite
/// TLSF over one shared `GranuleSpanPool`.
///
/// Allocations route `Slab` (if fits) -> `HugeSpan` (if `>= huge_direct_threshold`) -> `Tlsf` ->
/// `OomPolicy`, with unified `PageMap` dispatch on deallocation and resize.
pub struct LocalSlabTlsfArena<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  TP: TlsfProfile = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: LocalCell<LocalSlabTlsfInner<'a, C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, O, M>>,
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabTlsfArena<'static, C, T, TP, P, S, O, M>
{
  /// Reserve owned backing storage and initialize a lazy composite Slab + TLSF arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    Ok(Self {
      cell: LocalCell::new(LocalSlabTlsfInner::try_owned(opts, OwnerToken(()))?),
    })
  }
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabTlsfArena<'a, C, T, TP, P, S, O, M>
{
  /// Exclusively borrow an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_slab_tlsf_external_slice::<P, S, TP>()?;
    let region = Region::try_from_slice(buf, granule_size(P))?;
    Ok(Self {
      cell: LocalCell::new(LocalSlabTlsfInner::build(region, opts)?),
    })
  }

  /// Move the arena into a cloneable local handle without moving its backing.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub fn into_handle(self) -> LocalSlabTlsfArenaHandle<'a, C, T, TP, P, S, O, M> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
  slab_methods!();
  tlsf_composite_methods!();
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalOwner for LocalSlabTlsfArena<'a, C, T, TP, P, S, O, M>
{
  type Target = LocalSlabTlsfInner<'a, C, T, TP, P, S, O, M>;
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

// SAFETY: Single-threaded admission preserves exclusive backend access across moves.
unsafe impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for LocalSlabTlsfArena<'_, C, T, TP, P, S, O, M>
{
  self::allocator_methods!();
}

/// Single-threaded dual-view arena combining TLSF + direct `HugeSpan` (primary view) and Epoch
/// bump allocation (`.epoch()` view) over one shared `GranuleSpanPool`.
pub struct LocalTlsfEpochArena<
  'a,
  TP: TlsfProfile = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: LocalCell<LocalTlsfEpochInner<'a, TP, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>,
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  LocalTlsfEpochArena<'static, TP, P, TL, AR, O, M>
{
  /// Reserve owned backing storage and initialize a dual-view TLSF + Epoch arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    Ok(Self {
      cell: LocalCell::new(LocalTlsfEpochInner::try_owned(opts, OwnerToken(()))?),
    })
  }
}

impl<
  'a,
  TP: TlsfProfile,
  const P: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalTlsfEpochArena<'a, TP, P, TL, AR, O, M>
{
  /// Exclusively borrow an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_tlsf_epoch_external_slice::<P, TP>()?;
    let region = Region::try_from_slice(buf, granule_size(P))?;
    Ok(Self {
      cell: LocalCell::new(LocalTlsfEpochInner::build(region, opts)?),
    })
  }

  /// Borrow the epoch view sharing this arena's backing pool and admission guard.
  pub fn epoch(&self) -> LocalTlsfEpochArenaRef<'_, 'a, TP, P, TL, AR, O, M> {
    LocalEpochRef { cell: &self.cell }
  }

  /// Move the arena into a cloneable local handle without moving its backing.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub fn into_handle(self) -> LocalTlsfEpochArenaHandle<'a, TP, P, TL, AR, O, M> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
  epoch_methods!();
  tlsf_composite_methods!();
}

impl<
  'a,
  TP: TlsfProfile,
  const P: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalOwner for LocalTlsfEpochArena<'a, TP, P, TL, AR, O, M>
{
  type Target = LocalTlsfEpochInner<'a, TP, P, TL, AR, O, M>;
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

// SAFETY: Single-threaded admission preserves exclusive backend access across moves.
unsafe impl<
  TP: TlsfProfile,
  const P: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for LocalTlsfEpochArena<'_, TP, P, TL, AR, O, M>
{
  self::allocator_methods!();
}

/// Single-threaded dual-view arena combining small-object Slab (primary view) and Epoch bump
/// allocation (`.epoch()` view) over one shared `GranuleSpanPool`.
///
/// Sizes or alignments that do not fit the configured [`SizeClassTable`] route strictly to `O`
/// on the primary view and never spill into `Epoch`.
pub struct LocalSlabEpochArena<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: LocalCell<
    LocalSlabEpochInner<'a, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
  >,
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabEpochArena<'static, C, T, P, S, TL, AR, O, M>
{
  /// Reserve owned backing storage and initialize a dual-view Slab + Epoch arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    Ok(Self {
      cell: LocalCell::new(LocalSlabEpochInner::try_owned(opts, OwnerToken(()))?),
    })
  }
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabEpochArena<'a, C, T, P, S, TL, AR, O, M>
{
  /// Exclusively borrow an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_slab_epoch_external_slice::<P, S>()?;
    let region = Region::try_from_slice(buf, granule_size(P))?;
    Ok(Self {
      cell: LocalCell::new(LocalSlabEpochInner::build(region, opts)?),
    })
  }

  /// Borrow the epoch view sharing this arena's backing pool and admission guard.
  pub fn epoch(&self) -> LocalSlabEpochArenaRef<'_, 'a, C, T, P, S, TL, AR, O, M> {
    LocalEpochRef { cell: &self.cell }
  }

  /// Move the arena into a cloneable local handle without moving its backing.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub fn into_handle(self) -> LocalSlabEpochArenaHandle<'a, C, T, P, S, TL, AR, O, M> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
  slab_methods!();
  epoch_methods!();
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalOwner for LocalSlabEpochArena<'a, C, T, P, S, TL, AR, O, M>
{
  type Target = LocalSlabEpochInner<'a, C, T, P, S, TL, AR, O, M>;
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

// SAFETY: Single-threaded admission preserves exclusive backend access across moves.
unsafe impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for LocalSlabEpochArena<'_, C, T, P, S, TL, AR, O, M>
{
  self::allocator_methods!();
}

/// Full single-threaded hybrid dual-view arena combining small-object Slab, direct `HugeSpan`,
/// composite TLSF, and Epoch bump allocation over one shared `GranuleSpanPool`.
///
/// Primary allocations route `Slab` (if fits) -> `HugeSpan` (if `>= huge_direct_threshold`) ->
/// `Tlsf` -> `OomPolicy`, while `.epoch()` routes `Epoch` -> `OomPolicy`. Both views dispatch
/// deallocations and in-place resizes across all four `PageMap` owners plus `Global`, and
/// cross-view relocations target the called handle's view.
pub struct LocalHybridArena<
  'a,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  TP: TlsfProfile = DefaultTlsfProfile,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: LocalCell<
    LocalHybridInner<'a, C, T, TP, PAGE_SHIFT, SMALL_MAX_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>,
  >,
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalHybridArena<'static, C, T, TP, P, S, TL, AR, O, M>
{
  /// Reserve owned backing storage and initialize a full hybrid dual-view arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    Ok(Self {
      cell: LocalCell::new(LocalHybridInner::try_owned(opts, OwnerToken(()))?),
    })
  }
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalHybridArena<'a, C, T, TP, P, S, TL, AR, O, M>
{
  /// Exclusively borrow an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_hybrid_external_slice::<P, S, TP>()?;
    let region = Region::try_from_slice(buf, granule_size(P))?;
    Ok(Self {
      cell: LocalCell::new(LocalHybridInner::build(region, opts)?),
    })
  }

  /// Borrow the epoch view sharing this arena's backing pool and admission guard.
  pub fn epoch(&self) -> LocalHybridRef<'_, 'a, C, T, TP, P, S, TL, AR, O, M> {
    LocalEpochRef { cell: &self.cell }
  }

  /// Move the arena into a cloneable local handle without moving its backing.
  #[cfg(any(feature = "std", feature = "alloc"))]
  #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
  pub fn into_handle(self) -> LocalHybridHandle<'a, C, T, TP, P, S, TL, AR, O, M> {
    LocalHandle {
      cell: Rc::new(self.cell),
    }
  }

  control_methods!();
  slab_methods!();
  tlsf_composite_methods!();
  epoch_methods!();
}

impl<
  'a,
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalOwner for LocalHybridArena<'a, C, T, TP, P, S, TL, AR, O, M>
{
  type Target = LocalHybridInner<'a, C, T, TP, P, S, TL, AR, O, M>;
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

// SAFETY: Single-threaded admission preserves exclusive backend access across moves.
unsafe impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for LocalHybridArena<'_, C, T, TP, P, S, TL, AR, O, M>
{
  self::allocator_methods!();
}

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
impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabTlsfArena<'_, C, T, TP, P, S, O, M>
{
  pub(crate) fn verify_invariants(&mut self) {
    let inner = self.cell.inner.get_mut();
    inner.slab.verify_invariants(&inner.pool);
    // SAFETY: Exclusive owner access keeps the TLSF index and its spans stable.
    let tlsf_live = unsafe { super::tlsf::verify_composite_invariants(&inner.tlsf, &inner.pool) };
    assert_eq!(inner.tlsf.live_allocs(), tlsf_live);
    assert_eq!(inner.huge_live_allocs, inner.pool.huge_span_count());
  }
}

#[cfg(test)]
impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  LocalTlsfEpochArena<'_, TP, P, TL, AR, O, M>
{
  pub(crate) fn verify_invariants(&mut self) {
    let inner = self.cell.inner.get_mut();
    // SAFETY: Exclusive owner access keeps the TLSF index and its spans stable.
    let tlsf_live = unsafe { super::tlsf::verify_composite_invariants(&inner.tlsf, &inner.pool) };
    assert_eq!(inner.tlsf.live_allocs(), tlsf_live);
    assert_eq!(inner.huge_live_allocs, inner.pool.huge_span_count());
  }
}

#[cfg(test)]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalSlabEpochArena<'_, C, T, P, S, TL, AR, O, M>
{
  pub(crate) fn verify_invariants(&mut self) {
    let inner = self.cell.inner.get_mut();
    inner.slab.verify_invariants(&inner.pool);
    assert_eq!(inner.pool.huge_span_count(), 0);
  }
}

#[cfg(test)]
impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> LocalHybridArena<'_, C, T, TP, P, S, TL, AR, O, M>
{
  pub(crate) fn verify_invariants(&mut self) {
    let inner = self.cell.inner.get_mut();
    inner.slab.verify_invariants(&inner.pool);
    // SAFETY: Exclusive owner access keeps the TLSF index and its spans stable.
    let tlsf_live = unsafe { super::tlsf::verify_composite_invariants(&inner.tlsf, &inner.pool) };
    assert_eq!(inner.tlsf.live_allocs(), tlsf_live);
    assert_eq!(inner.huge_live_allocs, inner.pool.huge_span_count());
  }
}

#[cfg(test)]
impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, O: OomPolicy, M: MetricsPolicy>
  LocalSlabArena<'_, C, T, P, S, O, M>
{
  pub(crate) fn verify_invariants(&mut self) {
    let inner = self.cell.inner.get_mut();
    inner.slab.verify_invariants(&inner.pool);
  }
}

#[cfg(test)]
impl<P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> LocalTlsfArena<'_, P, O, M> {
  pub(crate) fn verify_invariants(&mut self) {
    let inner = self.cell.inner.get_mut();
    let (root, len) = inner.bounds();
    // SAFETY: exclusive owner access keeps the index and its span stable.
    // The walker inspects only metadata, including while users own payloads.
    let live = unsafe { super::tlsf::verify_standalone_invariants(&inner.core, root, len) };
    assert_eq!(inner.region_live_allocs, live);
  }
}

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
