//! SPIKE, never merged. One shared composite over engines that may be absent.
//!
//! The arena core stays today's `SyncCell` with its critical sections in closures. What is new is
//! one shard and one backend in the place of seven of each. The engines keep their constant
//! parameters, so a hidden trait names them for a configuration.
#![allow(missing_docs, private_interfaces, private_bounds)]
#![allow(
  clippy::missing_safety_doc,
  clippy::undocumented_unsafe_blocks,
  clippy::result_large_err,
  clippy::too_many_arguments
)]

use core::ops::Range;

use super::{
  super::local::spike::{
    Absent, Config, Epoch, EpochAccess, HasEpoch, HasSlab, HasTlsf, Hybrid, OnExhausted, Slab,
    SlabEpoch, SlabTlsf, Tlsf, TlsfEpoch, assert_config, bridge::Params,
  },
  *,
};

type Block = Result<NonNull<[u8]>, ShardAllocErr>;

/// Where a shard's engine lives.
#[derive(Clone, Copy)]
pub struct Place {
  directory: Option<NonNull<AtomicPtr<u8>>>,
  pagemap: NonNull<AtomicU64>,
  root: NonNull<u8>,
  meta_bytes: usize,
  granules: u32,
  usable_len: usize,
}

/// One engine of a shard, or its absence. The defaults refuse.
pub trait SyncEngine<P: SyncPoolOps>: Send + Sized {
  const PRESENT: bool = false;

  fn min_granules(_opts: &Options) -> Result<usize, InitError> {
    Ok(0)
  }
  fn build(at: Place, opts: &Options) -> Result<Self, InitError>;

  #[inline(always)]
  fn try_cached(&mut self, _layout: Layout, _zeroed: bool) -> Block {
    Err(ShardAllocErr::NotEligible)
  }
  #[inline(always)]
  fn fresh(
    &mut self,
    _pool: &SyncLock<P>,
    _generation: u32,
    _shard: u16,
    _layout: Layout,
    _zeroed: bool,
  ) -> Block {
    Err(ShardAllocErr::NotEligible)
  }
  #[inline(always)]
  fn bump(
    &mut self,
    _pool: &SyncLock<P>,
    _next: &AtomicU64,
    _generation: u32,
    _shard: u16,
    _layout: Layout,
    _zeroed: bool,
  ) -> Block {
    Err(ShardAllocErr::NotEligible)
  }
  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    _pool: &SyncLock<P>,
    _limit: &AtomicUsize,
    _id: u32,
    _addr: usize,
  ) -> usize {
    0
  }
  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, _addr: usize, _old: Layout) -> Option<bool> {
    None
  }
  #[inline(always)]
  unsafe fn deallocate_inactive(
    &mut self,
    _pool: &SyncLock<P>,
    _id: u32,
    _addr: usize,
    _old: Layout,
  ) {
  }
  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, _addr: usize) -> usize {
    0
  }
  #[inline(always)]
  unsafe fn resize_slot(
    &self,
    _id: u32,
    _addr: usize,
    _old: Layout,
    _new: Layout,
    _zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    None
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    _addr: usize,
    _old: Layout,
    _new: Layout,
    _kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    None
  }
  fn trim(&mut self, _pool: &SyncLock<P>, _limit: usize) -> usize {
    0
  }
  fn advance_epoch(&mut self, _pool: &SyncLock<P>) {}
  fn reset_idle(&mut self, _pool: &SyncLock<P>) {}
  fn commit_reset_all(&mut self, _pool: &SyncLock<P>, _abandoned: bool) {}
  fn purge_active(&mut self, _pool: &SyncLock<P>) -> usize {
    0
  }
  fn scavenge_all(&mut self, _pool: &SyncLock<P>) -> usize {
    0
  }
  fn sweep_all(&mut self, _pool: &SyncLock<P>) {}
  fn live_allocs(&self) -> usize {
    0
  }
  fn is_empty(&self) -> bool {
    true
  }
  fn add_slab_stats(&self, _out: &mut SlabStats) {}
  fn add_tlsf_stats(&self, _out: &mut TlsfStats) {}
  fn add_epoch_stats(&self, _out: &mut EpochStats) -> usize {
    0
  }
}

impl<P: SyncPoolOps> SyncEngine<P> for Absent {
  fn build(_at: Place, _opts: &Options) -> Result<Self, InitError> {
    Ok(Self)
  }
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32> SyncEngine<PoolState<P>>
  for SyncSlabShard<C, T, P, S>
{
  const PRESENT: bool = true;

  fn min_granules(_opts: &Options) -> Result<usize, InitError> {
    SlabCore::<C, T, P, S>::min_data_granules()
  }
  fn build(at: Place, opts: &Options) -> Result<Self, InitError> {
    let directory = at.directory.ok_or(InitError::InvalidOptions)?;
    Ok(Self::new(directory, at.root, opts.memory().zero_on_free()))
  }
  #[inline(always)]
  fn try_cached(&mut self, layout: Layout, zeroed: bool) -> Block {
    self.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn fresh(
    &mut self,
    pool: &SyncLock<PoolState<P>>,
    generation: u32,
    shard: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Block {
    self.allocate_fresh(pool, generation, shard, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    pool: &SyncLock<PoolState<P>>,
    limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    unsafe { self.deallocate_with_id(pool, limit, id, addr) }
  }
  #[inline(always)]
  unsafe fn usable_len(&self, id: u32, _addr: usize) -> usize {
    unsafe { self.live_slot_size_by_id(id) }
  }
  #[inline(always)]
  unsafe fn resize_slot(
    &self,
    id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    unsafe { self.resize_in_place_by_id(id, addr, old, new, zeroed) }
  }
  fn trim(&mut self, pool: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.trim_empty_cache(pool, limit)
  }
  fn live_allocs(&self) -> usize {
    SyncSlabShard::live_allocs(self)
  }
  fn is_empty(&self) -> bool {
    SyncSlabShard::live_allocs(self) == 0 && self.owned_pages() == 0
  }
  fn add_slab_stats(&self, out: &mut SlabStats) {
    self.accumulate_stats(out);
  }
}

impl<TP: TlsfProfile, const P: u32> SyncEngine<PoolState<P>> for SyncTlsfShard<TP, P> {
  const PRESENT: bool = true;

  fn min_granules(opts: &Options) -> Result<usize, InitError> {
    let span = opts.tlsf().validate_composite_span::<P, TP>()?;
    CompositeTlsf::<TP, P>::min_data_granules(span)
  }
  fn build(at: Place, opts: &Options) -> Result<Self, InitError> {
    let directory = at.directory.ok_or(InitError::InvalidOptions)?;
    Ok(Self::new(
      directory,
      at.pagemap,
      at.root,
      at.meta_bytes,
      at.granules,
      at.usable_len,
      opts.tlsf().validate_composite_span::<P, TP>()?,
      opts.tlsf(),
      opts.memory().zero_on_free(),
    ))
  }
  #[inline(always)]
  fn try_cached(&mut self, layout: Layout, zeroed: bool) -> Block {
    self.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn fresh(
    &mut self,
    pool: &SyncLock<PoolState<P>>,
    generation: u32,
    shard: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Block {
    self.allocate_fresh(pool, generation, shard, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    pool: &SyncLock<PoolState<P>>,
    limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    unsafe { self.deallocate_with_id(pool, limit, id, addr) }
  }
  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, addr: usize) -> usize {
    unsafe { SyncTlsfShard::usable_len(self, addr) }
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    unsafe { SyncTlsfShard::resize_in_place(self, addr, old, new, kind) }
  }
  fn trim(&mut self, pool: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.trim_empty_cache(pool, limit)
  }
  fn live_allocs(&self) -> usize {
    SyncTlsfShard::live_allocs(self)
  }
  fn is_empty(&self) -> bool {
    SyncTlsfShard::live_allocs(self) == 0 && self.owned_spans() == 0
  }
  fn add_tlsf_stats(&self, out: &mut TlsfStats) {
    self.accumulate_stats(out);
  }
}

impl<const P: u32, const TL: bool, const AR: bool> SyncEngine<PoolState<P>>
  for SyncEpochShard<P, TL, AR>
{
  const PRESENT: bool = true;

  fn min_granules(opts: &Options) -> Result<usize, InitError> {
    sync_epoch_min_data_granules::<P>(*opts)
  }
  fn build(at: Place, opts: &Options) -> Result<Self, InitError> {
    let directory = at.directory.ok_or(InitError::InvalidOptions)?;
    Self::new(
      directory,
      at.root,
      opts.epoch(),
      opts.memory().zero_on_free(),
    )
  }
  #[inline(always)]
  fn bump(
    &mut self,
    pool: &SyncLock<PoolState<P>>,
    next: &AtomicU64,
    generation: u32,
    shard: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Block {
    self.allocate(pool, next, generation, shard, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    unsafe { SyncEpochShard::try_deallocate_active(self, addr, old) }
  }
  #[inline(always)]
  unsafe fn deallocate_inactive(
    &mut self,
    pool: &SyncLock<PoolState<P>>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    unsafe { self.deallocate_inactive_by_id(pool, id, addr, old) }
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    unsafe { SyncEpochShard::resize_in_place(self, addr, old, new, kind == Resize::GrowZeroed) }
  }
  fn advance_epoch(&mut self, pool: &SyncLock<PoolState<P>>) {
    SyncEpochShard::advance_epoch(self, pool);
  }
  fn reset_idle(&mut self, pool: &SyncLock<PoolState<P>>) {
    SyncEpochShard::reset_idle(self, pool);
  }
  fn commit_reset_all(&mut self, pool: &SyncLock<PoolState<P>>, abandoned: bool) {
    SyncEpochShard::commit_reset_all(self, pool, abandoned);
  }
  fn purge_active(&mut self, pool: &SyncLock<PoolState<P>>) -> usize {
    self.purge_active_shard(pool)
  }
  fn scavenge_all(&mut self, pool: &SyncLock<PoolState<P>>) -> usize {
    SyncEpochShard::scavenge_all(self, pool)
  }
  fn sweep_all(&mut self, pool: &SyncLock<PoolState<P>>) {
    let _ = self.sweep_lists(pool, usize::MAX, false);
  }
  fn live_allocs(&self) -> usize {
    self.live_allocs_total()
  }
  fn is_empty(&self) -> bool {
    self.live_allocs_total() == 0
      && self.owned_ordinary_chunks() == 0
      && self.owned_oversize_chunks() == 0
  }
  fn add_epoch_stats(&self, out: &mut EpochStats) -> usize {
    self.accumulate_stats(out)
  }
}

/// SPIKE only: the engines of today, with their constant parameters, for a configuration.
pub trait SharedParts: Config {
  type Pool: SyncPoolOps;
  type SlabShard: SyncEngine<Self::Pool>;
  type SpansShard: SyncEngine<Self::Pool>;
  type EpochShard: SyncEngine<Self::Pool>;
  fn validate(opts: &Options, borrowed: bool) -> Result<(), InitError>;
}

macro_rules! keep {
  (yes $engine:ty) => {
    $engine
  };
  (no $engine:ty) => {
    Absent
  };
}

macro_rules! shared_parts {
  ($($engines:ident $slab:ident $spans:ident $epoch:ident;)*) => {$(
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
    > SharedParts for Params<$engines, C, T, TP, P, S, TL, AR, O, M>
    {
      type Pool = PoolState<P>;
      type SlabShard = keep!($slab SyncSlabShard<C, T, P, S>);
      type SpansShard = keep!($spans SyncTlsfShard<TP, P>);
      type EpochShard = keep!($epoch SyncEpochShard<P, TL, AR>);
      fn validate(opts: &Options, borrowed: bool) -> Result<(), InitError> {
        if borrowed {
          opts.validate_external_slice::<P>()
        } else {
          opts.validate::<P>()
        }
      }
    }

    impl SharedParts for $engines {
      type Pool = PoolState<16>;
      type SlabShard = keep!($slab SyncSlabShard<DefaultSlabClasses, IntrusiveFreelist, 16, 13>);
      type SpansShard = keep!($spans SyncTlsfShard<DefaultTlsfProfile, 16>);
      type EpochShard = keep!($epoch SyncEpochShard<16, true, true>);
      fn validate(opts: &Options, borrowed: bool) -> Result<(), InitError> {
        if borrowed {
          opts.validate_external_slice::<16>()
        } else {
          opts.validate::<16>()
        }
      }
    }
  )*};
}

shared_parts! {
  Slab yes no no;
  Tlsf no yes no;
  Epoch no no yes;
  SlabTlsf yes yes no;
  TlsfEpoch no yes yes;
  SlabEpoch yes no yes;
  Hybrid yes yes yes;
}

/// One shard, in the place of seven.
pub struct SharedShard<C: SharedParts> {
  slab: C::SlabShard,
  spans: C::SpansShard,
  epoch: C::EpochShard,
}

impl<C: SharedParts> SyncShardOps<C::Pool> for SharedShard<C> {
  #[inline(always)]
  fn try_alloc_slab_cached(&mut self, layout: Layout, zeroed: bool) -> Block {
    self.slab.try_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_slab_fresh(
    &mut self,
    pool: &SyncLock<C::Pool>,
    generation: u32,
    shard: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Block {
    self.slab.fresh(pool, generation, shard, layout, zeroed)
  }
  #[inline(always)]
  fn try_alloc_tlsf_cached(&mut self, layout: Layout, zeroed: bool) -> Block {
    self.spans.try_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_tlsf_fresh(
    &mut self,
    pool: &SyncLock<C::Pool>,
    generation: u32,
    shard: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Block {
    self.spans.fresh(pool, generation, shard, layout, zeroed)
  }
  #[inline(always)]
  fn alloc_epoch(
    &mut self,
    pool: &SyncLock<C::Pool>,
    next: &AtomicU64,
    generation: u32,
    shard: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Block {
    self
      .epoch
      .bump(pool, next, generation, shard, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn dealloc_slab(
    &mut self,
    pool: &SyncLock<C::Pool>,
    limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    unsafe { self.slab.deallocate(pool, limit, id, addr) }
  }
  #[inline(always)]
  unsafe fn dealloc_tlsf(
    &mut self,
    pool: &SyncLock<C::Pool>,
    limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    unsafe { self.spans.deallocate(pool, limit, id, addr) }
  }
  #[inline(always)]
  unsafe fn try_dealloc_epoch_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    unsafe { self.epoch.try_deallocate_active(addr, old) }
  }
  #[inline(always)]
  unsafe fn dealloc_epoch_inactive(
    &mut self,
    pool: &SyncLock<C::Pool>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    unsafe { self.epoch.deallocate_inactive(pool, id, addr, old) }
  }
  #[inline(always)]
  unsafe fn live_slab_phys_len(&self, id: u32) -> usize {
    unsafe { self.slab.usable_len(id, 0) }
  }
  #[inline(always)]
  unsafe fn live_tlsf_phys_len(&self, addr: usize) -> usize {
    unsafe { self.spans.usable_len(0, addr) }
  }
  #[inline(always)]
  unsafe fn resize_slab_in_place(
    &self,
    id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    unsafe { self.slab.resize_slot(id, addr, old, new, zeroed) }
  }
  #[inline(always)]
  unsafe fn resize_tlsf_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    unsafe { self.spans.resize_in_place(addr, old, new, kind) }
  }
  #[inline(always)]
  unsafe fn resize_epoch_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    let kind = if zeroed {
      Resize::GrowZeroed
    } else {
      Resize::Grow
    };
    unsafe { self.epoch.resize_in_place(addr, old, new, kind) }
  }
  fn trim_slab_empty(&mut self, pool: &SyncLock<C::Pool>, limit: usize) -> usize {
    self.slab.trim(pool, limit)
  }
  fn trim_tlsf_empty(&mut self, pool: &SyncLock<C::Pool>, limit: usize) -> usize {
    self.spans.trim(pool, limit)
  }
  fn epoch_advance(&mut self, pool: &SyncLock<C::Pool>) {
    self.epoch.advance_epoch(pool);
  }
  fn epoch_reset_idle(&mut self, pool: &SyncLock<C::Pool>) {
    self.epoch.reset_idle(pool);
  }
  fn epoch_commit_reset_all(&mut self, pool: &SyncLock<C::Pool>, abandoned: bool) {
    self.epoch.commit_reset_all(pool, abandoned);
  }
  fn epoch_purge_active(&mut self, pool: &SyncLock<C::Pool>) -> usize {
    self.epoch.purge_active(pool)
  }
  fn epoch_scavenge_all(&mut self, pool: &SyncLock<C::Pool>) -> usize {
    self.epoch.scavenge_all(pool)
  }
  fn epoch_sweep_all(&mut self, pool: &SyncLock<C::Pool>) {
    self.epoch.sweep_all(pool);
  }
  fn slab_live_allocs(&self) -> usize {
    self.slab.live_allocs()
  }
  fn tlsf_live_allocs(&self) -> usize {
    self.spans.live_allocs()
  }
  fn epoch_live_allocs(&self) -> usize {
    self.epoch.live_allocs()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.slab.is_empty() && self.spans.is_empty() && self.epoch.is_empty()
  }
  fn accumulate_slab_stats(&self, out: &mut SlabStats) {
    self.slab.add_slab_stats(out);
  }
  fn accumulate_tlsf_stats(&self, out: &mut TlsfStats) {
    self.spans.add_tlsf_stats(out);
  }
  fn accumulate_epoch_stats(&self, out: &mut EpochStats) -> usize {
    self.epoch.add_epoch_stats(out)
  }
}

/// One backend, in the place of seven.
pub struct SharedInner<'a, C: SharedParts> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _config: PhantomData<fn() -> C>,
}

// SAFETY: as today's seven: the region is owned by `SyncCell` and synchronized inside.
unsafe impl<C: SharedParts> Send for SharedInner<'_, C> {}
// SAFETY: as above.
unsafe impl<C: SharedParts> Sync for SharedInner<'_, C> {}
impl<C: SharedParts> UnwindSafe for SharedInner<'_, C> {}
impl<C: SharedParts> RefUnwindSafe for SharedInner<'_, C> {}
impl<C: SharedParts> sealed::Sealed for SharedInner<'_, C> {}

impl<C: SharedParts> SyncBackend for SharedInner<'_, C> {
  const PAGE_SHIFT: u32 = C::GRANULE_SHIFT;
  const DIRECTORIES: usize =
    Self::HAS_SLAB as usize + Self::HAS_TLSF as usize + Self::HAS_EPOCH as usize;
  const FALLBACK_GLOBAL: bool = matches!(C::ON_EXHAUSTED, OnExhausted::FallbackGlobal);
  const HAS_SLAB: bool = <C::SlabShard as SyncEngine<C::Pool>>::PRESENT;
  const HAS_TLSF: bool = <C::SpansShard as SyncEngine<C::Pool>>::PRESENT;
  const HAS_EPOCH: bool = <C::EpochShard as SyncEngine<C::Pool>>::PRESENT;
  const HAS_HUGE: bool = Self::HAS_TLSF;
  const SLAB_CLASS_COUNT: usize = if Self::HAS_SLAB {
    C::SIZE_CLASSES.len()
  } else {
    0
  };
  type Metrics = C::Metrics;
  type Pool = C::Pool;
  type Shard = SharedShard<C>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<C: SharedParts> SyncArenaBackend for SharedInner<'_, C> {}
impl<C: SharedParts> SyncSlabOps for SharedInner<'_, C> where C::Engines: HasSlab {}
impl<C: SharedParts> SyncSlabBackend for SharedInner<'_, C> where C::Engines: HasSlab {}
impl<C: SharedParts> SyncTlsfOps for SharedInner<'_, C> where C::Engines: HasTlsf {}
impl<C: SharedParts> SyncTlsfBackend for SharedInner<'_, C> where C::Engines: HasTlsf {}
impl<C: SharedParts> SyncEpochOps for SharedInner<'_, C> where C::Engines: HasEpoch {}
impl<C: SharedParts> SyncEpochBackend for SharedInner<'_, C> where C::Engines: HasEpoch {}

/// An arena that threads share.
pub struct SyncArena<'a, C: SharedParts = Hybrid> {
  cell: SyncCell<SharedInner<'a, C>>,
}

impl<C: SharedParts> SyncArena<'static, C> {
  /// Reserves memory of its own.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    opts.validate_sync()?;
    C::validate(&opts, false)?;
    Self::build(
      Region::try_new(opts.memory(), granule_size(C::GRANULE_SHIFT))?,
      opts,
    )
  }
}

impl<'a, C: SharedParts> SyncArena<'a, C> {
  /// Uses `buf` as its region.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    opts.validate_sync()?;
    C::validate(&opts, true)?;
    Self::build(
      Region::try_from_slice(buf, granule_size(C::GRANULE_SHIFT))?,
      opts,
    )
  }

  fn build(region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let slab = SharedInner::<C>::HAS_SLAB;
    let spans = SharedInner::<C>::HAS_TLSF;
    let epoch = SharedInner::<C>::HAS_EPOCH;
    let minimum = C::SlabShard::min_granules(&opts)?
      .checked_add(C::SpansShard::min_granules(&opts)?)
      .and_then(|n| n.checked_add(C::EpochShard::min_granules(&opts).ok()?))
      .ok_or(InitError::CapacityTooSmall)?;
    let cell = SyncCell::build(
      SharedInner {
        region,
        _invariant: PhantomData,
        _config: PhantomData,
      },
      opts,
      minimum,
      slab.then_some(0),
      spans.then_some(slab as usize),
      epoch.then_some(slab as usize + spans as usize),
      |slab_dir, tlsf_dir, epoch_dir, pagemap, root, meta_bytes, granules, usable_len, _poison| {
        let at = |directory| Place {
          directory,
          pagemap,
          root,
          meta_bytes,
          granules,
          usable_len,
        };
        Ok(SharedShard {
          slab: C::SlabShard::build(at(slab_dir), &opts)?,
          spans: C::SpansShard::build(at(tlsf_dir), &opts)?,
          epoch: C::EpochShard::build(at(epoch_dir), &opts)?,
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// The addresses of the region.
  pub fn bounds(&self) -> Range<usize> {
    self.cell.region_root_addr..self.cell.region_root_addr + self.cell.region_usable_len
  }

  /// Whether `ptr` points into the region.
  #[inline]
  pub fn contains(&self, ptr: *const u8) -> bool {
    self.cell.in_region(ptr.addr())
  }

  /// Today's epoch view over the composite. `EpochView::new(&arena)` is the final one.
  #[inline]
  pub fn epoch(&self) -> SyncEpochRef<'_, SharedInner<'a, C>>
  where
    C::Engines: HasEpoch,
  {
    SyncEpochRef { cell: &self.cell }
  }

  /// Today's handle over the composite.
  pub fn into_handle(self) -> SyncHandle<SharedInner<'a, C>> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_owned_try_destroy!();
}

impl<C: SharedParts> SyncArena<'_, C>
where
  C::Engines: HasSlab,
{
  sync_slab_methods!();
}

impl<C: SharedParts> SyncArena<'_, C>
where
  C::Engines: HasTlsf,
{
  sync_tlsf_methods!();
}

impl<C: SharedParts> SyncArena<'_, C>
where
  C::Engines: HasEpoch,
{
  sync_epoch_methods!();
}

// SAFETY: `SyncCell` synchronizes every shard and the pool, as for today's owners.
unsafe impl<C: SharedParts> Allocator for SyncArena<'_, C> {
  sync_allocator_impl!(false);
}

impl<C: SharedParts> sealed::Sealed for SyncArena<'_, C> {}
impl<C: SharedParts> EpochAccess for SyncArena<'_, C>
where
  C::Engines: HasEpoch,
{
  #[inline(always)]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    self.cell.allocate_impl::<true>(layout, zeroed)
  }
  #[inline(always)]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
    unsafe { self.cell.deallocate_impl(ptr, old) }
  }
  #[inline(always)]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    unsafe { self.cell.resize_impl::<true>(ptr, old, new, kind) }
  }
}
