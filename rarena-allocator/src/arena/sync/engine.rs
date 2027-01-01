//! The engines of one shard, each of them present or absent.

use core::{alloc::Layout, mem::MaybeUninit, ptr::NonNull};

use super::{
  super::{
    config::{Config, TlsfProfile},
    engine::{Absent, Engine, EpochOf, SlabOf, Spans, SpansOf},
    error::InitError,
    local::Resize,
    math::bytes_to_granules_ceil,
    options::{ArenaOptions, EpochOptions},
    slab::SlabEngine,
    stats::ArenaStats,
  },
  lock::SyncLock,
  pool::{AtomicPtr, AtomicU64, AtomicUsize, SyncDescriptorPool},
  shards::{Place, PoolState, ShardAllocErr, SyncEpochShard, SyncSlabShard, SyncTlsfShard},
};

type Allocated = Result<NonNull<[u8]>, ShardAllocErr>;

/// One engine of a shard, or its absence: every method refuses, or does nothing, unless an engine
/// says otherwise.
///
/// The caller holds the lock of the shard. It resolves the owner of an address in the page map, and
/// passes the pool that the shard was made with to every call.
pub trait ShardEngine<C: Config>: Send + Sized {
  /// The granules that the engine needs for its first block, without its descriptors.
  fn min_granules(_opts: &ArenaOptions) -> Result<usize, InitError> {
    Ok(0)
  }

  /// `directory` is there for each engine that the arena has.
  fn new(
    at: Place,
    directory: Option<NonNull<AtomicPtr<u8>>>,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError>;

  /// Allocate from a page or a span that the shard holds already.
  #[inline(always)]
  fn allocate_cached(&mut self, _layout: Layout, _zeroed: bool) -> Allocated {
    Err(ShardAllocErr::NotEligible)
  }

  /// `allocate_cached` with a look at every free block that could hold this one, and not only at the first ones.
  #[inline(always)]
  fn allocate_anywhere(&mut self, _layout: Layout, _zeroed: bool) -> Allocated {
    Err(ShardAllocErr::NotEligible)
  }

  /// Allocate from a page or a span that the pool has just given.
  #[inline(always)]
  fn allocate_fresh(
    &mut self,
    _pool: &SyncLock<PoolState<C>>,
    _pagemap_gen: u32,
    _shard_idx: u16,
    _layout: Layout,
    _zeroed: bool,
  ) -> Allocated {
    Err(ShardAllocErr::NotEligible)
  }

  /// The bytes of the slab pages that the shard has.
  fn slab_bytes(&self) -> usize {
    0
  }

  /// Takes slots of a class from the pages that the shard has, and returns how many places of `out` it has written.
  fn take_many(&mut self, _cls: usize, _out: &mut [MaybeUninit<NonNull<u8>>]) -> usize {
    0
  }

  /// Takes slots back that lie in one page.
  ///
  /// # Safety
  /// They are different used slots of the page `id` of this shard, and their owner gives them up. It has scrubbed and
  /// poisoned them.
  unsafe fn return_run(
    &mut self,
    _pool: &SyncLock<PoolState<C>>,
    _limit: &AtomicUsize,
    _id: u32,
    _addresses: impl ExactSizeIterator<Item = usize>,
  ) {
  }

  /// Checks the slab pages of the shard, and returns them. `at_hand` has the addresses of all blocks in drawers.
  #[cfg(all(test, feature = "std"))]
  fn verify_slab_pages(
    &self,
    _at_hand: &std::collections::BTreeSet<usize>,
  ) -> std::vec::Vec<super::shards::tests::Page> {
    std::vec::Vec::new()
  }

  /// Allocate at the cursor of the epoch engine, in another chunk if the active one is full.
  #[inline(always)]
  fn allocate_epoch(
    &mut self,
    _pool: &SyncLock<PoolState<C>>,
    _next_gen: &AtomicU64,
    _pagemap_gen: u32,
    _shard_idx: u16,
    _layout: Layout,
    _zeroed: bool,
  ) -> Allocated {
    Err(ShardAllocErr::NotEligible)
  }

  /// Release a slab slot or a TLSF block, and return the length of its whole payload.
  ///
  /// # Safety
  /// `addr` identifies a live, exclusively owned block of this engine, and `id` is the descriptor
  /// that the page map names for it.
  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    _pool: &SyncLock<PoolState<C>>,
    _cache_limit: &AtomicUsize,
    _id: u32,
    _addr: usize,
  ) -> usize {
    0
  }

  /// Release an epoch block in the active chunk, and return whether that rewound the tail. `None` if
  /// the block is in another chunk.
  ///
  /// # Safety
  /// `addr` identifies a live, exclusively owned epoch block of this shard that fits `old`.
  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, _addr: usize, _old: Layout) -> Option<bool> {
    None
  }

  /// Release an epoch block outside the active chunk.
  ///
  /// # Safety
  /// As for [`ShardEngine::try_deallocate_active`], and `id` is the chunk that the page map names for
  /// the block.
  #[inline(always)]
  unsafe fn deallocate_inactive(
    &mut self,
    _pool: &SyncLock<PoolState<C>>,
    _id: u32,
    _addr: usize,
    _old: Layout,
  ) {
  }

  /// The length of the whole payload of a slab slot or a TLSF block.
  ///
  /// # Safety
  /// As for [`ShardEngine::deallocate`].
  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, _addr: usize) -> usize {
    0
  }

  /// `None` leaves the block as it is.
  ///
  /// # Safety
  /// `addr` identifies a live, exclusively owned block of this engine that fits `old`, and `id` is
  /// the descriptor that the page map names for it. Both layouts are nonempty and satisfy the
  /// allocator contract for `kind`.
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    _id: u32,
    _addr: usize,
    _old: Layout,
    _new: Layout,
    _kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    None
  }

  /// Give empty pages of each class, or empty spans, back until `limit` of them are left, and return
  /// their bytes.
  fn trim(&mut self, _pool: &SyncLock<PoolState<C>>, _limit: usize) -> usize {
    0
  }

  /// Give everything back that no block needs, and return the bytes.
  fn flush(&mut self, pool: &SyncLock<PoolState<C>>) -> usize {
    self.trim(pool, 0)
  }

  /// What `purge` gives back from a shard that is in use: like [`ShardEngine::flush`], but the epoch
  /// engine keeps its active chunk and its initial chunks.
  fn purge(&mut self, pool: &SyncLock<PoolState<C>>) -> usize {
    self.trim(pool, 0)
  }

  /// Look for epoch chunks whose last block another thread has freed.
  fn sweep(&mut self, _pool: &SyncLock<PoolState<C>>) {}

  fn advance_epoch(&mut self, _pool: &SyncLock<PoolState<C>>) {}

  fn reset_idle(&mut self, _pool: &SyncLock<PoolState<C>>) {}

  /// Reset every epoch chunk. The caller has seen that no epoch block is live.
  fn commit_reset_all(&mut self, _pool: &SyncLock<PoolState<C>>, _abandoned: bool) {}

  fn live_allocs(&self) -> usize {
    0
  }

  /// Whether the engine has no live block and holds no page, span or chunk.
  fn is_empty(&self) -> bool {
    true
  }

  /// Add this shard to the statistics of its engine, and return its live blocks.
  fn add_stats(&self, _stats: &mut ArenaStats) -> usize {
    0
  }
}

impl<C: Config> ShardEngine<C> for Absent {
  fn new(
    _at: Place,
    _directory: Option<NonNull<AtomicPtr<u8>>>,
    _opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    Ok(Self)
  }
}

impl<C: Config> ShardEngine<C> for SyncSlabShard<C> {
  fn min_granules(opts: &ArenaOptions) -> Result<usize, InitError> {
    // As in a local arena: one granule for the first page.
    <SlabEngine<C> as Engine<C>>::min_granules(opts)
  }

  fn new(
    at: Place,
    directory: Option<NonNull<AtomicPtr<u8>>>,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    let directory = directory.ok_or(InitError::CapacityTooSmall)?;
    Ok(SyncSlabShard::new(
      at,
      directory,
      at.slab_map.ok_or(InitError::CapacityTooSmall)?,
      opts.sync().max_shards(),
      opts.memory().zero_on_free(),
    ))
  }

  #[cfg(all(test, feature = "std"))]
  fn verify_slab_pages(
    &self,
    at_hand: &std::collections::BTreeSet<usize>,
  ) -> std::vec::Vec<super::shards::tests::Page> {
    self.verify_invariants(at_hand)
  }

  #[inline]
  fn slab_bytes(&self) -> usize {
    self.owned_pages() << C::GRANULE_SHIFT
  }

  #[inline]
  fn take_many(&mut self, cls: usize, out: &mut [MaybeUninit<NonNull<u8>>]) -> usize {
    SyncSlabShard::take_many(self, cls, out)
  }

  #[inline]
  unsafe fn return_run(
    &mut self,
    pool: &SyncLock<PoolState<C>>,
    limit: &AtomicUsize,
    id: u32,
    addresses: impl ExactSizeIterator<Item = usize>,
  ) {
    // SAFETY: As the caller guarantees.
    unsafe { SyncSlabShard::return_run(self, pool, limit, id, addresses) }
  }

  #[inline(always)]
  fn allocate_cached(&mut self, layout: Layout, zeroed: bool) -> Allocated {
    self.try_allocate_cached(layout, zeroed)
  }

  #[inline(always)]
  fn allocate_fresh(
    &mut self,
    pool: &SyncLock<PoolState<C>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Allocated {
    SyncSlabShard::allocate_fresh(self, pool, pagemap_gen, shard_idx, layout, zeroed)
  }

  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    pool: &SyncLock<PoolState<C>>,
    cache_limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: The page map names `id` for this live slot.
    unsafe { self.deallocate_with_id(pool, cache_limit, id, addr) }
  }

  #[inline(always)]
  unsafe fn usable_len(&self, id: u32, _addr: usize) -> usize {
    // SAFETY: The page map names `id` for this live slot.
    unsafe { self.live_slot_size_by_id(id) }
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: The page map names `id` for this live slot, and the layouts fit `kind`.
    unsafe { self.resize_in_place_by_id(id, addr, old, new, kind == Resize::GrowZeroed) }
  }

  fn trim(&mut self, pool: &SyncLock<PoolState<C>>, limit: usize) -> usize {
    self.trim_empty_cache(pool, limit)
  }

  fn live_allocs(&self) -> usize {
    SyncSlabShard::live_allocs(self)
  }

  fn is_empty(&self) -> bool {
    SyncSlabShard::live_allocs(self) == 0 && self.owned_pages() == 0
  }

  fn add_stats(&self, stats: &mut ArenaStats) -> usize {
    if let Some(slab) = &mut stats.slab {
      self.accumulate_stats(slab);
    }
    SyncSlabShard::live_allocs(self)
  }
}

impl<P: TlsfProfile, C: Config> ShardEngine<C> for SyncTlsfShard<P, C> {
  fn min_granules(opts: &ArenaOptions) -> Result<usize, InitError> {
    // A shared arena has the same spans as a local one.
    <Spans<P, C> as Engine<C>>::min_granules(opts)
  }

  fn new(
    at: Place,
    directory: Option<NonNull<AtomicPtr<u8>>>,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    let directory = directory.ok_or(InitError::CapacityTooSmall)?;
    let span_granules = opts.tlsf().span_granules::<P>(C::GRANULE_SHIFT)?;
    Ok(SyncTlsfShard::new(
      at,
      directory,
      span_granules,
      opts.tlsf(),
      opts.memory().zero_on_free(),
    ))
  }

  #[inline(always)]
  fn allocate_cached(&mut self, layout: Layout, zeroed: bool) -> Allocated {
    self.try_allocate_cached(layout, zeroed)
  }

  fn allocate_anywhere(&mut self, layout: Layout, zeroed: bool) -> Allocated {
    SyncTlsfShard::allocate_anywhere(self, layout, zeroed)
  }

  #[inline(always)]
  fn allocate_fresh(
    &mut self,
    pool: &SyncLock<PoolState<C>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Allocated {
    SyncTlsfShard::allocate_fresh(self, pool, pagemap_gen, shard_idx, layout, zeroed)
  }

  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    pool: &SyncLock<PoolState<C>>,
    cache_limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: The page map names `id` for the span of this live block.
    unsafe { self.deallocate_with_id(pool, cache_limit, id, addr) }
  }

  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, addr: usize) -> usize {
    // SAFETY: `addr` names a live TLSF block of this shard.
    unsafe { SyncTlsfShard::usable_len(self, addr) }
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    _id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: `addr` names a live block of this shard that fits `old`, and the layouts fit `kind`.
    unsafe { SyncTlsfShard::resize_in_place(self, addr, old, new, kind) }
  }

  fn trim(&mut self, pool: &SyncLock<PoolState<C>>, limit: usize) -> usize {
    self.trim_empty_cache(pool, limit)
  }

  fn live_allocs(&self) -> usize {
    SyncTlsfShard::live_allocs(self)
  }

  fn is_empty(&self) -> bool {
    SyncTlsfShard::live_allocs(self) == 0 && self.owned_spans() == 0
  }

  fn add_stats(&self, stats: &mut ArenaStats) -> usize {
    if let Some(tlsf) = &mut stats.tlsf {
      self.accumulate_stats(tlsf);
    }
    SyncTlsfShard::live_allocs(self)
  }
}

impl<C: Config> ShardEngine<C> for SyncEpochShard<C> {
  /// A shard takes its first chunk with its first block, whatever `initial_chunks` says.
  fn min_granules(opts: &ArenaOptions) -> Result<usize, InitError> {
    bytes_to_granules_ceil(opts.epoch().chunk_size(), C::GRANULE_SHIFT)
      .map(|chunk| chunk as usize)
      .ok_or(EpochOptions::BAD_CHUNK_SIZE)
  }

  fn new(
    at: Place,
    directory: Option<NonNull<AtomicPtr<u8>>>,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    let directory = directory.ok_or(InitError::CapacityTooSmall)?;
    SyncEpochShard::new(at, directory, opts.epoch(), opts.memory().zero_on_free())
  }

  #[inline(always)]
  fn allocate_epoch(
    &mut self,
    pool: &SyncLock<PoolState<C>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Allocated {
    self.allocate(pool, next_gen, pagemap_gen, shard_idx, layout, zeroed)
  }

  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    // SAFETY: `addr` names a live epoch block of this shard that fits `old`.
    unsafe { SyncEpochShard::try_deallocate_active(self, addr, old) }
  }

  #[inline(always)]
  unsafe fn deallocate_inactive(
    &mut self,
    pool: &SyncLock<PoolState<C>>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    // SAFETY: The page map names `id` for the chunk of this live block, which is not the active one.
    unsafe { self.deallocate_inactive_by_id(pool, id, addr, old) };
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    _id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: `addr` names a live epoch block of this shard that fits `old`, and the layouts fit
    // `kind`.
    unsafe { SyncEpochShard::resize_in_place(self, addr, old, new, kind == Resize::GrowZeroed) }
  }

  fn flush(&mut self, pool: &SyncLock<PoolState<C>>) -> usize {
    self.scavenge_all(pool)
  }

  fn purge(&mut self, pool: &SyncLock<PoolState<C>>) -> usize {
    self.purge_active_shard(pool)
  }

  fn sweep(&mut self, pool: &SyncLock<PoolState<C>>) {
    self.sweep_lists(pool, usize::MAX, false);
  }

  fn advance_epoch(&mut self, pool: &SyncLock<PoolState<C>>) {
    SyncEpochShard::advance_epoch(self, pool);
  }

  fn reset_idle(&mut self, pool: &SyncLock<PoolState<C>>) {
    SyncEpochShard::reset_idle(self, pool);
  }

  fn commit_reset_all(&mut self, pool: &SyncLock<PoolState<C>>, abandoned: bool) {
    SyncEpochShard::commit_reset_all(self, pool, abandoned);
  }

  fn live_allocs(&self) -> usize {
    self.live_allocs_total()
  }

  fn is_empty(&self) -> bool {
    self.live_allocs_total() == 0
      && self.owned_ordinary_chunks() == 0
      && self.owned_oversize_chunks() == 0
  }

  fn add_stats(&self, stats: &mut ArenaStats) -> usize {
    match &mut stats.epoch {
      Some(epoch) => self.accumulate_stats(epoch),
      None => self.live_allocs_total(),
    }
  }
}

type SlabShardOf<C> = <SlabOf<C> as Engine<C>>::Shard;
type SpansShardOf<C> = <SpansOf<C> as Engine<C>>::Shard;
type EpochShardOf<C> = <EpochOf<C> as Engine<C>>::Shard;

/// The engines of one shard.
pub struct Shard<C: Config> {
  pub(super) slab: SlabShardOf<C>,
  pub(super) spans: SpansShardOf<C>,
  pub(super) epoch: EpochShardOf<C>,
}

impl<C: Config> Shard<C> {
  /// The granules that hold the first block of every engine, without the descriptors.
  pub(super) fn min_granules(opts: &ArenaOptions) -> Result<usize, InitError> {
    let slab = SlabShardOf::<C>::min_granules(opts)?;
    let spans = SpansShardOf::<C>::min_granules(opts)?;
    let epoch = EpochShardOf::<C>::min_granules(opts)?;
    slab
      .checked_add(spans)
      .and_then(|sum| sum.checked_add(epoch))
      .ok_or(InitError::CapacityTooSmall)
  }

  pub(super) fn new(
    pool: &PoolState<C>,
    at: Place,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    let slab_dir = pool.slab_descs.as_ref().map(SyncDescriptorPool::directory);
    let spans_dir = pool.tlsf_descs.as_ref().map(SyncDescriptorPool::directory);
    let epoch_dir = pool.epoch_descs.as_ref().map(SyncDescriptorPool::directory);
    Ok(Self {
      slab: SlabShardOf::<C>::new(at, slab_dir, opts)?,
      spans: SpansShardOf::<C>::new(at, spans_dir, opts)?,
      epoch: EpochShardOf::<C>::new(at, epoch_dir, opts)?,
    })
  }

  /// Gives everything back that no block needs, and returns the bytes.
  pub(super) fn flush(&mut self, pool: &SyncLock<PoolState<C>>) -> usize {
    self
      .slab
      .flush(pool)
      .saturating_add(self.spans.flush(pool))
      .saturating_add(self.epoch.flush(pool))
  }

  /// What `purge` gives back from a shard that is in use.
  pub(super) fn purge(&mut self, pool: &SyncLock<PoolState<C>>) -> usize {
    self
      .slab
      .purge(pool)
      .saturating_add(self.spans.purge(pool))
      .saturating_add(self.epoch.purge(pool))
  }

  pub(super) fn live_allocs(&self) -> usize {
    self
      .slab
      .live_allocs()
      .saturating_add(self.spans.live_allocs())
      .saturating_add(self.epoch.live_allocs())
  }

  /// Whether no block of the shard is live and it holds nothing of the pool.
  pub(super) fn is_empty(&self) -> bool {
    self.slab.is_empty() && self.spans.is_empty() && self.epoch.is_empty()
  }

  /// Adds the shard to the statistics of the arena, and returns its live blocks.
  pub(super) fn add_stats(&self, stats: &mut ArenaStats) -> usize {
    self
      .slab
      .add_stats(stats)
      .saturating_add(self.spans.add_stats(stats))
      .saturating_add(self.epoch.add_stats(stats))
  }
}
