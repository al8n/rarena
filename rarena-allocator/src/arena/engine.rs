//! The engines that an arena is made of.
//!
//! A composite holds a slab, a TLSF and an epoch engine over one granule pool. An engine that an
//! arena does not have is [`Absent`], a type without a size, and the composite asks the constant
//! [`Engine::PRESENT`] before it calls one. So every route is written once, for all combinations.

use core::{
  alloc::{AllocError, Layout},
  marker::PhantomData,
  ptr::NonNull,
};

#[cfg(all(
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]
use super::sync::{ShardEngine, SyncEpochShard, SyncSlabShard, SyncTlsfShard};
use super::{
  config::{ClassTable, Config, FullTlsf, TlsfProfile},
  epoch::EpochEngine,
  error::{Busy, InitError},
  granule::GranulePool,
  local::{LocalInner, LocalTlsf, Resize, SliceBackend},
  math::{bytes_to_granules_ceil, checked_align_up, granule_size},
  options::{ArenaOptions, NoMetrics},
  sealed,
  slab::SlabEngine,
  stats::ArenaStats,
  tlsf::SpanTlsf,
};

/// The engines of a configuration.
pub(super) type SlabOf<C> = <<C as Config>::Engines as Engines>::Slab<C>;
pub(super) type SpansOf<C> = <<C as Config>::Engines as Engines>::Spans<C>;
pub(super) type EpochOf<C> = <<C as Config>::Engines as Engines>::Epoch<C>;

/// One of the seven combinations of engines.
#[diagnostic::on_unimplemented(
  message = "`{Self}` is not one of the seven engine combinations",
  label = "expected `Slab`, `Tlsf`, `Epoch`, `SlabTlsf`, `TlsfEpoch`, `SlabEpoch` or `Hybrid`"
)]
pub trait Engines: sealed::Sealed + Sized + 'static {
  #[doc(hidden)]
  type Slab<C: Config>: Engine<C>;
  #[doc(hidden)]
  type Spans<C: Config>: Engine<C>;
  #[doc(hidden)]
  type Epoch<C: Config>: Engine<C>;
  /// The backend of a local arena with these engines.
  #[doc(hidden)]
  type Local<'a, C: Config>: SliceBackend<'a>;
}

/// The combinations with a slab engine: [`Slab`], [`SlabTlsf`], [`SlabEpoch`] and [`Hybrid`].
#[diagnostic::on_unimplemented(
  message = "`{Self}` has no slab engine",
  label = "this needs `Slab`, `SlabTlsf`, `SlabEpoch` or `Hybrid`"
)]
pub trait HasSlab: Engines {}

/// The combinations with a TLSF engine: [`Tlsf`], [`SlabTlsf`], [`TlsfEpoch`] and [`Hybrid`].
#[diagnostic::on_unimplemented(
  message = "`{Self}` has no TLSF engine",
  label = "this needs `Tlsf`, `SlabTlsf`, `TlsfEpoch` or `Hybrid`"
)]
pub trait HasTlsf: Engines {}

/// The combinations with an epoch engine: [`Epoch`], [`TlsfEpoch`], [`SlabEpoch`] and [`Hybrid`].
#[diagnostic::on_unimplemented(
  message = "`{Self}` has no epoch engine",
  label = "this needs `Epoch`, `TlsfEpoch`, `SlabEpoch` or `Hybrid`"
)]
pub trait HasEpoch: Engines {}

/// Slots of fixed sizes, for small objects.
///
/// A [`LocalArena`](super::LocalArena) keeps the blocks that were freed last at hand, up to 64 of each size
/// class, and gives them out again first. It refuses nothing for them: they go back to their pages before, and
/// for a while no others stay at hand. [`SlabStats`](super::SlabStats) counts them, and `purge` takes them
/// back at once.
pub struct Slab;

impl sealed::Sealed for Slab {}
impl Config for Slab {
  type Engines = Self;
  type Metrics = NoMetrics;
}
impl Engines for Slab {
  type Slab<C: Config> = SlabEngine<C>;
  type Spans<C: Config> = Absent;
  type Epoch<C: Config> = Absent;
  type Local<'a, C: Config> = LocalInner<'a, C>;
}
impl HasSlab for Slab {}

/// Blocks of any size, which merge with their neighbors when they are freed.
///
/// An allocation takes a bounded time, but before an arena refuses one, it looks at every free block that could be
/// long enough.
pub struct Tlsf<P = FullTlsf>(PhantomData<P>);

impl<P: TlsfProfile> sealed::Sealed for Tlsf<P> {}
impl<P: TlsfProfile> Config for Tlsf<P> {
  type Engines = Self;
  type Metrics = NoMetrics;
}
impl<P: TlsfProfile> Engines for Tlsf<P> {
  type Slab<C: Config> = Absent;
  type Spans<C: Config> = Spans<P, C>;
  type Epoch<C: Config> = Absent;
  // One span over the whole region needs neither a pool nor a page map.
  type Local<'a, C: Config> = LocalTlsf<'a, P, C>;
}
impl<P: TlsfProfile> HasTlsf for Tlsf<P> {}

/// Blocks one after the other in chunks, and each chunk is used again as a whole.
///
/// A block that becomes shorter stays where it is, and what it gives up comes back with its chunk at the latest. But
/// one that is longer than a chunk has one to itself. When it becomes less than half as long, it moves if the arena
/// has room for it, and its chunk comes back at once.
pub struct Epoch;

impl sealed::Sealed for Epoch {}
impl Config for Epoch {
  type Engines = Self;
  type Metrics = NoMetrics;
}
impl Engines for Epoch {
  type Slab<C: Config> = Absent;
  type Spans<C: Config> = Absent;
  type Epoch<C: Config> = EpochEngine<C>;
  type Local<'a, C: Config> = LocalInner<'a, C>;
}
impl HasEpoch for Epoch {}

/// [`Slab`] for the sizes that it has, and [`Tlsf`] for the others.
pub struct SlabTlsf<P = FullTlsf>(PhantomData<P>);

impl<P: TlsfProfile> sealed::Sealed for SlabTlsf<P> {}
impl<P: TlsfProfile> Config for SlabTlsf<P> {
  type Engines = Self;
  type Metrics = NoMetrics;
}
impl<P: TlsfProfile> Engines for SlabTlsf<P> {
  type Slab<C: Config> = SlabEngine<C>;
  type Spans<C: Config> = Spans<P, C>;
  type Epoch<C: Config> = Absent;
  type Local<'a, C: Config> = LocalInner<'a, C>;
}
impl<P: TlsfProfile> HasSlab for SlabTlsf<P> {}
impl<P: TlsfProfile> HasTlsf for SlabTlsf<P> {}

/// [`Tlsf`], and [`Epoch`] through a view of its own.
pub struct TlsfEpoch<P = FullTlsf>(PhantomData<P>);

impl<P: TlsfProfile> sealed::Sealed for TlsfEpoch<P> {}
impl<P: TlsfProfile> Config for TlsfEpoch<P> {
  type Engines = Self;
  type Metrics = NoMetrics;
}
impl<P: TlsfProfile> Engines for TlsfEpoch<P> {
  type Slab<C: Config> = Absent;
  type Spans<C: Config> = Spans<P, C>;
  type Epoch<C: Config> = EpochEngine<C>;
  type Local<'a, C: Config> = LocalInner<'a, C>;
}
impl<P: TlsfProfile> HasTlsf for TlsfEpoch<P> {}
impl<P: TlsfProfile> HasEpoch for TlsfEpoch<P> {}

/// [`Slab`], and [`Epoch`] through a view of its own.
pub struct SlabEpoch;

impl sealed::Sealed for SlabEpoch {}
impl Config for SlabEpoch {
  type Engines = Self;
  type Metrics = NoMetrics;
}
impl Engines for SlabEpoch {
  type Slab<C: Config> = SlabEngine<C>;
  type Spans<C: Config> = Absent;
  type Epoch<C: Config> = EpochEngine<C>;
  type Local<'a, C: Config> = LocalInner<'a, C>;
}
impl HasSlab for SlabEpoch {}
impl HasEpoch for SlabEpoch {}

/// [`Slab`] for the sizes that it has, [`Tlsf`] for the others, and [`Epoch`] through a view of its
/// own.
pub struct Hybrid<P = FullTlsf>(PhantomData<P>);

impl<P: TlsfProfile> sealed::Sealed for Hybrid<P> {}
impl<P: TlsfProfile> Config for Hybrid<P> {
  type Engines = Self;
  type Metrics = NoMetrics;
}
impl<P: TlsfProfile> Engines for Hybrid<P> {
  type Slab<C: Config> = SlabEngine<C>;
  type Spans<C: Config> = Spans<P, C>;
  type Epoch<C: Config> = EpochEngine<C>;
  type Local<'a, C: Config> = LocalInner<'a, C>;
}
impl<P: TlsfProfile> HasSlab for Hybrid<P> {}
impl<P: TlsfProfile> HasTlsf for Hybrid<P> {}
impl<P: TlsfProfile> HasEpoch for Hybrid<P> {}

/// One engine of a composite, or its absence: every method refuses, or does nothing, unless an
/// engine says otherwise.
///
/// The composite handles empty layouts and admission. It resolves the owner of an address in the
/// page map, and passes the pool that the engine was made with to every call.
pub trait Engine<C: Config>: Sized {
  /// The engine that does the same work in the shards of a shared arena.
  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type Shard: ShardEngine<C>;

  /// Whether the arena has this engine.
  const PRESENT: bool = false;

  /// How many places the drawers of the slab engine have if none takes more than `most` blocks. The region
  /// gets room for them, and for a map of the slab pages.
  #[inline(always)]
  fn drawer_places(_most: u32) -> usize {
    0
  }

  /// The granules that the engine needs for its first block, without its descriptors.
  #[inline(always)]
  fn min_granules(_opts: &ArenaOptions) -> Result<usize, InitError> {
    Ok(0)
  }

  /// # Safety
  /// `pool` is fresh, `directory` belongs exclusively to this engine, and the backing of the pool
  /// outlives the engine. Every later call passes this same pool.
  unsafe fn new(
    pool: &mut GranulePool<C>,
    directory: usize,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError>;

  /// Allocate from what the engine is working on, without a look at anything else. This is the hot
  /// path of an arena. `None` says nothing about what `allocate` would find.
  #[inline(always)]
  fn allocate_at_hand(&mut self, _layout: Layout, _zeroed: bool) -> Option<NonNull<[u8]>> {
    None
  }

  /// Whether the engine can have kept something for this block that `allocate_at_hand` does not see.
  #[inline(always)]
  fn may_fit(_layout: Layout) -> bool {
    false
  }

  /// Allocate from what the engine has kept.
  #[inline(always)]
  fn allocate_cached(&mut self, _layout: Layout, _zeroed: bool) -> Option<NonNull<[u8]>> {
    None
  }

  /// Allocate from the pool. The arena comes here when the engine has nothing for this block, except
  /// that TLSF and the epoch engine look for themselves.
  #[inline(always)]
  fn allocate(
    &mut self,
    _pool: &mut GranulePool<C>,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    Err(AllocError)
  }

  /// Allocate granules for this block alone, whatever its size.
  #[inline(always)]
  fn allocate_alone(
    &mut self,
    _pool: &mut GranulePool<C>,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    Err(AllocError)
  }

  /// Allocate from what the engine has, with a look at every free block that could hold this one. `allocate` only
  /// looks at the first ones.
  #[inline(always)]
  fn allocate_anywhere(
    &mut self,
    _pool: &mut GranulePool<C>,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    Err(AllocError)
  }

  /// The granules that serve this block, if they begin in the right place. `None` if nothing can make the engine
  /// hold it.
  #[inline(always)]
  fn granules_for(&self, _layout: Layout) -> Option<u32> {
    None
  }

  /// `deallocate` for the engine that knows its blocks by their addresses, without a look into the page map.
  /// `false` if the block belongs to another engine, and then nothing has happened.
  ///
  /// # Safety
  /// `addr` identifies a live, exclusively owned block of the arena.
  #[inline(always)]
  unsafe fn try_deallocate(
    &mut self,
    _pool: &mut GranulePool<C>,
    _addr: usize,
    _freed: impl FnOnce(usize),
  ) -> bool {
    false
  }

  /// Return whether releasing the block rewound the active tail of the epoch engine. `freed` gets the
  /// length of the whole payload, including any slack beyond `old`, before anything rare happens. So it
  /// has to survive nothing.
  ///
  /// # Safety
  /// `addr` identifies a live, exclusively owned block of this engine that fits `old`, and `id` is
  /// the descriptor that the page map names for it.
  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    _pool: &mut GranulePool<C>,
    _id: u32,
    _addr: usize,
    _old: Layout,
    _freed: impl FnOnce(usize),
  ) -> bool {
    false
  }

  /// `deallocate` for a block in the active chunk of the epoch engine, without a look into the page
  /// map. `None` if the block is somewhere else.
  ///
  /// # Safety
  /// `addr` identifies a live, exclusively owned block of the arena that fits `old`.
  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, _addr: usize, _old: Layout) -> Option<bool> {
    None
  }

  /// # Safety
  /// `[start, start + count)` is a live, exclusively owned huge span.
  #[inline(always)]
  unsafe fn deallocate_huge(&mut self, _pool: &mut GranulePool<C>, _start: u32, _count: u32) {}

  /// `None` leaves the block as it is.
  ///
  /// # Safety
  /// As for [`Engine::deallocate`], but the epoch engine takes any block of the arena and any ID: it
  /// knows a block that it can resize by the address. Both layouts are nonempty and satisfy the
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

  /// `None` leaves the block as it is.
  ///
  /// # Safety
  /// `start` names a live, exclusively owned huge span that fits `old`. Both layouts are nonempty
  /// and satisfy the allocator contract for `kind`.
  #[inline(always)]
  unsafe fn resize_huge_in_place(
    &mut self,
    _pool: &mut GranulePool<C>,
    _start: u32,
    _old: Layout,
    _new: Layout,
    _kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    None
  }

  /// The length of the whole payload, including any slack beyond `old`.
  ///
  /// # Safety
  /// As for [`Engine::deallocate`].
  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, _addr: usize, _old: Layout) -> usize {
    0
  }

  #[inline(always)]
  fn live_allocs(&self) -> usize {
    0
  }

  /// The bytes of the granules that hold the descriptors of this engine.
  #[inline(always)]
  fn meta_bytes(&self) -> usize {
    0
  }

  #[inline(always)]
  fn add_stats(&self, _pool: &GranulePool<C>, _stats: &mut ArenaStats) {}

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline(always)]
  fn zero_on_free(&self) -> bool {
    false
  }

  /// Give the blocks at hand back to their pages, and the cached pages, spans or chunks to the pool. Return the
  /// bytes that the pool has got.
  #[inline(always)]
  fn purge(&mut self, _pool: &mut GranulePool<C>) -> usize {
    0
  }

  /// Whether `flush` can give anything back. It says so for every block at hand, because only the flush finds
  /// out whether such blocks hold a page on their own.
  #[inline(always)]
  fn has_cache(&self) -> bool {
    false
  }

  /// `purge` for an arena that would have to refuse a block otherwise. The epoch engine gives back the chunks
  /// as well that it wants to keep, and the slab engine keeps no blocks at hand for a while.
  #[inline(always)]
  fn flush(&mut self, pool: &mut GranulePool<C>) {
    self.purge(pool);
  }

  /// Change how many empty pages of a class, or empty spans, stay with the engine. Return the old
  /// number.
  #[inline(always)]
  fn set_cache_limit(&mut self, _pool: &mut GranulePool<C>, _limit: usize) -> usize {
    0
  }

  #[inline(always)]
  fn advance_epoch(&mut self, _pool: &mut GranulePool<C>) {}

  #[inline(always)]
  fn reset_idle(&mut self, _pool: &mut GranulePool<C>) {}

  #[inline(always)]
  fn try_reset_all(&mut self, _pool: &mut GranulePool<C>) -> Result<(), Busy> {
    Ok(())
  }

  #[cfg(test)]
  fn verify_invariants(&self, _pool: &GranulePool<C>) {}
}

/// The place of an engine that an arena does not have.
pub struct Absent;

impl<C: Config> Engine<C> for Absent {
  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type Shard = Self;

  #[inline(always)]
  unsafe fn new(
    _pool: &mut GranulePool<C>,
    _directory: usize,
    _opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    Ok(Self)
  }
}

impl<C: Config> Engine<C> for SlabEngine<C> {
  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type Shard = SyncSlabShard<C>;

  const PRESENT: bool = true;

  #[inline(always)]
  fn drawer_places(most: u32) -> usize {
    SlabEngine::<C>::drawer_places(most)
  }

  fn min_granules(_opts: &ArenaOptions) -> Result<usize, InitError> {
    Ok(1)
  }

  unsafe fn new(
    pool: &mut GranulePool<C>,
    directory: usize,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    // SAFETY: The caller claims `directory` in this fresh pool for the engine.
    unsafe {
      Self::new_with_directory(
        pool,
        directory,
        opts.slab(),
        opts.memory().zero_on_free(),
        #[cfg(rarena_asan_poison)]
        pool.poisons(),
      )
    }
  }

  #[inline(always)]
  fn allocate_at_hand(&mut self, layout: Layout, zeroed: bool) -> Option<NonNull<[u8]>> {
    SlabEngine::allocate_at_hand(self, layout, zeroed)
  }

  #[inline(always)]
  fn may_fit(layout: Layout) -> bool {
    SlabEngine::<C>::may_fit(layout)
  }

  #[inline(always)]
  fn allocate_cached(&mut self, layout: Layout, zeroed: bool) -> Option<NonNull<[u8]>> {
    SlabEngine::allocate_cached(self, layout, zeroed)
  }

  #[inline(always)]
  fn allocate(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    SlabEngine::allocate_fresh(self, pool, layout, zeroed)
  }

  #[inline(always)]
  unsafe fn try_deallocate(
    &mut self,
    pool: &mut GranulePool<C>,
    addr: usize,
    freed: impl FnOnce(usize),
  ) -> bool {
    // SAFETY: Forwarded unchanged.
    unsafe { SlabEngine::try_deallocate(self, pool, addr, freed) }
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

  #[inline(always)]
  unsafe fn usable_len(&self, id: u32, _addr: usize, _old: Layout) -> usize {
    // SAFETY: The page map names `id` for this live slot.
    unsafe { self.live_slot_size_by_id(id) }
  }

  #[inline]
  fn live_allocs(&self) -> usize {
    self.slab_region_live_allocs()
  }

  fn meta_bytes(&self) -> usize {
    self.descriptor_bytes()
  }

  fn add_stats(&self, _pool: &GranulePool<C>, stats: &mut ArenaStats) {
    let slab = self.stats();
    stats.region_live_allocs = stats.region_live_allocs.saturating_add(slab.live_slots());
    stats.slab = Some(slab);
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline(always)]
  fn zero_on_free(&self) -> bool {
    SlabEngine::zero_on_free(self)
  }

  fn purge(&mut self, pool: &mut GranulePool<C>) -> usize {
    self.purge_to_pool(pool)
  }

  #[inline]
  fn has_cache(&self) -> bool {
    SlabEngine::has_cache(self)
  }

  fn flush(&mut self, pool: &mut GranulePool<C>) {
    SlabEngine::flush(self, pool);
  }

  fn granules_for(&self, layout: Layout) -> Option<u32> {
    ClassTable::<C>::class_for_general(layout.size(), layout.align()).map(|_| 1)
  }

  fn set_cache_limit(&mut self, pool: &mut GranulePool<C>, limit: usize) -> usize {
    self.set_empty_page_cache_limit(pool, limit)
  }

  #[cfg(test)]
  fn verify_invariants(&self, pool: &GranulePool<C>) {
    SlabEngine::verify_invariants(self, pool);
  }
}

/// TLSF over spans of the pool, and the blocks that are large enough for a huge span of their own.
pub struct Spans<P: TlsfProfile, C> {
  huge_direct_threshold: usize,
  huge_live_allocs: usize,
  zero_on_free: bool,
  tlsf: SpanTlsf<P, C>,
}

impl<P: TlsfProfile, C: Config> Engine<C> for Spans<P, C> {
  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type Shard = SyncTlsfShard<P, C>;

  const PRESENT: bool = true;

  fn min_granules(opts: &ArenaOptions) -> Result<usize, InitError> {
    let span = opts.tlsf().span_granules::<P>(C::GRANULE_SHIFT)?;
    Ok(span as usize)
  }

  unsafe fn new(
    pool: &mut GranulePool<C>,
    directory: usize,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    let zero_on_free = opts.memory().zero_on_free();
    let granule = granule_size(C::GRANULE_SHIFT);
    // SAFETY: The caller claims `directory` in this fresh pool for the engine.
    let tlsf = unsafe {
      SpanTlsf::new(
        pool,
        directory,
        opts.tlsf(),
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        pool.poisons(),
      )?
    };
    Ok(Self {
      huge_direct_threshold: checked_align_up(opts.tlsf().huge_direct_threshold(), granule)
        .unwrap_or(usize::MAX),
      huge_live_allocs: 0,
      zero_on_free,
      tlsf,
    })
  }

  #[inline(always)]
  fn allocate(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() >= self.huge_direct_threshold
      && let Ok(block) = self.allocate_alone(pool, layout, zeroed)
    {
      return Ok(block);
    }
    self.tlsf.allocate(pool, layout, zeroed)
  }

  #[inline(always)]
  fn allocate_alone(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let block = pool.alloc_huge(layout, zeroed)?;
    self.huge_live_allocs += 1;
    Ok(block)
  }

  #[inline]
  fn allocate_anywhere(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // An arena that is full of small blocks comes here each time that it refuses one.
    if self.tlsf.is_full() {
      return Err(AllocError);
    }
    self.tlsf.allocate_anywhere(pool, layout, zeroed)
  }

  #[inline]
  fn has_cache(&self) -> bool {
    self.tlsf.has_empty_spans()
  }

  fn granules_for(&self, layout: Layout) -> Option<u32> {
    bytes_to_granules_ceil(layout.size(), C::GRANULE_SHIFT)
  }

  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    pool: &mut GranulePool<C>,
    id: u32,
    addr: usize,
    _old: Layout,
    freed: impl FnOnce(usize),
  ) -> bool {
    // SAFETY: The page map names `id` for the span of this live block.
    unsafe {
      freed(self.tlsf.usable_len(addr));
      self.tlsf.deallocate_with_id(pool, id, addr);
    }
    false
  }

  #[inline(always)]
  unsafe fn deallocate_huge(&mut self, pool: &mut GranulePool<C>, start: u32, count: u32) {
    // SAFETY: The caller gives up this live huge span.
    unsafe { pool.deallocate_huge(start, count, self.zero_on_free) };
    self.huge_live_allocs -= 1;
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
    // SAFETY: `addr` names a live TLSF block that fits `old`, and the layouts fit `kind`.
    unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }
  }

  #[inline(always)]
  unsafe fn resize_huge_in_place(
    &mut self,
    pool: &mut GranulePool<C>,
    start: u32,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    let zeroed = kind == Resize::GrowZeroed;
    // SAFETY: `start` names a live huge span that fits `old`, and the layouts fit `kind`.
    unsafe { pool.resize_huge_in_place(start, old, new, zeroed, self.zero_on_free) }
  }

  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, addr: usize, _old: Layout) -> usize {
    // SAFETY: `addr` names a live TLSF block.
    unsafe { self.tlsf.usable_len(addr) }
  }

  #[inline]
  fn live_allocs(&self) -> usize {
    self
      .tlsf
      .live_allocs()
      .saturating_add(self.huge_live_allocs)
  }

  fn meta_bytes(&self) -> usize {
    self.tlsf.descriptor_bytes()
  }

  fn add_stats(&self, _pool: &GranulePool<C>, stats: &mut ArenaStats) {
    stats.region_live_allocs = stats.region_live_allocs.saturating_add(self.live_allocs());
    stats.tlsf = Some(self.tlsf.stats());
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline(always)]
  fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }

  fn purge(&mut self, pool: &mut GranulePool<C>) -> usize {
    self.tlsf.purge_to_pool(pool)
  }

  fn set_cache_limit(&mut self, pool: &mut GranulePool<C>, limit: usize) -> usize {
    self.tlsf.set_empty_span_cache_limit(pool, limit)
  }

  #[cfg(test)]
  fn verify_invariants(&self, pool: &GranulePool<C>) {
    // SAFETY: The composite passes the pool of this engine, and nobody changes either meanwhile.
    let live = unsafe { super::tlsf::verify_composite_invariants(&self.tlsf, pool) };
    assert_eq!(self.tlsf.live_allocs(), live);
    assert_eq!(self.huge_live_allocs, pool.huge_span_count());
  }
}

impl<C: Config> Engine<C> for EpochEngine<C> {
  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type Shard = SyncEpochShard<C>;

  const PRESENT: bool = true;

  fn min_granules(opts: &ArenaOptions) -> Result<usize, InitError> {
    Self::min_span_granules(opts.epoch())
  }

  unsafe fn new(
    pool: &mut GranulePool<C>,
    directory: usize,
    opts: &ArenaOptions,
  ) -> Result<Self, InitError> {
    // SAFETY: The caller claims `directory` in this fresh pool for the engine.
    unsafe { Self::new_with_directory(pool, directory, opts.epoch(), opts.memory().zero_on_free()) }
  }

  #[inline(always)]
  fn allocate_at_hand(&mut self, layout: Layout, zeroed: bool) -> Option<NonNull<[u8]>> {
    let block = EpochEngine::allocate_at_hand(self, layout)?;
    if zeroed {
      // SAFETY: The block is new, and all of its bytes belong to it.
      unsafe { block.cast::<u8>().as_ptr().write_bytes(0, block.len()) };
    }
    Some(block)
  }

  #[inline(always)]
  fn allocate(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if zeroed {
      self.allocate_zeroed(pool, layout)
    } else {
      EpochEngine::allocate(self, pool, layout)
    }
  }

  #[inline(always)]
  unsafe fn deallocate(
    &mut self,
    pool: &mut GranulePool<C>,
    _id: u32,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(usize),
  ) -> bool {
    freed(old.size());
    // SAFETY: `addr` and `old` identify a live block of this engine.
    unsafe { self.deallocate_addr(pool, addr, old) }
  }

  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    // SAFETY: The active chunk belongs to this engine alone, so a live block of the arena at an
    // address inside it is one of its blocks, and it fits `old`.
    unsafe { EpochEngine::try_deallocate_active(self, addr, old) }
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
    // SAFETY: `addr` names a live block that fits `old`, and the layouts fit `kind`.
    unsafe { EpochEngine::resize_in_place(self, addr, old, new, kind == Resize::GrowZeroed) }
  }

  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, _addr: usize, old: Layout) -> usize {
    // The engine returns exactly the requested size, so there is only one fitting size.
    old.size()
  }

  #[inline]
  fn live_allocs(&self) -> usize {
    self.epoch_region_live_allocs()
  }

  fn meta_bytes(&self) -> usize {
    self.descriptor_bytes()
  }

  fn add_stats(&self, pool: &GranulePool<C>, stats: &mut ArenaStats) {
    stats.region_live_allocs = stats
      .region_live_allocs
      .saturating_add(self.epoch_region_live_allocs());
    stats.epoch = Some(self.stats(pool));
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline(always)]
  fn zero_on_free(&self) -> bool {
    EpochEngine::zero_on_free(self)
  }

  fn purge(&mut self, pool: &mut GranulePool<C>) -> usize {
    self.purge_to_pool(pool)
  }

  #[inline]
  fn has_cache(&self) -> bool {
    self.has_empty_chunks()
  }

  fn flush(&mut self, pool: &mut GranulePool<C>) {
    EpochEngine::flush(self, pool);
  }

  fn granules_for(&self, layout: Layout) -> Option<u32> {
    EpochEngine::granules_for(self, layout)
  }

  fn advance_epoch(&mut self, pool: &mut GranulePool<C>) {
    EpochEngine::advance_epoch(self, pool);
  }

  fn reset_idle(&mut self, pool: &mut GranulePool<C>) {
    EpochEngine::reset_idle(self, pool);
  }

  fn try_reset_all(&mut self, pool: &mut GranulePool<C>) -> Result<(), Busy> {
    EpochEngine::try_reset_all(self, pool)
  }

  #[cfg(test)]
  fn verify_invariants(&self, pool: &GranulePool<C>) {
    EpochEngine::verify_invariants(self, pool);
  }
}
