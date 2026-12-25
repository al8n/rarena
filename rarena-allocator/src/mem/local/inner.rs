//! What stands behind a local arena: up to three engines over one pool, or one TLSF span.

use core::{
  alloc::{AllocError, Layout},
  mem::{MaybeUninit, offset_of},
  ptr::NonNull,
};

use super::{
  Accounting, Backend, OwnerToken, Resize, SliceBackend, build_pool_stats, finish_pool_purge,
  front::{Front, LARGEST},
};
#[cfg(any(feature = "std", feature = "alloc"))]
use crate::mem::footprint::Footprint;
use crate::mem::{
  config::{Config, MIN_GUARANTEED_ALIGN, NO_CLASS, TlsfProfile},
  engine::{Engine, EpochOf, Hybrid, SlabOf, SpansOf},
  error::{Busy, InitError},
  granule::{GranulePool, MetadataLayout, PageMapEntry, PageOwner, has_exact_bin},
  math::{granule_size, granules_to_bytes},
  options::{Metrics, Options, PurgeMode},
  region::Region,
  stats::{ArenaStats, MetricsTracker, PoolStats, PurgeReport},
  tlsf::{SpanBounds, TlsfCore},
};

type CountsOf<C> = Accounting<<<C as Config>::Metrics as Metrics>::Storage>;
type AllEngines<C> = (SlabOf<C>, SpansOf<C>, EpochOf<C>);

/// The engines of a configuration over one shared granule pool.
///
/// - The primary view asks the slab engine first, if a class fits. The rest goes to a huge span, from
///   the threshold on, and else to TLSF. An arena without these two serves it from the epoch engine.
/// - The epoch view asks the epoch engine alone.
/// - Both views free and resize any block, because the page map names its engine.
///
/// The region and everything that addresses it move together. No pointer leads to this value itself.
#[repr(C)]
pub struct LocalInner<'a, C: Config> {
  epoch: EpochOf<C>,
  region: Region<'a>,
  counts: CountsOf<C>,
  front: Front<C>,
  pool: GranulePool<C>,
  slab: SlabOf<C>,
  spans: SpansOf<C>,
  /// What the engines are made of, with the limits of the caches as they are now.
  opts: Options,
}

// The cursor of the epoch engine and the counts stay close together, before the large index of
// free runs in the pool.
const _: () = {
  type Inner = LocalInner<'static, Hybrid>;
  assert!(offset_of!(Inner, epoch) == 0);
  assert!(offset_of!(Inner, counts) < offset_of!(Inner, pool));
};

impl<'a, C: Config> LocalInner<'a, C> {
  const SLAB: bool = <SlabOf<C> as Engine<C>>::PRESENT;
  const SPANS: bool = <SpansOf<C> as Engine<C>>::PRESENT;
  const EPOCH: bool = <EpochOf<C> as Engine<C>>::PRESENT;
  const FRONT: bool = Self::SLAB && C::SPIKE_FRONT != 0;

  /// The granules that hold the first block of every engine, without the descriptors.
  fn min_granules(opts: &Options) -> Result<usize, InitError> {
    let slab = SlabOf::<C>::min_granules(opts)?;
    let spans = SpansOf::<C>::min_granules(opts)?;
    let epoch = EpochOf::<C>::min_granules(opts)?;
    slab
      .checked_add(spans)
      .and_then(|sum| sum.checked_add(epoch))
      .ok_or(InitError::CapacityTooSmall)
  }

  /// Checks everything that does not depend on the memory.
  fn validate(opts: &Options, owned: bool) -> Result<(), InitError> {
    opts.validate_config(C::GRANULE_SHIFT, owned, Self::EPOCH)?;
    Self::min_granules(opts)?;
    Ok(())
  }

  /// How a window of this length is divided, if it is long enough.
  fn layout(usable_len: usize, opts: &Options) -> Result<MetadataLayout, InitError> {
    let directories = Self::SLAB as usize + Self::SPANS as usize + Self::EPOCH as usize;
    let layout = MetadataLayout::for_granules(C::GRANULE_SHIFT, usable_len, directories)?;
    if (layout.num_span_granules() as usize) < Self::min_granules(opts)? {
      return Err(InitError::CapacityTooSmall);
    }
    Ok(layout)
  }

  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let layout = Self::layout(region.usable_len, &opts)?;
    region.initialize(layout.metadata_bytes, opts.memory())?;
    // SAFETY: Capacity was validated against this exact window and its prefix was just zeroed. The
    // pool is used only together with its owning region.
    let mut pool = unsafe {
      GranulePool::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    let engines = Self::engines(&mut pool, &opts);
    #[cfg(rarena_asan_poison)]
    if engines.is_err() && region.is_owned() {
      // SAFETY: Nothing was published. The region gives the window back and needs access to it.
      unsafe { crate::mem::granule::restore(region.usable_base, region.usable_len) };
    }
    let (slab, spans, epoch) = engines?;
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      epoch,
      front: Self::front(&region, &pool, &slab, &opts),
      region,
      counts,
      pool,
      slab,
      spans,
      opts,
    })
  }

  fn front(
    region: &Region<'a>,
    pool: &GranulePool<C>,
    slab: &SlabOf<C>,
    opts: &Options,
  ) -> Front<C> {
    Front::new(
      // SAFETY: The data begins behind the metadata.
      unsafe { region.usable_base.byte_add(pool.metadata_bytes()) },
      pool.num_data_granules() as usize,
      slab.classes(),
      opts.memory().zero_on_free(),
      #[cfg(rarena_asan_poison)]
      pool.poisons(),
    )
  }

  /// Gives every block in front back to its page.
  #[cold]
  #[inline(never)]
  fn flush_front(&mut self) {
    for cls in 0..C::SIZE_CLASSES.len() {
      self.flush_class(cls);
    }
  }

  fn flush_class(&mut self, cls: usize) {
    while let Some(block) = self.front.pop(cls) {
      // SAFETY: The block was a used slot of the slab engine, and it is nobody's now.
      unsafe { self.slab.take_back(&mut self.pool, block.addr().get()) };
    }
  }

  #[cold]
  #[inline(never)]
  fn close_front(&mut self, cls: usize) {
    self.flush_class(cls);
    self.front.close(cls);
  }

  /// Makes the engines of a fresh pool, each with a descriptor directory of its own.
  fn engines(pool: &mut GranulePool<C>, opts: &Options) -> Result<AllEngines<C>, InitError> {
    let spans_dir = Self::SLAB as usize;
    let epoch_dir = spans_dir + Self::SPANS as usize;
    // SAFETY: The pool is fresh, no two engines that are present share a directory, and the arena
    // keeps the pool and its backing for as long as the engines.
    unsafe {
      Ok((
        SlabOf::<C>::new(pool, 0, opts)?,
        SpansOf::<C>::new(pool, spans_dir, opts)?,
        EpochOf::<C>::new(pool, epoch_dir, opts)?,
      ))
    }
  }

  /// The way of a block whose slab page is not at hand: to find its class takes a search, or the page is
  /// an empty one that the engine has kept.
  #[inline(never)]
  fn allocate_cached(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    match self.slab.allocate_cached(layout, zeroed) {
      Some(block) => Ok(block),
      None => self.allocate_slow::<false>(layout, zeroed),
    }
  }

  /// What a view does when its first engine has nothing at hand.
  ///
  /// The hot path ends with this call, so nothing has to survive one there.
  #[cold]
  #[inline(never)]
  fn allocate_slow<const EPOCH_VIEW: bool>(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let block = if EPOCH_VIEW {
      self.epoch.allocate(&mut self.pool, layout, zeroed)
    } else {
      match self.slab.allocate(&mut self.pool, layout, zeroed) {
        Ok(block) => Ok(block),
        // A size without a class never goes to the epoch engine: it has a view of its own.
        Err(AllocError) => self.spans.allocate(&mut self.pool, layout, zeroed),
      }
    };
    match block {
      Ok(block) => Ok(block),
      Err(AllocError) => self.after_miss::<EPOCH_VIEW>(layout, zeroed),
    }
  }

  /// What is left when the engines of a view have refused a block: granules for the block alone, and
  /// then everything once more with every cache empty.
  #[cold]
  #[inline(never)]
  fn after_miss<const EPOCH_VIEW: bool>(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if !EPOCH_VIEW && let Ok(block) = self.spans.allocate_alone(&mut self.pool, layout, zeroed) {
      return Ok(block);
    }
    let run = if EPOCH_VIEW {
      self.epoch.run_for(layout)
    } else if Self::SPANS {
      self.spans.run_for(layout)
    } else {
      self.slab.run_for(layout)
    };
    // The caches stay if the block does not fit into an empty arena either.
    let run = run
      .filter(|&run| run <= self.pool.num_span_granules())
      .ok_or(AllocError)?;
    let kept = Self::FRONT && self.front.kept().0 != 0;
    if kept || self.slab.has_empty() || self.spans.has_empty() || self.epoch.has_empty() {
      if kept {
        self.flush_front();
      }
      self.slab.flush(&mut self.pool);
      self.spans.flush(&mut self.pool);
      self.epoch.flush(&mut self.pool);
      self.counts.diagnostics.record_scavenge();
    } else if has_exact_bin(run) {
      return Err(AllocError);
    }
    let Self {
      pool,
      slab,
      spans,
      epoch,
      ..
    } = self;
    pool.with_whole_bins(|pool| {
      if EPOCH_VIEW {
        return epoch.allocate(pool, layout, zeroed);
      }
      slab
        .allocate(pool, layout, zeroed)
        .or_else(|_| spans.allocate(pool, layout, zeroed))
        .or_else(|_| spans.allocate_alone(pool, layout, zeroed))
    })
  }

  /// `deallocate_region` for a block that is not a slab slot.
  #[inline(always)]
  unsafe fn deallocate_other(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(&mut CountsOf<C>, usize),
  ) -> bool {
    let counts = &mut self.counts;
    let freed = |len| freed(counts, len);
    match entry.owner(granule) {
      Some(PageOwner::TlsfSpan(id)) if Self::SPANS => {
        // SAFETY: The page map names `id` for this live block.
        unsafe { self.spans.deallocate(&mut self.pool, id, addr, old, freed) }
      }
      Some(PageOwner::HugeSpan { start, count }) if Self::SPANS => {
        freed(granules_to_bytes(count, C::GRANULE_SHIFT).unwrap_or(0));
        // SAFETY: `[start, start + count)` is the live huge span that starts at `addr`.
        unsafe { self.spans.deallocate_huge(&mut self.pool, start, count) };
        false
      }
      Some(PageOwner::BumpEpoch(id)) if Self::EPOCH => {
        // SAFETY: `addr` and `old` identify a live epoch block in `self.pool`.
        unsafe { self.epoch.deallocate(&mut self.pool, id, addr, old, freed) }
      }
      _ => {
        self.pool.ignore_free();
        false
      }
    }
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_other_cold(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(&mut CountsOf<C>, usize),
  ) -> bool {
    // SAFETY: Forwarded unchanged.
    unsafe { self.deallocate_other(granule, entry, addr, old, freed) }
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_epoch_cold(
    &mut self,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(&mut CountsOf<C>, usize),
  ) -> bool {
    // SAFETY: Caller guarantees `addr` and `old` identify a live region block outside active epoch.
    unsafe { self.deallocate_region(addr, old, freed) }
  }

  /// `resize_in_place` for a block that is not a slab slot.
  #[inline(always)]
  unsafe fn resize_other(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    match entry.owner(granule)? {
      PageOwner::TlsfSpan(id) if Self::SPANS => {
        // SAFETY: `addr` names a live TLSF block fitting `old`.
        unsafe { self.spans.resize_in_place(id, addr, old, new, kind) }.map(|b| (b, false))
      }
      PageOwner::HugeSpan { start, .. } if Self::SPANS => {
        // SAFETY: `start` names the live `HugeSpan` at `addr` fitting `old`.
        unsafe {
          self
            .spans
            .resize_huge_in_place(&mut self.pool, start, old, new, kind)
        }
        .map(|b| (b, false))
      }
      PageOwner::BumpEpoch(id) if Self::EPOCH => {
        // SAFETY: `addr` names a live epoch block fitting `old`.
        unsafe { self.epoch.resize_in_place(id, addr, old, new, kind) }.map(|b| (b, true))
      }
      _ => None,
    }
  }

  #[inline(never)]
  unsafe fn resize_other_outlined(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: Forwarded unchanged.
    unsafe { self.resize_other(granule, entry, addr, old, new, kind) }
  }

  #[cold]
  #[inline(never)]
  unsafe fn resize_epoch_cold(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: The caller names a live region block. If it belongs to the epoch engine, it is not at
    // the active tail, and the engine refuses it again.
    unsafe { self.resize_in_place(addr, old, new, kind) }
  }
}

#[cfg(rarena_asan_poison)]
impl<C: Config> Drop for LocalInner<'_, C> {
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: The last owner has exclusive access to this still-backed window. The region gives it
      // back afterwards and needs access to it.
      unsafe { crate::mem::granule::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<'a, C: Config> SliceBackend<'a> for LocalInner<'a, C> {
  fn try_borrowed(
    buf: &'a mut [MaybeUninit<u8>],
    opts: Options,
    _token: OwnerToken,
  ) -> Result<Self, InitError> {
    Self::validate(&opts, false)?;
    let region = Region::try_from_slice(buf, granule_size(C::GRANULE_SHIFT))?;
    Self::build(region, opts)
  }
}

impl<C: Config> Backend for LocalInner<'_, C> {
  type Tracker = <C::Metrics as Metrics>::Storage;

  const FALLBACK_GLOBAL: bool = C::ON_EXHAUSTED.falls_back();

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    Self::validate(&opts, true)?;
    let region = Region::try_new(opts.memory(), granule_size(C::GRANULE_SHIFT))?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn footprint(opts: &Options, control: usize) -> Result<Footprint, InitError> {
    Self::validate(opts, true)?;
    let region = Region::plan(opts.memory(), granule_size(C::GRANULE_SHIFT))?;
    let layout = Self::layout(region.usable_len, opts)?;
    let data = granules_to_bytes(layout.num_span_granules(), C::GRANULE_SHIFT)
      .ok_or(InitError::ExceedsMaxGranules)?;
    let metadata = layout.metadata_bytes;
    Ok(Footprint::new(region, opts, metadata, data, control, 0))
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  fn zero_on_free(&self) -> bool {
    if Self::SLAB {
      self.slab.zero_on_free()
    } else if Self::SPANS {
      self.spans.zero_on_free()
    } else {
      self.epoch.zero_on_free()
    }
  }

  fn class_map(&self) -> (usize, usize, *const u8) {
    (
      self.region.usable_base.addr().get() + self.pool.metadata_bytes(),
      self.pool.num_data_granules() as usize,
      self.slab.classes(),
    )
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
      .live_allocs()
      .saturating_add(self.spans.live_allocs())
      .saturating_add(self.epoch.live_allocs())
      .saturating_add(self.counts.fallback_live_allocs)
      - self.front.kept().0
  }

  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }

  fn take_ignored_frees(&mut self) -> u64 {
    core::mem::take(&mut self.pool.ignored_frees)
  }

  fn stats(&self) -> ArenaStats {
    let descriptor_bytes = self
      .slab
      .meta_bytes()
      .saturating_add(self.spans.meta_bytes())
      .saturating_add(self.epoch.meta_bytes());
    let mut stats = ArenaStats {
      pool: build_pool_stats(&self.region, &self.pool, descriptor_bytes),
      fallback_live_allocs: self.counts.fallback_live_allocs,
      fallback_live_bytes: self.counts.fallback_live_bytes,
      metrics: self.counts.metrics.snapshot(),
      ..ArenaStats::default()
    };
    self.slab.add_stats(&self.pool, &mut stats);
    let (blocks, bytes) = self.front.kept();
    stats.region_live_allocs -= blocks;
    if let Some(slab) = &mut stats.slab {
      slab.live_slots -= blocks;
      slab.live_slot_bytes -= bytes;
    }
    self.spans.add_stats(&self.pool, &mut stats);
    self.epoch.add_stats(&self.pool, &mut stats);
    stats
  }

  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    if Self::FRONT {
      self.flush_front();
    }
    let returned = self
      .slab
      .purge(&mut self.pool)
      .saturating_add(self.spans.purge(&mut self.pool))
      .saturating_add(self.epoch.purge(&mut self.pool));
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
    if Self::FRONT
      && layout.size().wrapping_sub(1) < LARGEST
      && layout.align() <= MIN_GUARANTEED_ALIGN
    {
      let cls = Front::<C>::class_of(layout.size());
      // SAFETY: The table has nothing above `NO_CLASS`.
      if let Some(block) = unsafe { self.front.take(cls, zeroed) } {
        return Ok(block);
      }
      if Front::<C>::CLOSES {
        // SAFETY: As above.
        unsafe { self.front.open(cls) };
      }
      if let Some(block) = self.slab.allocate_in_class(cls, zeroed) {
        return Ok(block);
      }
      return self.allocate_cached(layout, zeroed);
    }
    if Self::SLAB {
      return match self.slab.allocate_at_hand(layout, zeroed) {
        Some(block) => Ok(block),
        None if SlabOf::<C>::may_fit(layout) => self.allocate_cached(layout, zeroed),
        None => self.allocate_slow::<false>(layout, zeroed),
      };
    }
    if Self::SPANS {
      return match self.spans.allocate(&mut self.pool, layout, zeroed) {
        Ok(block) => Ok(block),
        Err(AllocError) => self.after_miss::<false>(layout, zeroed),
      };
    }
    self.allocate_epoch_region(layout, zeroed)
  }

  #[inline(always)]
  fn allocate_epoch_region(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    match self.epoch.allocate_at_hand(layout, zeroed) {
      Some(block) => Ok(block),
      None => self.allocate_slow::<true>(layout, zeroed),
    }
  }

  #[inline(always)]
  unsafe fn live_block_phys_len(&self, addr: usize, old: Layout) -> usize {
    if !Self::SLAB && !Self::SPANS {
      // SAFETY: Every region block belongs to the epoch engine, which does not look at the ID.
      return unsafe { self.epoch.usable_len(0, addr, old) };
    }
    let Some((granule, entry)) = self.pool.page_entry_for_addr(addr) else {
      return 0;
    };
    match entry.owner(granule) {
      Some(PageOwner::SmallSlab(id)) if Self::SLAB => {
        // SAFETY: The page map names `id` for this live slot.
        unsafe { self.slab.usable_len(id, addr, old) }
      }
      Some(PageOwner::TlsfSpan(id)) if Self::SPANS => {
        // SAFETY: The page map names `id` for this live block.
        unsafe { self.spans.usable_len(id, addr, old) }
      }
      Some(PageOwner::HugeSpan { count, .. }) if Self::SPANS => {
        granules_to_bytes(count, C::GRANULE_SHIFT).unwrap_or(0)
      }
      Some(PageOwner::BumpEpoch(id)) if Self::EPOCH => {
        // SAFETY: The page map names `id` for this live block.
        unsafe { self.epoch.usable_len(id, addr, old) }
      }
      _ => 0,
    }
  }

  #[inline(always)]
  unsafe fn deallocate_region(
    &mut self,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(&mut CountsOf<C>, usize),
  ) -> bool {
    if !Self::SLAB && !Self::SPANS {
      let freed = |len| freed(&mut self.counts, len);
      // SAFETY: Every region block belongs to the epoch engine. It asks its active chunk before the
      // page map, and does not look at the ID.
      return unsafe { self.epoch.deallocate(&mut self.pool, 0, addr, old, freed) };
    }
    if Self::FRONT {
      let off = addr.wrapping_sub(self.front.data.addr().get());
      let granule = off >> C::GRANULE_SHIFT;
      if granule < self.front.granules {
        // SAFETY: The map has a byte for each granule.
        let cls = unsafe { *self.front.classes.add(granule) } as usize;
        // SAFETY: The map names the class of the page. The caller gives the block up.
        if unsafe { self.front.put(cls, off) } {
          freed(&mut self.counts, Front::<C>::size_of(cls));
          return false;
        }
        if cls != NO_CLASS && Front::<C>::RING {
          freed(&mut self.counts, Front::<C>::size_of(cls));
          // SAFETY: The stack is full, and the caller gives the block up.
          let old = unsafe { self.front.swap(cls, off) }.addr().get();
          let granule = old.wrapping_sub(self.front.data.addr().get()) >> C::GRANULE_SHIFT;
          // SAFETY: The slot is free, and counts as used.
          unsafe {
            self
              .slab
              .free_beside(&mut self.pool, granule as u32, old, &mut [], |_| ())
          };
          return false;
        }
        if cls != NO_CLASS {
          let freed = |len| freed(&mut self.counts, len);
          let late = self.front.went_by(cls);
          let stack = self.front.stack(cls);
          // SAFETY: Only a slab page has a class. The slots in the stack are free and count as used.
          let forget = unsafe {
            self
              .slab
              .free_beside(&mut self.pool, granule as u32, addr, stack, freed)
          };
          if forget && Front::<C>::CLOSES {
            if late {
              self.close_front(cls);
            }
          } else if forget {
            self.front.forget(cls);
          }
          return false;
        }
      }
    }
    let Some((granule, entry)) = self.pool.page_entry_for_addr(addr) else {
      self.pool.ignore_free();
      return false;
    };
    if Self::SLAB {
      if let Some(id) = entry.slab_id() {
        let freed = |len| freed(&mut self.counts, len);
        // SAFETY: The page map names `id` for this live slot.
        return unsafe { self.slab.deallocate(&mut self.pool, id, addr, old, freed) };
      }
      // SAFETY: `entry` is the page map entry at `granule` for the live block at `addr`.
      return unsafe { self.deallocate_other_cold(granule, entry, addr, old, freed) };
    }
    // SAFETY: `entry` is the page map entry at `granule` for the live block at `addr`.
    unsafe { self.deallocate_other(granule, entry, addr, old, freed) }
  }

  #[inline(always)]
  unsafe fn deallocate_epoch_region(
    &mut self,
    addr: usize,
    old: Layout,
    freed: impl FnOnce(&mut CountsOf<C>, usize),
  ) -> bool {
    if !Self::SLAB && !Self::SPANS {
      // SAFETY: Forwarded unchanged.
      return unsafe { self.deallocate_region(addr, old, freed) };
    }
    // SAFETY: The active chunk is disjoint from the spans of all other engines and chunks.
    if let Some(rewound) = unsafe { self.epoch.try_deallocate_active(addr, old) } {
      freed(&mut self.counts, old.size());
      return rewound;
    }
    // SAFETY: The block is not in the active chunk. The page map names its engine.
    unsafe { self.deallocate_epoch_cold(addr, old, freed) }
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    if !Self::SLAB && !Self::SPANS {
      // SAFETY: Every region block belongs to the epoch engine, which does not look at the ID.
      return unsafe { self.epoch.resize_in_place(0, addr, old, new, kind) }.map(|b| (b, true));
    }
    let (granule, entry) = self.pool.page_entry_for_addr(addr)?;
    if Self::SLAB {
      if let Some(id) = entry.slab_id() {
        // SAFETY: The page map names `id` for this live slot.
        return unsafe { self.slab.resize_in_place(id, addr, old, new, kind) }.map(|b| (b, false));
      }
      if Self::SPANS || Self::EPOCH {
        // SAFETY: `entry` is the page map entry at `granule` for the live block at `addr`.
        return unsafe { self.resize_other_outlined(granule, entry, addr, old, new, kind) };
      }
      return None;
    }
    // SAFETY: `entry` is the page map entry at `granule` for the live block at `addr`.
    unsafe { self.resize_other(granule, entry, addr, old, new, kind) }
  }

  #[inline(always)]
  unsafe fn resize_in_place_epoch(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    // SAFETY: The active tail is disjoint from the blocks of all other engines. The epoch engine
    // looks at nothing else, and not at the ID.
    if let Some(block) = unsafe { self.epoch.resize_in_place(0, addr, old, new, kind) } {
      return Some((block, true));
    }
    if !Self::SLAB && !Self::SPANS {
      return None;
    }
    // SAFETY: The block is not at the active tail. The page map names its engine.
    unsafe { self.resize_epoch_cold(addr, old, new, kind) }
  }

  fn set_slab_empty_page_cache_limit(&mut self, limit: usize) -> usize {
    let slab = self.opts.slab().with_empty_page_cache_limit(limit);
    self.opts.set_slab(slab);
    self.slab.set_cache_limit(&mut self.pool, limit)
  }

  fn set_tlsf_empty_span_cache_limit(&mut self, limit: usize) -> usize {
    let tlsf = self.opts.tlsf().with_empty_span_cache_limit(limit);
    self.opts.set_tlsf(tlsf);
    self.spans.set_cache_limit(&mut self.pool, limit)
  }

  unsafe fn reset(&mut self) {
    let layout = self.pool.layout();
    // Whoever forgets a block leaves its bytes behind.
    let forgotten = self.total_live_allocs() != self.counts.fallback_live_allocs;
    let every_byte = forgotten && self.opts.memory().zero_on_free();
    // SAFETY: The caller has the whole region for itself. The pool and the engines, which are the last
    // to refer to it, are replaced below.
    let mut pool = unsafe {
      self.region.clear(layout.metadata_bytes, every_byte);
      GranulePool::new(
        self.region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        self.region.is_owned(),
      )
    };
    let Ok((slab, spans, epoch)) = Self::engines(&mut pool, &self.opts) else {
      unreachable!("the same steps have succeeded when the arena was made")
    };
    pool.ignored_frees = self.pool.ignored_frees;
    self.front = Self::front(&self.region, &pool, &slab, &self.opts);
    (self.pool, self.slab, self.spans, self.epoch) = (pool, slab, spans, epoch);
    self.counts.metrics.record_reset();
  }

  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
  }

  fn reset_idle_epochs(&mut self) {
    self.epoch.reset_idle(&mut self.pool);
  }

  fn try_reset_epochs(&mut self) -> Result<(), Busy> {
    self.epoch.try_reset_all(&mut self.pool)
  }

  #[cfg(test)]
  fn verify_invariants(&self) {
    self.slab.verify_invariants(&self.pool);
    self.spans.verify_invariants(&self.pool);
    self.epoch.verify_invariants(&self.pool);
    if !Self::SPANS {
      assert_eq!(self.pool.huge_span_count(), 0);
    }
  }
}

/// TLSF alone, over one span that covers the whole region: no pool, no page map and no descriptors.
///
/// Its free lists store offsets from the backing's aligned root, so moving the backend preserves
/// every block.
#[repr(C)]
pub struct LocalTlsf<'a, P: TlsfProfile, C: Config> {
  region_live_allocs: usize,
  split_threshold: usize,
  in_place_grow: bool,
  zero_on_free: bool,
  region: Region<'a>,
  /// The span over the whole region.
  bounds: SpanBounds,
  core: TlsfCore<P>,
  counts: CountsOf<C>,
}

impl<'a, P: TlsfProfile, C: Config> LocalTlsf<'a, P, C> {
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
      region,
      bounds,
      core,
      counts,
    })
  }
}

#[cfg(rarena_asan_poison)]
impl<P: TlsfProfile, C: Config> Drop for LocalTlsf<'_, P, C> {
  fn drop(&mut self) {
    if self.region.is_owned() && !self.region.is_leaked() {
      // SAFETY: the last owner has exclusive access to this still-backed
      // window. Restore it before the region releases the allocation.
      unsafe { crate::mem::tlsf::restore(self.region.usable_base, self.region.usable_len) };
    }
  }
}

impl<'a, P: TlsfProfile, C: Config> SliceBackend<'a> for LocalTlsf<'a, P, C> {
  fn try_borrowed(
    buf: &'a mut [MaybeUninit<u8>],
    opts: Options,
    _token: OwnerToken,
  ) -> Result<Self, InitError> {
    opts.validate_tlsf_standalone::<P>(false)?;
    let region = Region::try_from_slice(buf, P::MIN_ALIGN)?;
    Self::build(region, opts)
  }
}

impl<P: TlsfProfile, C: Config> Backend for LocalTlsf<'_, P, C> {
  type Tracker = <C::Metrics as Metrics>::Storage;

  const FALLBACK_GLOBAL: bool = C::ON_EXHAUSTED.falls_back();

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate_tlsf_standalone::<P>(true)?;
    let region = Region::try_new(opts.memory(), P::MIN_ALIGN)?;
    Self::build(region, opts)
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  fn footprint(opts: &Options, control: usize) -> Result<Footprint, InitError> {
    opts.validate_tlsf_standalone::<P>(true)?;
    let region = Region::plan(opts.memory(), P::MIN_ALIGN)?;
    // The bounds depend on the alignment of the window alone, not on where it is.
    let start = NonNull::new(core::ptr::without_provenance_mut(P::MIN_ALIGN))
      .ok_or(InitError::CapacityTooSmall)?;
    SpanBounds::new::<P>(start, region.usable_len, 0, region.usable_len)?;
    Ok(Footprint::new(
      region,
      opts,
      0,
      region.usable_len,
      control,
      0,
    ))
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
        reserved_bytes: region.raw_len,
        committed_bytes: region.committed_len,
        usable_bytes: region.usable_len,
        data_bytes: region.usable_len,
        locked_bytes: region.locked_len,
        ..PoolStats::default()
      },
      tlsf: Some(tlsf),
      region_live_allocs: self.region_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      fallback_live_bytes: self.counts.fallback_live_bytes,
      metrics: self.counts.metrics.snapshot(),
      ..ArenaStats::default()
    }
  }

  unsafe fn reset(&mut self) {
    // SAFETY: The caller has the whole region for itself. The old core, which is the last to refer to
    // it, is replaced here, and `bounds` describes this same window.
    unsafe {
      let every_byte = self.zero_on_free && self.region_live_allocs != 0;
      self.region.clear(0, every_byte);
      self.core = TlsfCore::standalone(
        self.region.usable_base,
        self.bounds,
        #[cfg(rarena_asan_poison)]
        self.region.is_owned(),
      );
    }
    self.region_live_allocs = 0;
    self.counts.metrics.record_reset();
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
  unsafe fn deallocate_region(
    &mut self,
    addr: usize,
    _old: Layout,
    freed: impl FnOnce(&mut CountsOf<C>, usize),
  ) -> bool {
    let root = self.region.usable_base;
    // SAFETY: The caller relinquishes the entire live block in this span.
    unsafe {
      freed(&mut self.counts, self.core.usable_len(root, addr));
      self.core.deallocate(root, addr, self.zero_on_free);
    }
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

  #[cfg(test)]
  fn verify_invariants(&self) {
    let (root, len) = self.bounds();
    // SAFETY: exclusive owner access keeps the index and its span stable.
    // The walker inspects only metadata, including while users own payloads.
    let live = unsafe { crate::mem::tlsf::verify_standalone_invariants(&self.core, root, len) };
    assert_eq!(self.region_live_allocs, live);
  }
}
