//! Per-shard Slab, TLSF, and counter-only Epoch engines for concurrent sharded arenas.
//!
//! Each shard is exclusively accessed under its Level-1 `shard[i].lock` and touches the shared
//! Level-2 `pool.lock` only on granule span acquisition or retirement. `SyncChunkMeta` fields
//! are accessed strictly via raw field pointers while live so foreign atomic `remote_frees`
//! updates never alias owner-only field mutations under Stacked or Tree Borrows.

#[cfg(not(all(loom, test)))]
use core::mem::size_of;
use core::{
  alloc::{AllocError, Layout},
  marker::PhantomData,
  num::NonZeroUsize,
  ptr::NonNull,
};

#[cfg(feature = "std")]
use super::super::region::run_physical_purge_with_advisor;
#[cfg(feature = "std")]
use super::super::stats::PurgeReport;
use super::super::{
  config::{
    ClassTable, FreeTracker, LUT_NONE, MAX_SLAB_CLASSES, MIN_GUARANTEED_ALIGN, Params,
    SizeClassTable, TlsfProfile, assert_slab_config,
  },
  engine::Slab,
  error::InitError,
  granule::{DESC_NONE, Span},
  local::Resize,
  math::{abs_align_pad, bytes_to_granules_ceil, granule_size, granules_to_bytes},
  options::{EpochOptions, TlsfOptions},
  slab::{FREE_NONE, PageListState, SlabAccess, SlabEngine, SlabMeta, scrub as slab_scrub},
  stats::{EpochStats, SlabStats, TlsfStats},
  tlsf::{Carve, SpanBounds, SpanState, TlsfCore, TlsfSpanMeta},
};
use super::{
  lock::SyncLock,
  pool::{
    AtomicPageMapEntry, AtomicPtr, AtomicU64, AtomicUsize, Ordering, SyncDescriptorPool,
    SyncGranuleSpanPool, SyncMetadataLayout, SyncPageOwner, SyncTagMode, lookup_dir_slot,
  },
};

/// Result tuple returned by [`SyncPoolOps::build_pool`].
pub type BuiltSyncPool<P> = (
  P,
  NonNull<AtomicU64>,
  Option<NonNull<AtomicPtr<u8>>>,
  Option<NonNull<AtomicPtr<u8>>>,
  Option<NonNull<AtomicPtr<u8>>>,
);

/// Sealed shared pool interface abstracting over `PAGE_SHIFT` without requiring
/// `generic_const_exprs`.
pub trait SyncPoolOps: Sized + Send {
  /// # Safety
  /// `root` must point to a granule-aligned, non-wrapping region matching `layout` whose metadata
  /// prefix `[0..metadata_reserved_bytes)` was just zeroed.
  unsafe fn build_pool(
    root: NonNull<u8>,
    layout: SyncMetadataLayout,
    slab_dir_idx: Option<usize>,
    tlsf_dir_idx: Option<usize>,
    epoch_dir_idx: Option<usize>,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Result<BuiltSyncPool<Self>, InitError>;

  fn alloc_huge(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError>;
  fn deallocate_huge_after_scrub(&mut self, start: u32, count: u32);
  fn shrink_huge_after_scrub(
    &mut self,
    start: u32,
    old_g: u32,
    new_g: u32,
  ) -> Option<NonNull<[u8]>>;

  /// # Safety
  /// `start` identifies an exclusively owned live `HugeSpan` fitting `old`.
  unsafe fn grow_or_same_huge_in_place(
    &mut self,
    start: u32,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<(NonNull<[u8]>, usize)>;

  fn internal_meta_active_bytes(&self) -> usize;
  fn num_data_granules(&self) -> u32;
  fn free_granule_count(&self) -> u32;
  fn largest_free_span_granules(&self) -> u32;

  #[cfg(feature = "std")]
  fn run_physical_purge(
    &self,
    data: usize,
    data_len: usize,
    root: usize,
    locked_len: usize,
    release_granularity: Option<usize>,
    advise: impl FnMut(usize, usize) -> Result<(), ()>,
  ) -> PurgeReport;

  /// # Safety
  /// Must be called at most once during exclusive last-owner teardown when no live allocations
  /// or concurrent readers remain.
  #[cfg(all(loom, test))]
  unsafe fn drop_loom_atomics(&mut self);
}

/// Level-2 shared pool state protected by `SyncCell::pool`.
pub struct PoolState<const PAGE_SHIFT: u32> {
  pub(crate) granules: SyncGranuleSpanPool<PAGE_SHIFT>,
  pub(crate) slab_descs: Option<SyncDescriptorPool<SlabMeta>>,
  pub(crate) tlsf_descs: Option<SyncDescriptorPool<TlsfSpanMeta>>,
  pub(crate) epoch_descs: Option<SyncDescriptorPool<SyncChunkMeta>>,
  pub(crate) total_epoch_chunks: usize,
}

impl<const PAGE_SHIFT: u32> SyncPoolOps for PoolState<PAGE_SHIFT> {
  unsafe fn build_pool(
    root: NonNull<u8>,
    layout: SyncMetadataLayout,
    slab_dir_idx: Option<usize>,
    tlsf_dir_idx: Option<usize>,
    epoch_dir_idx: Option<usize>,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Result<BuiltSyncPool<Self>, InitError> {
    // SAFETY: Caller guarantees validated capacity and zeroed metadata prefix.
    let granules = unsafe {
      SyncGranuleSpanPool::<PAGE_SHIFT>::new(
        root,
        layout,
        #[cfg(rarena_asan_poison)]
        poison,
      )
    };
    let pagemap = granules.pagemap_ptr();
    let slab_descs = match slab_dir_idx {
      Some(idx) => {
        // SAFETY: `idx` belongs exclusively to the slab descriptor pool in this fresh region.
        match unsafe { SyncDescriptorPool::<SlabMeta>::new(&granules, idx) } {
          Ok(d) => Some(d),
          Err(err) => {
            #[cfg(all(loom, test))]
            {
              let mut g = granules;
              // SAFETY: Rollback prior to publication.
              unsafe { g.drop_loom_atomics() };
            }
            return Err(err);
          }
        }
      }
      None => None,
    };
    let tlsf_descs = match tlsf_dir_idx {
      Some(idx) => {
        // SAFETY: `idx` belongs exclusively to the TLSF descriptor pool in this fresh region.
        match unsafe { SyncDescriptorPool::<TlsfSpanMeta>::new(&granules, idx) } {
          Ok(d) => Some(d),
          Err(err) => {
            #[cfg(all(loom, test))]
            {
              let mut g = granules;
              // SAFETY: Rollback prior to publication.
              unsafe { g.drop_loom_atomics() };
            }
            return Err(err);
          }
        }
      }
      None => None,
    };
    let epoch_descs = match epoch_dir_idx {
      Some(idx) => {
        // SAFETY: `idx` belongs exclusively to the epoch descriptor pool in this fresh region.
        match unsafe { SyncDescriptorPool::<SyncChunkMeta>::new(&granules, idx) } {
          Ok(d) => Some(d),
          Err(err) => {
            #[cfg(all(loom, test))]
            {
              let mut g = granules;
              // SAFETY: Rollback prior to publication.
              unsafe { g.drop_loom_atomics() };
            }
            return Err(err);
          }
        }
      }
      None => None,
    };
    let slab_dir = slab_descs.as_ref().map(SyncDescriptorPool::directory);
    let tlsf_dir = tlsf_descs.as_ref().map(SyncDescriptorPool::directory);
    let epoch_dir = epoch_descs.as_ref().map(SyncDescriptorPool::directory);
    Ok((
      Self {
        granules,
        slab_descs,
        tlsf_descs,
        epoch_descs,
        total_epoch_chunks: 0,
      },
      pagemap,
      slab_dir,
      tlsf_dir,
      epoch_dir,
    ))
  }

  #[inline]
  fn alloc_huge(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    self.granules.alloc_huge(layout, zeroed)
  }

  #[inline]
  fn deallocate_huge_after_scrub(&mut self, start: u32, count: u32) {
    self.granules.deallocate_huge_after_scrub(start, count);
  }

  #[inline]
  fn shrink_huge_after_scrub(
    &mut self,
    start: u32,
    old_g: u32,
    new_g: u32,
  ) -> Option<NonNull<[u8]>> {
    self.granules.shrink_huge_after_scrub(start, old_g, new_g)
  }

  #[inline]
  unsafe fn grow_or_same_huge_in_place(
    &mut self,
    start: u32,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<(NonNull<[u8]>, usize)> {
    // SAFETY: Caller guarantees `start` identifies an exclusively owned live `HugeSpan`.
    unsafe {
      self
        .granules
        .grow_or_same_huge_in_place(start, old, new, grow_zeroed)
    }
  }

  #[inline]
  fn internal_meta_active_bytes(&self) -> usize {
    let mut granules = 0u32;
    if let Some(d) = &self.slab_descs {
      granules = granules.saturating_add(d.active_meta_granules());
    }
    if let Some(d) = &self.tlsf_descs {
      granules = granules.saturating_add(d.active_meta_granules());
    }
    if let Some(d) = &self.epoch_descs {
      granules = granules.saturating_add(d.active_meta_granules());
    }
    granules_to_bytes(granules, PAGE_SHIFT).unwrap_or(0)
  }

  #[inline]
  fn num_data_granules(&self) -> u32 {
    self.granules.num_data_granules()
  }

  #[inline]
  fn free_granule_count(&self) -> u32 {
    self.granules.free_granule_count()
  }

  #[inline]
  fn largest_free_span_granules(&self) -> u32 {
    self.granules.largest_free_span_granules()
  }

  #[cfg(feature = "std")]
  fn run_physical_purge(
    &self,
    data: usize,
    data_len: usize,
    root: usize,
    locked_len: usize,
    release_granularity: Option<usize>,
    advise: impl FnMut(usize, usize) -> Result<(), ()>,
  ) -> PurgeReport {
    run_physical_purge_with_advisor(
      self.granules.free_runs(),
      data,
      data_len,
      root,
      locked_len,
      release_granularity,
      PAGE_SHIFT,
      advise,
    )
  }

  #[cfg(all(loom, test))]
  unsafe fn drop_loom_atomics(&mut self) {
    // SAFETY: Caller guarantees exclusive last-owner teardown with zero live allocations.
    unsafe { self.granules.drop_loom_atomics() };
  }
}

/// Failure classification from shard allocation distinguishing an unsupported request from pool
/// or chunk-cap exhaustion that may succeed after a coalesced cross-shard scavenge.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ShardAllocErr {
  /// Request does not fit the engine's size/alignment limits (scavenge cannot help).
  NotEligible,
  /// Underlying granule pool or `EpochOptions::max_chunks` is exhausted.
  PoolExhausted,
}

// The parameters of a slab shard as a configuration, for the parts that it shares with the local
// engine.
type SlabConfig<C, T, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32> =
  Params<Slab, C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>;
type SlabTable<C, T, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32> =
  ClassTable<SlabConfig<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>>;

/// Per-shard small-object slab engine sharing the global atomic `slab_dir` and `pool.lock`.
pub(crate) struct SyncSlabShard<
  C: SizeClassTable,
  T: FreeTracker,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
> {
  direct_meta: [Option<NonNull<u8>>; 257],
  partial_meta: [Option<NonNull<u8>>; MAX_SLAB_CLASSES],
  first_meta_granule: Option<NonNull<u8>>,
  partial_head: [u32; MAX_SLAB_CLASSES],
  full_head: [u32; MAX_SLAB_CLASSES],
  empty_head: [u32; MAX_SLAB_CLASSES],
  empty_count: [u32; MAX_SLAB_CLASSES],
  slab_dir: NonNull<AtomicPtr<u8>>,
  root: NonNull<u8>,
  live_allocs: usize,
  owned_pages: usize,
  zero_on_free: bool,
  #[cfg(rarena_asan_poison)]
  poison: bool,
  _marker: PhantomData<(C, T)>,
}

// SAFETY: Accessed exclusively while holding the enclosing `ShardSlot::lock`.
unsafe impl<C: SizeClassTable, T: FreeTracker, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32>
  Send for SyncSlabShard<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>
{
}

impl<C: SizeClassTable, T: FreeTracker, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32>
  SyncSlabShard<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>
{
  pub(crate) fn new(
    slab_dir: NonNull<AtomicPtr<u8>>,
    root: NonNull<u8>,
    zero_on_free: bool,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Self {
    const {
      assert_slab_config::<SlabConfig<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>>();
    }
    Self {
      direct_meta: [None; 257],
      partial_meta: [None; MAX_SLAB_CLASSES],
      first_meta_granule: None,
      partial_head: [DESC_NONE; MAX_SLAB_CLASSES],
      full_head: [DESC_NONE; MAX_SLAB_CLASSES],
      empty_head: [DESC_NONE; MAX_SLAB_CLASSES],
      empty_count: [0; MAX_SLAB_CLASSES],
      slab_dir,
      root,
      live_allocs: 0,
      owned_pages: 0,
      zero_on_free,
      #[cfg(rarena_asan_poison)]
      poison,
      _marker: PhantomData,
    }
  }

  #[inline(always)]
  fn access(&self) -> SlabAccess {
    SlabAccess {
      #[cfg(rarena_asan_poison)]
      poison: self.poison,
    }
  }

  #[inline]
  pub(crate) fn live_allocs(&self) -> usize {
    self.live_allocs
  }

  #[inline]
  pub(crate) fn owned_pages(&self) -> usize {
    self.owned_pages
  }

  /// # Safety
  /// `pid` must be a Live slab descriptor owned by this shard.
  #[inline(always)]
  unsafe fn meta_ptr(&self, pid: u32) -> NonNull<u8> {
    if (pid as usize) < (1usize << (PAGE_SHIFT - 6))
      && let Some(base) = self.first_meta_granule
    {
      // SAFETY: Directory slot 0 is write-once immutable after publication and `pid` fits in it.
      unsafe { base.byte_add((pid as usize) * core::mem::size_of::<SlabMeta>()) }
    } else {
      // SAFETY: `pid` was published to `slab_dir` with `Release` before entering this shard's lists.
      unsafe { lookup_dir_slot::<u8>(PAGE_SHIFT, self.slab_dir, pid) }
    }
  }

  #[inline(always)]
  fn set_partial_cache_ptr(&mut self, cls: usize, ptr: Option<NonNull<u8>>) {
    if let Some(slot) = self.partial_meta.get_mut(cls) {
      *slot = ptr;
    }
    if let Some(geom) = SlabTable::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>::CLASS_GEOM.get(cls) {
      let start = geom.lut_start as usize;
      let end = geom.lut_end as usize;
      if start < end
        && let Some(slice) = self.direct_meta.get_mut(start..end)
      {
        slice.fill(ptr);
      }
    }
  }

  #[inline]
  fn sync_partial_cache(&mut self, cls: usize) {
    let head = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
    let ptr = if head != DESC_NONE {
      // SAFETY: `head` is a Live descriptor owned by this shard.
      Some(unsafe { self.meta_ptr(head) })
    } else {
      None
    };
    self.set_partial_cache_ptr(cls, ptr);
  }

  fn push_front(
    heads: &mut [u32; MAX_SLAB_CLASSES],
    slab_dir: NonNull<AtomicPtr<u8>>,
    cls: usize,
    id: u32,
    state: PageListState,
  ) {
    let Some(head_slot) = heads.get_mut(cls) else {
      return;
    };
    let old_head = *head_slot;
    *head_slot = id;
    // SAFETY: `id` is exclusively owned by this shard under `shard.lock`.
    unsafe {
      let meta = lookup_dir_slot::<SlabMeta>(PAGE_SHIFT, slab_dir, id).as_mut();
      meta.prev = DESC_NONE;
      meta.next = old_head;
      meta.list_state = state;
    }
    if old_head != DESC_NONE {
      // SAFETY: `old_head` is a distinct Live descriptor owned by this shard.
      unsafe { lookup_dir_slot::<SlabMeta>(PAGE_SHIFT, slab_dir, old_head).as_mut() }.prev = id;
    }
  }

  fn unlink(
    heads: &mut [u32; MAX_SLAB_CLASSES],
    slab_dir: NonNull<AtomicPtr<u8>>,
    cls: usize,
    id: u32,
  ) {
    // SAFETY: `id` is exclusively owned by this shard and linked in `heads[cls]`.
    let (prev, next) = unsafe {
      let meta = lookup_dir_slot::<SlabMeta>(PAGE_SHIFT, slab_dir, id).as_mut();
      let p = meta.prev;
      let n = meta.next;
      meta.prev = DESC_NONE;
      meta.next = DESC_NONE;
      (p, n)
    };
    if prev != DESC_NONE {
      // SAFETY: `prev` is a distinct Live descriptor in the same shard list.
      unsafe { lookup_dir_slot::<SlabMeta>(PAGE_SHIFT, slab_dir, prev).as_mut() }.next = next;
    } else if let Some(head_slot) = heads.get_mut(cls) {
      *head_slot = next;
    }
    if next != DESC_NONE {
      // SAFETY: `next` is a distinct Live descriptor in the same shard list.
      unsafe { lookup_dir_slot::<SlabMeta>(PAGE_SHIFT, slab_dir, next).as_mut() }.prev = prev;
    }
  }

  #[cold]
  #[inline(never)]
  fn move_partial_head_to_full(&mut self, cls: usize) {
    let pid = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
    if pid != DESC_NONE {
      Self::unlink(&mut self.partial_head, self.slab_dir, cls, pid);
      self.sync_partial_cache(cls);
      Self::push_front(
        &mut self.full_head,
        self.slab_dir,
        cls,
        pid,
        PageListState::Full,
      );
    }
  }

  #[inline(always)]
  fn reactivate_empty_page(&mut self, cls: usize, pid: u32) -> NonNull<u8> {
    // SAFETY: `pid` is the Live head of `empty_head[cls]` owned by this shard.
    let meta_ptr = unsafe { self.meta_ptr(pid) };
    let old_partial = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
    // SAFETY: `meta_ptr` uniquely refers to `pid` under `shard.lock`.
    let next_empty = unsafe {
      let meta = meta_ptr.cast::<SlabMeta>().as_mut();
      let next_empty = meta.next;
      meta.prev = DESC_NONE;
      meta.next = old_partial;
      meta.list_state = PageListState::Partial;
      next_empty
    };
    if let Some(slot) = self.empty_head.get_mut(cls) {
      *slot = next_empty;
    }
    if next_empty != DESC_NONE {
      // SAFETY: `next_empty` is a distinct Live descriptor in this shard's empty list.
      unsafe { self.meta_ptr(next_empty).cast::<SlabMeta>().as_mut() }.prev = DESC_NONE;
    }
    if let Some(cnt) = self.empty_count.get_mut(cls) {
      *cnt -= 1;
    }
    if let Some(slot) = self.partial_head.get_mut(cls) {
      *slot = pid;
    }
    if old_partial != DESC_NONE {
      // SAFETY: `old_partial` is a distinct Live descriptor previously at `partial_head[cls]`.
      unsafe { self.meta_ptr(old_partial).cast::<SlabMeta>().as_mut() }.prev = pid;
    }
    self.set_partial_cache_ptr(cls, Some(meta_ptr));
    meta_ptr
  }

  #[inline(always)]
  fn alloc_from_partial_meta(
    &mut self,
    meta_raw: NonNull<u8>,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let access = self.access();
    let (slot_ptr, slot_size, became_full, cls) = {
      // SAFETY: `meta_raw` is a Live `Partial` descriptor exclusively owned by this shard.
      let meta = unsafe { meta_raw.cast::<SlabMeta>().as_mut() };
      // SAFETY: `meta` has at least one free slot (`used < slot_cap`).
      let slot_off =
        unsafe { access.tracker_alloc_slot::<SlabConfig<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>>(meta) }
          .ok_or(ShardAllocErr::PoolExhausted)?;
      let next_used = meta.used.wrapping_add(1);
      meta.used = next_used;
      let became_full = next_used == meta.slot_cap;
      // SAFETY: `slot_off` lies inside this shard's live granule page.
      let ptr = unsafe { meta.page_base.byte_add(slot_off) };
      (
        ptr,
        meta.slot_size as usize,
        became_full,
        meta.class_idx as usize,
      )
    };
    self.live_allocs += 1;
    if became_full {
      self.move_partial_head_to_full(cls);
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: The allocated slot belongs exclusively to the caller.
      unsafe { super::super::slab::unpoison_slot(slot_ptr, slot_size) };
    }
    if zeroed {
      // SAFETY: The caller exclusively owns `[0..slot_size)`.
      unsafe { slot_ptr.as_ptr().write_bytes(0, slot_size) };
    }
    Ok(NonNull::slice_from_raw_parts(slot_ptr, slot_size))
  }

  /// Resolves the slab class for `layout`, returning `None` if `layout` is not slab-eligible.
  #[inline(always)]
  pub(crate) fn class_for(layout: Layout) -> Option<usize> {
    let size = layout.size();
    let align = layout.align();
    if size <= 256 * MIN_GUARANTEED_ALIGN && align <= MIN_GUARANTEED_ALIGN {
      let idx = (size + (MIN_GUARANTEED_ALIGN - 1)) >> MIN_GUARANTEED_ALIGN.trailing_zeros();
      let cls = SlabTable::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>::LUT_SMALL
        .get(idx)
        .copied()?;
      return (cls != LUT_NONE).then_some(cls as usize);
    }
    SlabTable::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>::class_for_general(size, align)
  }

  /// Attempts to allocate strictly from this shard's cached `Partial` or `EmptyCached` pages
  /// without acquiring `pool.lock`.
  #[inline(always)]
  pub(crate) fn try_allocate_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let size = layout.size();
    let align = layout.align();
    if size <= 256 * MIN_GUARANTEED_ALIGN && align <= MIN_GUARANTEED_ALIGN {
      let idx = (size + (MIN_GUARANTEED_ALIGN - 1)) >> MIN_GUARANTEED_ALIGN.trailing_zeros();
      if let Some(ptr) = self.direct_meta.get(idx).copied().flatten() {
        return self.alloc_from_partial_meta(ptr, zeroed);
      }
      let cls = SlabTable::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>::LUT_SMALL
        .get(idx)
        .copied()
        .filter(|&c| c != LUT_NONE)
        .ok_or(ShardAllocErr::NotEligible)? as usize;
      let empty_id = self.empty_head.get(cls).copied().unwrap_or(DESC_NONE);
      if empty_id != DESC_NONE {
        let ptr = self.reactivate_empty_page(cls, empty_id);
        return self.alloc_from_partial_meta(ptr, zeroed);
      }
      return Err(ShardAllocErr::PoolExhausted);
    }

    let cls = SlabTable::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>::class_for_general(size, align)
      .ok_or(ShardAllocErr::NotEligible)?;
    if let Some(ptr) = self.partial_meta.get(cls).copied().flatten() {
      return self.alloc_from_partial_meta(ptr, zeroed);
    }
    let empty_id = self.empty_head.get(cls).copied().unwrap_or(DESC_NONE);
    if empty_id != DESC_NONE {
      let ptr = self.reactivate_empty_page(cls, empty_id);
      return self.alloc_from_partial_meta(ptr, zeroed);
    }
    Err(ShardAllocErr::PoolExhausted)
  }

  /// Acquires one fresh slab page from `pool_lock` for `layout`'s class and allocates a slot.
  #[cold]
  #[inline(never)]
  pub(crate) fn allocate_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let cls = Self::class_for(layout).ok_or(ShardAllocErr::NotEligible)?;
    let geom = SlabTable::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>::CLASS_GEOM
      .get(cls)
      .copied()
      .ok_or(ShardAllocErr::NotEligible)?;
    let root = self.root;
    let pid = pool_lock.with(|pool| {
      let PoolState {
        granules,
        slab_descs,
        ..
      } = pool;
      let descs = slab_descs.as_mut().ok_or(ShardAllocErr::NotEligible)?;
      descs
        .acquire(
          granules,
          1,
          granule_size(PAGE_SHIFT),
          |id| SyncTagMode::SmallSlab {
            pagemap_gen,
            owner_shard: shard_idx,
            desc_id: id,
          },
          |_| Ok(()),
          |span, _| {
            // SAFETY: `span.offset` lies inside `root`'s usable window.
            let page_base = unsafe { root.byte_add(span.offset) };
            SlabMeta::new::<SlabConfig<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>>(
              span, page_base, cls as u8, geom,
            )
          },
        )
        .map(|(pid, _, ())| pid)
        .map_err(|_| ShardAllocErr::PoolExhausted)
    })?;
    self.owned_pages += 1;

    if self.first_meta_granule.is_none() && (pid as usize) < (1usize << (PAGE_SHIFT - 6)) {
      // SAFETY: `pid` lies in directory slot 0, which was just published with `Release`.
      let base = unsafe { (&*self.slab_dir.as_ptr()).load(Ordering::Acquire) };
      self.first_meta_granule = NonNull::new(base);
    }

    // SAFETY: `pid` was just committed and belongs exclusively to this shard.
    let meta_ptr = unsafe { self.meta_ptr(pid) };
    if T::IS_BITMAP {
      // SAFETY: Fresh page granule is currently unpoisoned and exclusively owned by this shard.
      unsafe {
        SlabEngine::<SlabConfig<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>>::init_fresh_bitmap_words(
          meta_ptr.cast::<SlabMeta>().as_ref(),
        )
      };
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: Fresh granule is exclusively owned and unpoisoned.
      let page_base = unsafe { meta_ptr.cast::<SlabMeta>().as_ref() }.page_base;
      // SAFETY: Poison unused slot regions before linking into `Partial`.
      unsafe {
        super::super::slab::poison_fresh_page(page_base, geom, granule_size(PAGE_SHIFT));
      }
    }
    Self::push_front(
      &mut self.partial_head,
      self.slab_dir,
      cls,
      pid,
      PageListState::Partial,
    );
    self.set_partial_cache_ptr(cls, Some(meta_ptr));
    self.alloc_from_partial_meta(meta_ptr, zeroed)
  }

  /// Returns the physical slot size of a live slab allocation owned by this shard.
  ///
  /// # Safety
  /// `pid` names a live slab descriptor owned by this shard.
  #[inline(always)]
  pub(crate) unsafe fn live_slot_size_by_id(&self, pid: u32) -> usize {
    // SAFETY: `pid` is a Live descriptor exclusively owned by this shard.
    unsafe { self.meta_ptr(pid).cast::<SlabMeta>().as_ref() }.slot_size as usize
  }

  #[cold]
  #[inline(never)]
  fn retire_page(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>, pid: u32) {
    let (granule_start, page_base) = {
      // SAFETY: `pid` is a detached Live empty descriptor owned by this shard.
      let meta = unsafe { self.meta_ptr(pid).cast::<SlabMeta>().as_mut() };
      meta.list_state = PageListState::Retired;
      (meta.granule_start, meta.page_base)
    };
    // Unpoison the entire retired granule BEFORE clearing `PageMap` and releasing it back to the
    // shared granule pool so cross-engine reuse never encounters stale ASan shadow state.
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: The entire retired granule belongs exclusively to this shard prior to pool release.
      unsafe { super::super::slab::restore(page_base, granule_size(PAGE_SHIFT)) };
    }
    #[cfg(not(rarena_asan_poison))]
    let _ = page_base;
    pool_lock.with(|pool| {
      let PoolState {
        granules,
        slab_descs,
        ..
      } = pool;
      granules.release_span(granule_start, 1);
      if let Some(descs) = slab_descs.as_mut() {
        // SAFETY: `PageMap` and all shard lists are now free of `pid`.
        unsafe { descs.retire_id(pid) };
      }
    });
    self.owned_pages -= 1;
  }

  #[inline(never)]
  fn transition_on_dealloc(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    cache_limit: &AtomicUsize,
    cls: usize,
    pid: u32,
    used: u32,
  ) {
    // SAFETY: `pid` is exclusively owned by this shard under `shard.lock`.
    let meta_ptr = unsafe { self.meta_ptr(pid) };
    if used == 0 {
      // SAFETY: `meta_ptr` uniquely refers to `pid` in `partial_head[cls]`.
      let (prev, next) = unsafe {
        let meta = meta_ptr.cast::<SlabMeta>().as_mut();
        let p = meta.prev;
        let n = meta.next;
        meta.prev = DESC_NONE;
        meta.next = DESC_NONE;
        (p, n)
      };
      if prev != DESC_NONE {
        // SAFETY: `prev` is a distinct Live descriptor preceding `pid`.
        unsafe { self.meta_ptr(prev).cast::<SlabMeta>().as_mut() }.next = next;
      } else {
        if let Some(slot) = self.partial_head.get_mut(cls) {
          *slot = next;
        }
        // SAFETY: When present, `next` is a Live descriptor in `partial_head[cls]`.
        let next_ptr = (next != DESC_NONE).then(|| unsafe { self.meta_ptr(next) });
        self.set_partial_cache_ptr(cls, next_ptr);
      }
      if next != DESC_NONE {
        // SAFETY: `next` is a distinct Live descriptor following `pid`.
        unsafe { self.meta_ptr(next).cast::<SlabMeta>().as_mut() }.prev = prev;
      }
      let cached = self.empty_count.get(cls).copied().unwrap_or(0) as usize;
      let limit = cache_limit.load(Ordering::Acquire);
      if cached < limit {
        let old_empty = self.empty_head.get(cls).copied().unwrap_or(DESC_NONE);
        // SAFETY: `meta_ptr` uniquely refers to detached empty descriptor `pid`.
        unsafe {
          let meta = meta_ptr.cast::<SlabMeta>().as_mut();
          if !T::IS_BITMAP {
            meta.free_head_off = FREE_NONE;
            meta.bump_cursor = 0;
          }
          meta.prev = DESC_NONE;
          meta.next = old_empty;
          meta.list_state = PageListState::EmptyCached;
        }
        if let Some(slot) = self.empty_head.get_mut(cls) {
          *slot = pid;
        }
        if old_empty != DESC_NONE {
          // SAFETY: `old_empty` is a distinct Live descriptor previously at `empty_head[cls]`.
          unsafe { self.meta_ptr(old_empty).cast::<SlabMeta>().as_mut() }.prev = pid;
        }
        if let Some(cnt) = self.empty_count.get_mut(cls) {
          *cnt += 1;
        }
      } else {
        self.retire_page(pool_lock, pid);
      }
    } else {
      // SAFETY: `meta_ptr` uniquely refers to `pid` in `full_head[cls]`.
      let (prev, next) = unsafe {
        let meta = meta_ptr.cast::<SlabMeta>().as_mut();
        let p = meta.prev;
        let n = meta.next;
        (p, n)
      };
      if prev != DESC_NONE {
        // SAFETY: `prev` is a distinct Live descriptor preceding `pid`.
        unsafe { self.meta_ptr(prev).cast::<SlabMeta>().as_mut() }.next = next;
      } else if let Some(slot) = self.full_head.get_mut(cls) {
        *slot = next;
      }
      if next != DESC_NONE {
        // SAFETY: `next` is a distinct Live descriptor following `pid`.
        unsafe { self.meta_ptr(next).cast::<SlabMeta>().as_mut() }.prev = prev;
      }
      let old_partial = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
      // SAFETY: `meta_ptr` uniquely refers to detached descriptor `pid`.
      unsafe {
        let meta = meta_ptr.cast::<SlabMeta>().as_mut();
        meta.prev = DESC_NONE;
        meta.next = old_partial;
        meta.list_state = PageListState::Partial;
      }
      if let Some(slot) = self.partial_head.get_mut(cls) {
        *slot = pid;
      }
      if old_partial != DESC_NONE {
        // SAFETY: `old_partial` is a distinct Live descriptor previously at `partial_head[cls]`.
        unsafe { self.meta_ptr(old_partial).cast::<SlabMeta>().as_mut() }.prev = pid;
      }
      self.set_partial_cache_ptr(cls, Some(meta_ptr));
    }
  }

  /// Deallocates a live slab slot owned by this shard and returns its physical slot size.
  ///
  /// # Safety
  /// `pid` names the live slab page owned by this shard containing `addr`.
  #[inline(always)]
  pub(crate) unsafe fn deallocate_with_id(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    cache_limit: &AtomicUsize,
    pid: u32,
    addr: usize,
  ) -> usize {
    let ptr_off_in_page = addr & (granule_size(PAGE_SHIFT) - 1);
    let access = self.access();
    let zero_on_free = self.zero_on_free;
    let (slot_size, used, cap, cls) = {
      // SAFETY: `pid` is exclusively owned by this shard under `shard.lock`.
      let meta = unsafe { self.meta_ptr(pid).cast::<SlabMeta>().as_mut() };
      let slot_size = meta.slot_size as usize;
      // SAFETY: `ptr_off_in_page` lies inside this shard's live page.
      let slot_ptr = unsafe { meta.page_base.byte_add(ptr_off_in_page) };
      if zero_on_free {
        // SAFETY: Scrub entire physical slot BEFORE writing freelist link or updating bitmap bits.
        unsafe { slab_scrub(slot_ptr, slot_size) };
      }
      #[cfg(rarena_asan_poison)]
      if access.poison {
        // SAFETY: Poison relinquished slot before returning it to the tracker.
        unsafe { super::super::slab::poison_slot(slot_ptr, slot_size) };
      }
      // SAFETY: `ptr_off_in_page` identifies a live slot in `meta`'s page.
      unsafe {
        access
          .tracker_free_slot::<SlabConfig<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>>(meta, ptr_off_in_page)
      };
      let used = meta.used.wrapping_sub(1);
      meta.used = used;
      (slot_size, used, meta.slot_cap, meta.class_idx as usize)
    };
    self.live_allocs -= 1;
    if used.wrapping_sub(1) >= cap.wrapping_sub(2) {
      self.transition_on_dealloc(pool_lock, cache_limit, cls, pid, used);
    }
    slot_size
  }

  /// Attempts an in-place resize on a live slab slot owned by this shard.
  ///
  /// # Safety
  /// `pid` names the live slab page owned by this shard containing `addr` fitting `old`.
  #[inline(always)]
  pub(crate) unsafe fn resize_in_place_by_id(
    &self,
    pid: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: `pid` is exclusively owned by this shard under `shard.lock`.
    let meta = unsafe { self.meta_ptr(pid).cast::<SlabMeta>().as_ref() };
    let slot_size = meta.slot_size as usize;
    if new.size() <= slot_size && (addr & (new.align() - 1)) == 0 {
      let ptr_off_in_page = addr & (granule_size(PAGE_SHIFT) - 1);
      // SAFETY: `ptr_off_in_page` is the verified in-page offset of this live slot.
      let ptr = unsafe { meta.page_base.byte_add(ptr_off_in_page) };
      if grow_zeroed {
        // SAFETY: `old` fits inside `0..slot_size` and the caller owns the entire slot.
        unsafe {
          ptr
            .byte_add(old.size())
            .as_ptr()
            .write_bytes(0, slot_size - old.size());
        }
      }
      return Some(NonNull::slice_from_raw_parts(ptr, slot_size));
    }
    None
  }

  /// Trims each class's `EmptyCached` list down to `target_limit`, returning flushed bytes.
  pub(crate) fn trim_empty_cache(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    target_limit: usize,
  ) -> usize {
    let mut returned_pages = 0usize;
    let class_count = C::SLOTS.len();
    for cls in 0..class_count {
      while (self.empty_count.get(cls).copied().unwrap_or(0) as usize) > target_limit {
        let Some(pid) = self.empty_head.get(cls).copied() else {
          break;
        };
        if pid == DESC_NONE {
          break;
        }
        Self::unlink(&mut self.empty_head, self.slab_dir, cls, pid);
        if let Some(cnt) = self.empty_count.get_mut(cls) {
          *cnt -= 1;
        }
        self.retire_page(pool_lock, pid);
        returned_pages += 1;
      }
    }
    returned_pages.saturating_mul(granule_size(PAGE_SHIFT))
  }

  /// Accumulates this shard's slab occupancy into an aggregated `SlabStats`.
  pub(crate) fn accumulate_stats(&self, out: &mut SlabStats) {
    let class_count = C::SLOTS.len();
    for cls in 0..class_count {
      let mut cur = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
      while cur != DESC_NONE {
        // SAFETY: Every node on `partial_head[cls]` is a Live descriptor owned by this shard.
        let meta = unsafe { self.meta_ptr(cur).cast::<SlabMeta>().as_ref() };
        out.partial_pages += 1;
        let used = meta.used as usize;
        out.live_slots += used;
        out.live_slot_bytes = out
          .live_slot_bytes
          .saturating_add(used.saturating_mul(meta.slot_size as usize));
        out.free_slots_in_partial_pages = out
          .free_slots_in_partial_pages
          .saturating_add((meta.slot_cap as usize).saturating_sub(used));
        cur = meta.next;
      }

      let mut cur = self.full_head.get(cls).copied().unwrap_or(DESC_NONE);
      while cur != DESC_NONE {
        // SAFETY: Every node on `full_head[cls]` is a Live descriptor owned by this shard.
        let meta = unsafe { self.meta_ptr(cur).cast::<SlabMeta>().as_ref() };
        out.full_pages += 1;
        let used = meta.used as usize;
        out.live_slots += used;
        out.live_slot_bytes = out
          .live_slot_bytes
          .saturating_add(used.saturating_mul(meta.slot_size as usize));
        cur = meta.next;
      }

      out.empty_cached_pages += self.empty_count.get(cls).copied().unwrap_or(0) as usize;
    }
  }
}

/// Per-shard TLSF engine dynamically acquiring and retiring spans from the shared granule pool.
pub(crate) struct SyncTlsfShard<P: TlsfProfile, const PAGE_SHIFT: u32> {
  core: TlsfCore<P>,
  tlsf_dir: NonNull<AtomicPtr<u8>>,
  pagemap: NonNull<AtomicU64>,
  root: NonNull<u8>,
  metadata_reserved_bytes: usize,
  num_data_granules: u32,
  usable_len: usize,
  span_granules: u32,
  split_threshold: usize,
  in_place_grow: bool,
  zero_on_free: bool,
  live_allocs: usize,
  active_spans: usize,
  empty_span_list: u32,
  empty_spans_cached: usize,
  owned_spans: usize,
}

// SAFETY: Accessed exclusively while holding the enclosing `ShardSlot::lock`.
unsafe impl<P: TlsfProfile, const PAGE_SHIFT: u32> Send for SyncTlsfShard<P, PAGE_SHIFT> {}

impl<P: TlsfProfile, const PAGE_SHIFT: u32> SyncTlsfShard<P, PAGE_SHIFT> {
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn new(
    tlsf_dir: NonNull<AtomicPtr<u8>>,
    pagemap: NonNull<AtomicU64>,
    root: NonNull<u8>,
    metadata_reserved_bytes: usize,
    num_data_granules: u32,
    usable_len: usize,
    span_granules: u32,
    opts: TlsfOptions,
    zero_on_free: bool,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Self {
    Self {
      core: TlsfCore::new(
        #[cfg(rarena_asan_poison)]
        poison,
      ),
      tlsf_dir,
      pagemap,
      root,
      metadata_reserved_bytes,
      num_data_granules,
      usable_len,
      span_granules,
      split_threshold: opts.split_threshold(),
      in_place_grow: opts.in_place_grow(),
      zero_on_free,
      live_allocs: 0,
      active_spans: 0,
      empty_span_list: DESC_NONE,
      empty_spans_cached: 0,
      owned_spans: 0,
    }
  }

  #[inline]
  pub(crate) fn live_allocs(&self) -> usize {
    self.live_allocs
  }

  #[inline]
  pub(crate) fn owned_spans(&self) -> usize {
    self.owned_spans
  }

  #[inline]
  fn tlsf_span_id_from_off(&self, off: usize) -> Option<u32> {
    let g = off.checked_sub(self.metadata_reserved_bytes)? >> PAGE_SHIFT;
    if g >= self.num_data_granules as usize {
      return None;
    }
    // SAFETY: `g < num_data_granules` indexes an initialized operational `AtomicU64`.
    let raw = unsafe { &*self.pagemap.as_ptr().add(g) }.load(Ordering::Acquire);
    match AtomicPageMapEntry(raw).decode(g as u32) {
      Some(SyncPageOwner::TlsfSpan { desc_id, .. }) => Some(desc_id),
      _ => None,
    }
  }

  /// # Safety
  /// `id` must be a Live `TlsfSpanMeta` owned by this shard.
  #[inline(always)]
  unsafe fn meta_mut(&mut self, id: u32) -> &mut TlsfSpanMeta {
    // SAFETY: `id` is exclusively owned by this shard under `shard.lock`.
    unsafe { lookup_dir_slot::<TlsfSpanMeta>(PAGE_SHIFT, self.tlsf_dir, id).as_mut() }
  }

  /// # Safety
  /// `id` must be a Live `TlsfSpanMeta` owned by this shard.
  #[inline(always)]
  unsafe fn meta_ref(&self, id: u32) -> &TlsfSpanMeta {
    // SAFETY: `id` is exclusively owned by this shard under `shard.lock`.
    unsafe { lookup_dir_slot::<TlsfSpanMeta>(PAGE_SHIFT, self.tlsf_dir, id).as_ref() }
  }

  /// Attempts to allocate strictly from this shard's already-owned TLSF spans without holding
  /// `pool.lock`.
  #[inline]
  pub(crate) fn try_allocate_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    // SAFETY: Every bucket in `self.core` points into a retained span owned by this shard.
    let Some(plan) = (unsafe { self.core.find_candidate(self.root, layout) }) else {
      return Err(ShardAllocErr::PoolExhausted);
    };
    let id = self
      .tlsf_span_id_from_off(plan.hdr)
      .ok_or(ShardAllocErr::PoolExhausted)?;
    // SAFETY: `plan` is unchanged since `find_candidate`.
    let block = unsafe {
      self
        .core
        .allocate_from_block(self.root, plan, self.split_threshold, zeroed)
    }
    .map_err(|_| ShardAllocErr::PoolExhausted)?;
    let cached_links = {
      // SAFETY: `id` names the Live span owning `plan.hdr`.
      let meta = unsafe { self.meta_mut(id) };
      meta.live_allocs += 1;
      if meta.cache_state == SpanState::EmptyCached {
        let links = (meta.prev, meta.next);
        meta.prev = DESC_NONE;
        meta.next = DESC_NONE;
        meta.cache_state = SpanState::Active;
        Some(links)
      } else {
        None
      }
    };
    if let Some((prev, next)) = cached_links {
      if prev == DESC_NONE {
        self.empty_span_list = next;
      } else {
        // SAFETY: `prev` is a Live cached span in this shard.
        unsafe { self.meta_mut(prev) }.next = next;
      }
      if next != DESC_NONE {
        // SAFETY: `next` is a Live cached span in this shard.
        unsafe { self.meta_mut(next) }.prev = prev;
      }
      self.empty_spans_cached -= 1;
      self.active_spans += 1;
    }
    self.live_allocs += 1;
    Ok(block)
  }

  /// Acquires a fresh TLSF span from `pool_lock` and carves `layout` from it.
  #[cold]
  #[inline(never)]
  pub(crate) fn allocate_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let root = self.root;
    let usable_len = self.usable_len;
    let span_granules = self.span_granules;
    let plan = pool_lock.with(|pool| {
      // If even a granule-aligned span of `span_granules` cannot fit `layout`, fail as NotEligible
      // so caller doesn't waste a scavenge pass.
      let mut fit_failed = false;
      let PoolState {
        granules,
        tlsf_descs,
        ..
      } = pool;
      let descs = tlsf_descs.as_mut().ok_or(ShardAllocErr::NotEligible)?;
      let acquired = descs.acquire(
        granules,
        span_granules,
        granule_size(PAGE_SHIFT),
        |id| SyncTagMode::TlsfSpan {
          pagemap_gen,
          owner_shard: shard_idx,
          desc_id: id,
        },
        |span| {
          let end = span.offset.checked_add(span.bytes).ok_or(AllocError)?;
          let bounds =
            SpanBounds::new::<P>(root, usable_len, span.offset, end).map_err(|_| AllocError)?;
          match Carve::fresh::<P>(root, bounds, layout) {
            Some(plan) => Ok((bounds, plan)),
            None => {
              fit_failed = true;
              Err(AllocError)
            }
          }
        },
        |span, (bounds, _)| TlsfSpanMeta {
          span,
          first_hdr_off: bounds.first_header,
          sentinel_off: bounds.end_sentinel,
          live_allocs: 1,
          prev: DESC_NONE,
          next: DESC_NONE,
          cache_state: SpanState::Active,
        },
      );
      match acquired {
        Ok((_, _, (_, plan))) => Ok(plan),
        Err(_) if fit_failed => Err(ShardAllocErr::NotEligible),
        Err(_) => Err(ShardAllocErr::PoolExhausted),
      }
    })?;
    self.active_spans += 1;
    self.owned_spans += 1;
    self.live_allocs += 1;
    // SAFETY: Fresh span was validated and published atomically under `pool.lock`.
    Ok(unsafe {
      self
        .core
        .allocate_fresh(root, plan, self.split_threshold, zeroed)
    })
  }

  /// # Safety
  /// `addr` identifies a live TLSF allocation owned by this shard.
  #[inline]
  pub(crate) unsafe fn usable_len(&self, addr: usize) -> usize {
    // SAFETY: The live block keeps its span owned by this shard.
    unsafe { self.core.usable_len(self.root, addr) }
  }

  /// # Safety
  /// `addr` identifies a live TLSF allocation owned by this shard fitting `old`.
  #[inline]
  pub(crate) unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Owned exclusively under `shard.lock`.
    unsafe {
      self.core.resize_in_place(
        self.root,
        addr,
        old,
        new,
        kind,
        self.split_threshold,
        self.in_place_grow,
        self.zero_on_free,
      )
    }
  }

  fn unlink_cached(&mut self, id: u32) {
    // SAFETY: `id` is a Live cached span owned by this shard.
    let (prev, next) = unsafe {
      let meta = self.meta_mut(id);
      let links = (meta.prev, meta.next);
      meta.prev = DESC_NONE;
      meta.next = DESC_NONE;
      links
    };
    if prev == DESC_NONE {
      self.empty_span_list = next;
    } else {
      // SAFETY: `prev` is a Live cached span in this shard.
      unsafe { self.meta_mut(prev) }.next = next;
    }
    if next != DESC_NONE {
      // SAFETY: `next` is a Live cached span in this shard.
      unsafe { self.meta_mut(next) }.prev = prev;
    }
    self.empty_spans_cached -= 1;
  }

  fn retire_span(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>, id: u32) -> usize {
    let span = {
      // SAFETY: Final typed access to detached empty Live descriptor `id`.
      let meta = unsafe { self.meta_mut(id) };
      meta.cache_state = SpanState::Retired;
      meta.span
    };
    // Unpoison the entire retired span BEFORE clearing `PageMap` and returning granules to the
    // shared granule pool so cross-engine reuse never sees stale ASan poison.
    #[cfg(rarena_asan_poison)]
    if self.core.is_poisoned() {
      // SAFETY: Entire retired span belongs exclusively to this shard prior to pool release.
      unsafe { super::super::tlsf::restore(self.root.byte_add(span.offset), span.bytes) };
    }
    pool_lock.with(|pool| {
      let PoolState {
        granules,
        tlsf_descs,
        ..
      } = pool;
      granules.release_span(span.start, span.count);
      if let Some(descs) = tlsf_descs.as_mut() {
        // SAFETY: `PageMap`, cache list, and TLSF buckets are now completely free of `id`.
        unsafe { descs.retire_id(id) };
      }
    });
    self.owned_spans -= 1;
    span.bytes
  }

  /// Deallocates a live TLSF allocation owned by this shard and returns its physical payload size.
  ///
  /// # Safety
  /// `id` names the live TLSF span owned by this shard containing `addr`.
  #[inline]
  pub(crate) unsafe fn deallocate_with_id(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    cache_limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Exclusive ownership under `shard.lock`.
    let Some(merged) = (unsafe { self.core.coalesce(self.root, addr, self.zero_on_free) }) else {
      return 0;
    };
    let prev_phys = merged.prev_phys;
    self.live_allocs -= 1;
    let remaining = {
      // SAFETY: `id` names the Active span owning `addr`.
      let meta = unsafe { self.meta_mut(id) };
      meta.live_allocs -= 1;
      meta.live_allocs
    };
    if remaining != 0 {
      // SAFETY: Other allocations remain live in this span.
      unsafe { self.core.publish(self.root, merged) };
      return prev_phys;
    }

    self.active_spans -= 1;
    let limit = cache_limit.load(Ordering::Acquire);
    if self.empty_spans_cached < limit {
      // SAFETY: Coalescing the final allocation detached the entire span extent.
      unsafe { self.core.publish(self.root, merged) };
      let old_head = self.empty_span_list;
      // SAFETY: `id` is exclusively owned by this shard.
      unsafe {
        let meta = self.meta_mut(id);
        meta.cache_state = SpanState::EmptyCached;
        meta.prev = DESC_NONE;
        meta.next = old_head;
      }
      if old_head != DESC_NONE {
        // SAFETY: `old_head` is a distinct Live cached span in this shard.
        unsafe { self.meta_mut(old_head) }.prev = id;
      }
      self.empty_span_list = id;
      self.empty_spans_cached += 1;
    } else {
      let _ = self.retire_span(pool_lock, id);
    }
    prev_phys
  }

  /// Retires cached empty spans above `limit` back to `pool_lock`, returning flushed bytes.
  pub(crate) fn trim_empty_cache(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    limit: usize,
  ) -> usize {
    let mut bytes = 0usize;
    while self.empty_spans_cached > limit {
      let id = self.empty_span_list;
      if id == DESC_NONE {
        break;
      }
      self.unlink_cached(id);
      // SAFETY: Detached cache span remains Live while unlinking its single maximal free block.
      unsafe {
        let meta = self.meta_ref(id);
        self.core.unlink(
          self.root,
          meta.first_hdr_off,
          meta.sentinel_off - meta.first_hdr_off,
        );
      }
      bytes = bytes.saturating_add(self.retire_span(pool_lock, id));
    }
    bytes
  }

  /// Accumulates this shard's TLSF stats into an aggregated `TlsfStats`.
  pub(crate) fn accumulate_stats(&self, out: &mut TlsfStats) {
    // SAFETY: Every linked block belongs to a retained span of this shard.
    let s = unsafe {
      self
        .core
        .stats(self.root, self.active_spans, self.empty_spans_cached, 0)
    };
    out.free_blocks = out.free_blocks.saturating_add(s.free_blocks());
    out.free_bytes = out.free_bytes.saturating_add(s.free_bytes());
    out.largest_free_block_bytes = out
      .largest_free_block_bytes
      .max(s.largest_free_block_bytes());
    out.active_spans = out.active_spans.saturating_add(s.active_spans());
    out.empty_cached_spans = out
      .empty_cached_spans
      .saturating_add(s.empty_cached_spans());
  }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum SyncChunkState {
  Active = 0,
  Sealed = 1,
  SealedEmpty = 2,
  Idle = 3,
  Oversize = 4,
  Retired = 5,
}

/// 64-byte cache-line-aligned descriptor for one concurrent epoch chunk.
///
/// While a chunk is `Active`, `Sealed`, or `Oversize`, neither foreign threads nor the owning
/// shard may form `&SyncChunkMeta` or `&mut SyncChunkMeta`: foreign threads project strictly
/// `&*(&raw const (*ptr).remote_frees)`, and the owning shard reads/writes owner-only fields
/// strictly through raw field pointers so byte-range borrows stay pairwise disjoint.
#[repr(C, align(64))]
pub(crate) struct SyncChunkMeta {
  generation: u64,
  offset: usize,
  cap: usize,
  local_net_allocs: usize,
  pub(crate) remote_frees: AtomicUsize,
  start: u32,
  count: u32,
  prev: u32,
  next: u32,
  state: SyncChunkState,
}

#[cfg(not(all(loom, test)))]
const _: () =
  assert!(size_of::<SyncChunkMeta>() == 64 && core::mem::align_of::<SyncChunkMeta>() == 64);

impl SyncChunkMeta {
  #[inline]
  fn new(span: Span, state: SyncChunkState, generation: u64) -> Self {
    Self {
      generation,
      offset: span.offset,
      cap: span.bytes,
      local_net_allocs: usize::from(state == SyncChunkState::Oversize),
      remote_frees: AtomicUsize::new(0),
      start: span.start,
      count: span.count,
      prev: DESC_NONE,
      next: DESC_NONE,
      state,
    }
  }
}

/// Projects `&AtomicUsize` for `remote_frees` without forming `&SyncChunkMeta`.
///
/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` valid for `'a`.
#[inline(always)]
pub(crate) unsafe fn chunk_remote_frees<'a>(ptr: *mut SyncChunkMeta) -> &'a AtomicUsize {
  // SAFETY: Raw field projection avoids retagging owner-only sibling fields.
  let field: *const AtomicUsize = unsafe { &raw const (*ptr).remote_frees };
  // SAFETY: `ptr` points to a committed `Live` `SyncChunkMeta` valid for `'a`.
  unsafe { &*field }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_read_generation(ptr: *mut SyncChunkMeta) -> u64 {
  // SAFETY: Owner-only field accessed exclusively under `shard.lock`.
  unsafe { (&raw const (*ptr).generation).read() }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_write_generation(ptr: *mut SyncChunkMeta, v: u64) {
  // SAFETY: Owner-only field accessed exclusively under `shard.lock`.
  unsafe { (&raw mut (*ptr).generation).write(v) };
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_read_offset(ptr: *mut SyncChunkMeta) -> usize {
  // SAFETY: Immutable field after commit.
  unsafe { (&raw const (*ptr).offset).read() }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_read_cap(ptr: *mut SyncChunkMeta) -> usize {
  // SAFETY: Immutable field after commit.
  unsafe { (&raw const (*ptr).cap).read() }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_read_local_net(ptr: *mut SyncChunkMeta) -> usize {
  // SAFETY: Owner-only field accessed exclusively under `shard.lock`.
  unsafe { (&raw const (*ptr).local_net_allocs).read() }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_write_local_net(ptr: *mut SyncChunkMeta, v: usize) {
  // SAFETY: Owner-only field accessed exclusively under `shard.lock`.
  unsafe { (&raw mut (*ptr).local_net_allocs).write(v) };
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_read_start_count(ptr: *mut SyncChunkMeta) -> (u32, u32) {
  // SAFETY: Immutable fields after commit.
  unsafe {
    (
      (&raw const (*ptr).start).read(),
      (&raw const (*ptr).count).read(),
    )
  }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_read_prev_next(ptr: *mut SyncChunkMeta) -> (u32, u32) {
  // SAFETY: Owner-only list link fields accessed exclusively under `shard.lock`.
  unsafe {
    (
      (&raw const (*ptr).prev).read(),
      (&raw const (*ptr).next).read(),
    )
  }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_write_prev(ptr: *mut SyncChunkMeta, v: u32) {
  // SAFETY: Owner-only list link field accessed exclusively under `shard.lock`.
  unsafe { (&raw mut (*ptr).prev).write(v) };
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_write_next(ptr: *mut SyncChunkMeta, v: u32) {
  // SAFETY: Owner-only list link field accessed exclusively under `shard.lock`.
  unsafe { (&raw mut (*ptr).next).write(v) };
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_read_state(ptr: *mut SyncChunkMeta) -> SyncChunkState {
  // SAFETY: Owner-only field accessed exclusively under `shard.lock`.
  unsafe { (&raw const (*ptr).state).read() }
}

/// # Safety
/// `ptr` must point to a committed `Live` `SyncChunkMeta` exclusively owned by the current shard.
#[inline(always)]
unsafe fn chunk_write_state(ptr: *mut SyncChunkMeta, v: SyncChunkState) {
  // SAFETY: Owner-only field accessed exclusively under `shard.lock`.
  unsafe { (&raw mut (*ptr).state).write(v) };
}

#[derive(Clone, Copy)]
struct Placement {
  start: usize,
  end: usize,
}

#[inline]
fn placement(base: usize, cursor: usize, cap: usize, layout: Layout) -> Option<Placement> {
  let start = cursor.checked_add(abs_align_pad(base, cursor, layout.align())?)?;
  let end = start.checked_add(layout.size())?;
  (end <= cap).then_some(Placement { start, end })
}

#[cold]
#[inline(never)]
unsafe fn epoch_scrub(block: NonNull<u8>, len: usize) {
  // SAFETY: Caller exclusively owns these relinquished payload bytes.
  unsafe { block.as_ptr().write_bytes(0, len) };
}

const EPOCH_SWEEP_BUDGET: usize = 64;

/// Per-shard bump-epoch engine using counter-only remote frees so arbitrary 1-byte align-1
/// allocations require zero intrusive payload pointers.
pub(crate) struct SyncEpochShard<
  const PAGE_SHIFT: u32,
  const TAIL_LIFO: bool,
  const AUTO_RESET: bool,
> {
  active_ptr: NonNull<u8>,
  active_end: usize,
  active_base: NonNull<u8>,
  active_local_net_allocs: usize,
  active_remote_frees: Option<NonNull<AtomicUsize>>,
  active: Option<u32>,
  epoch_dir: NonNull<AtomicPtr<u8>>,
  root: NonNull<u8>,
  chunk_granules: u32,
  chunk_cap: usize,
  initial_chunks: usize,
  max_chunks: Option<usize>,
  release_excess_chunks: bool,
  zero_on_free: bool,
  idle_head: u32,
  idle_len: usize,
  sealed_empty_head: u32,
  sealed_head: u32,
  sealed_cursor: u32,
  oversize_head: u32,
  oversize_cursor: u32,
  owned_ordinary_chunks: usize,
  owned_oversize_chunks: usize,
}

// SAFETY: Accessed exclusively while holding the enclosing `ShardSlot::lock`.
unsafe impl<const PAGE_SHIFT: u32, const TAIL_LIFO: bool, const AUTO_RESET: bool> Send
  for SyncEpochShard<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>
{
}

impl<const PAGE_SHIFT: u32, const TAIL_LIFO: bool, const AUTO_RESET: bool>
  SyncEpochShard<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>
{
  pub(crate) fn new(
    epoch_dir: NonNull<AtomicPtr<u8>>,
    root: NonNull<u8>,
    opts: EpochOptions,
    zero_on_free: bool,
  ) -> Result<Self, InitError> {
    let chunk_granules =
      bytes_to_granules_ceil(opts.chunk_size(), PAGE_SHIFT).ok_or(InitError::InvalidOptions)?;
    let chunk_cap =
      granules_to_bytes(chunk_granules, PAGE_SHIFT).ok_or(InitError::CapacityTooSmall)?;
    let sentinel = Self::empty_ptr();
    Ok(Self {
      active_ptr: sentinel,
      active_end: sentinel.addr().get(),
      active_base: sentinel,
      active_local_net_allocs: 0,
      active_remote_frees: None,
      active: None,
      epoch_dir,
      root,
      chunk_granules,
      chunk_cap,
      initial_chunks: opts.initial_chunks(),
      max_chunks: opts.max_chunks(),
      release_excess_chunks: opts.release_excess_chunks(),
      zero_on_free,
      idle_head: DESC_NONE,
      idle_len: 0,
      sealed_empty_head: DESC_NONE,
      sealed_head: DESC_NONE,
      sealed_cursor: DESC_NONE,
      oversize_head: DESC_NONE,
      oversize_cursor: DESC_NONE,
      owned_ordinary_chunks: 0,
      owned_oversize_chunks: 0,
    })
  }

  #[inline]
  fn empty_ptr() -> NonNull<u8> {
    let addr = NonZeroUsize::new(granule_size(PAGE_SHIFT)).unwrap_or(NonZeroUsize::MIN);
    NonNull::without_provenance(addr)
  }

  #[inline]
  pub(crate) fn owned_ordinary_chunks(&self) -> usize {
    self.owned_ordinary_chunks
  }

  #[inline]
  pub(crate) fn owned_oversize_chunks(&self) -> usize {
    self.owned_oversize_chunks
  }

  #[inline]
  pub(crate) fn active_cap(&self) -> usize {
    self.active_end - self.active_base.addr().get()
  }

  #[inline]
  pub(crate) fn active_cursor(&self) -> usize {
    self.active_ptr.addr().get() - self.active_base.addr().get()
  }

  /// # Safety
  /// `id` must refer to a committed `Live` `SyncChunkMeta` owned by this shard.
  #[inline(always)]
  unsafe fn chunk_ptr(&self, id: u32) -> *mut SyncChunkMeta {
    // SAFETY: `id` was published to `epoch_dir` with `Release`.
    unsafe { lookup_dir_slot::<SyncChunkMeta>(PAGE_SHIFT, self.epoch_dir, id).as_ptr() }
  }

  /// Returns exact live count of the active chunk using `Acquire` on `remote_frees`.
  #[inline]
  fn active_live(&self) -> usize {
    if self.active_local_net_allocs == 0 {
      return 0;
    }
    let remote = match self.active_remote_frees {
      Some(rf) => {
        // SAFETY: `active_remote_frees` points to the live active chunk's `remote_frees` atomic.
        unsafe { rf.as_ref() }.load(Ordering::Acquire)
      }
      None => 0,
    };
    self.active_local_net_allocs.saturating_sub(remote)
  }

  /// Non-mutating exact live allocation count across `Active`, `Sealed`, and `Oversize` chunks.
  pub(crate) fn live_allocs_total(&self) -> usize {
    let mut live = self.active_live();
    let mut cur = self.sealed_head;
    while cur != DESC_NONE {
      // SAFETY: Every node on `sealed_head` is a Live chunk owned by this shard.
      let ptr = unsafe { self.chunk_ptr(cur) };
      // SAFETY: Raw field accesses on Live chunk under `shard.lock`.
      let local_net = unsafe { chunk_read_local_net(ptr) };
      // SAFETY: Disjoint atomic field projection.
      let remote = unsafe { chunk_remote_frees(ptr) }.load(Ordering::Acquire);
      live = live.saturating_add(local_net.saturating_sub(remote));
      // SAFETY: Owner-only list link field.
      cur = unsafe { chunk_read_prev_next(ptr) }.1;
    }
    let mut cur = self.oversize_head;
    while cur != DESC_NONE {
      // SAFETY: Every node on `oversize_head` is a Live chunk owned by this shard.
      let ptr = unsafe { self.chunk_ptr(cur) };
      // SAFETY: Disjoint atomic field projection.
      let remote = unsafe { chunk_remote_frees(ptr) }.load(Ordering::Acquire);
      live = live.saturating_add(1usize.saturating_sub(remote));
      // SAFETY: Owner-only list link field.
      cur = unsafe { chunk_read_prev_next(ptr) }.1;
    }
    live
  }

  /// Resets both counters to zero on a proven-quiescent (`live == 0` via `Acquire`) chunk.
  ///
  /// # Safety
  /// The caller must have observed `live == 0` via `remote_frees.load(Acquire)` on `ptr`.
  #[inline]
  unsafe fn zero_quiescent_counters(ptr: *mut SyncChunkMeta) {
    // SAFETY: Quiescence via `Acquire` guarantees zero remaining foreign references.
    unsafe {
      chunk_write_local_net(ptr, 0);
      chunk_remote_frees(ptr).store(0, Ordering::Relaxed);
    }
  }

  fn link_sealed(&mut self, id: u32) {
    let old = self.sealed_head;
    // SAFETY: `id` is a detached Live chunk owned by this shard.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only fields under `shard.lock`.
    unsafe {
      chunk_write_state(ptr, SyncChunkState::Sealed);
      chunk_write_prev(ptr, DESC_NONE);
      chunk_write_next(ptr, old);
    }
    if old != DESC_NONE {
      // SAFETY: `old` is a distinct Live chunk previously at `sealed_head`.
      unsafe { chunk_write_prev(self.chunk_ptr(old), id) };
    }
    self.sealed_head = id;
  }

  fn unlink_sealed(&mut self, id: u32) {
    // SAFETY: `id` is a Live chunk linked on `sealed_head`.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only list links under `shard.lock`.
    let (prev, next) = unsafe {
      let links = chunk_read_prev_next(ptr);
      chunk_write_prev(ptr, DESC_NONE);
      chunk_write_next(ptr, DESC_NONE);
      links
    };
    if self.sealed_cursor == id {
      self.sealed_cursor = next;
    }
    if prev != DESC_NONE {
      // SAFETY: `prev` is a distinct Live chunk on `sealed_head`.
      unsafe { chunk_write_next(self.chunk_ptr(prev), next) };
    } else {
      self.sealed_head = next;
    }
    if next != DESC_NONE {
      // SAFETY: `next` is a distinct Live chunk on `sealed_head`.
      unsafe { chunk_write_prev(self.chunk_ptr(next), prev) };
    }
  }

  fn link_oversize(&mut self, id: u32) {
    let old = self.oversize_head;
    // SAFETY: `id` is a detached Live oversize chunk owned by this shard.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only list links under `shard.lock`.
    unsafe {
      chunk_write_prev(ptr, DESC_NONE);
      chunk_write_next(ptr, old);
    }
    if old != DESC_NONE {
      // SAFETY: `old` is a distinct Live chunk previously at `oversize_head`.
      unsafe { chunk_write_prev(self.chunk_ptr(old), id) };
    }
    self.oversize_head = id;
  }

  fn unlink_oversize(&mut self, id: u32) {
    // SAFETY: `id` is a Live chunk linked on `oversize_head`.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only list links under `shard.lock`.
    let (prev, next) = unsafe {
      let links = chunk_read_prev_next(ptr);
      chunk_write_prev(ptr, DESC_NONE);
      chunk_write_next(ptr, DESC_NONE);
      links
    };
    if self.oversize_cursor == id {
      self.oversize_cursor = next;
    }
    if prev != DESC_NONE {
      // SAFETY: `prev` is a distinct Live chunk on `oversize_head`.
      unsafe { chunk_write_next(self.chunk_ptr(prev), next) };
    } else {
      self.oversize_head = next;
    }
    if next != DESC_NONE {
      // SAFETY: `next` is a distinct Live chunk on `oversize_head`.
      unsafe { chunk_write_prev(self.chunk_ptr(next), prev) };
    }
  }

  fn push_idle(&mut self, id: u32) {
    let old = self.idle_head;
    // SAFETY: `id` is a detached quiescent Live ordinary chunk.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only fields under `shard.lock`.
    unsafe {
      chunk_write_state(ptr, SyncChunkState::Idle);
      chunk_write_prev(ptr, DESC_NONE);
      chunk_write_next(ptr, old);
    }
    self.idle_head = id;
    self.idle_len += 1;
  }

  fn pop_idle(&mut self) -> Option<u32> {
    let id = self.idle_head;
    if id == DESC_NONE {
      return None;
    }
    // SAFETY: `id` is a Live chunk on `idle_head`.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only link fields under `shard.lock`.
    let next = unsafe {
      let (_, n) = chunk_read_prev_next(ptr);
      chunk_write_next(ptr, DESC_NONE);
      n
    };
    self.idle_head = next;
    self.idle_len -= 1;
    Some(id)
  }

  fn push_sealed_empty(&mut self, id: u32) {
    let old = self.sealed_empty_head;
    // SAFETY: `id` is a detached quiescent Live ordinary chunk.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only fields under `shard.lock`.
    unsafe {
      chunk_write_state(ptr, SyncChunkState::SealedEmpty);
      chunk_write_prev(ptr, DESC_NONE);
      chunk_write_next(ptr, old);
    }
    self.sealed_empty_head = id;
  }

  fn pop_sealed_empty(&mut self) -> Option<u32> {
    let id = self.sealed_empty_head;
    if id == DESC_NONE {
      return None;
    }
    // SAFETY: `id` is a Live chunk on `sealed_empty_head`.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only link fields under `shard.lock`.
    let next = unsafe {
      let (_, n) = chunk_read_prev_next(ptr);
      chunk_write_next(ptr, DESC_NONE);
      n
    };
    self.sealed_empty_head = next;
    Some(id)
  }

  fn retire_chunk(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>, id: u32) -> usize {
    // SAFETY: `id` is a detached quiescent Live chunk owned by this shard.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only and immutable fields under `shard.lock`.
    let (state, cap, (start, count)) = unsafe {
      let st = chunk_read_state(ptr);
      let cap = chunk_read_cap(ptr);
      let sc = chunk_read_start_count(ptr);
      chunk_write_state(ptr, SyncChunkState::Retired);
      (st, cap, sc)
    };
    if state == SyncChunkState::Oversize {
      self.owned_oversize_chunks -= 1;
    } else {
      self.owned_ordinary_chunks -= 1;
    }
    pool_lock.with(|pool| {
      let PoolState {
        granules,
        epoch_descs,
        total_epoch_chunks,
        ..
      } = pool;
      *total_epoch_chunks -= 1;
      granules.release_span(start, count);
      if let Some(descs) = epoch_descs.as_mut() {
        // SAFETY: `PageMap` and all shard lists are now free of `id`, and quiescence was proven.
        unsafe { descs.retire_id(id) };
      }
    });
    cap
  }

  fn idle_or_retire(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>, id: u32) -> usize {
    if self.release_excess_chunks && self.idle_len >= self.initial_chunks {
      self.retire_chunk(pool_lock, id)
    } else {
      self.push_idle(id);
      0
    }
  }

  fn emptied_sealed(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>, id: u32) -> usize {
    if AUTO_RESET {
      self.idle_or_retire(pool_lock, id)
    } else {
      self.push_sealed_empty(id);
      0
    }
  }

  fn activate(&mut self, next_gen: &AtomicU64, id: u32) {
    let generation = next_gen.fetch_add(1, Ordering::Relaxed);
    // SAFETY: `id` is a detached quiescent ordinary chunk.
    let ptr = unsafe { self.chunk_ptr(id) };
    debug_assert_eq!(unsafe { chunk_read_local_net(ptr) }, 0);
    debug_assert_eq!(
      unsafe { chunk_remote_frees(ptr) }.load(Ordering::Relaxed),
      0
    );
    // SAFETY: Owner-only and immutable fields under `shard.lock`.
    let (offset, cap, rf) = unsafe {
      chunk_write_state(ptr, SyncChunkState::Active);
      chunk_write_prev(ptr, DESC_NONE);
      chunk_write_next(ptr, DESC_NONE);
      chunk_write_generation(ptr, generation);
      let off = chunk_read_offset(ptr);
      let cap = chunk_read_cap(ptr);
      let rf = NonNull::new_unchecked(&raw mut (*ptr).remote_frees);
      (off, cap, rf)
    };
    // SAFETY: `offset` lies inside `self.root`'s live window.
    let base = unsafe { self.root.byte_add(offset) };
    self.active_ptr = base;
    self.active_base = base;
    self.active_end = base.addr().get() + cap;
    self.active_local_net_allocs = 0;
    self.active_remote_frees = Some(rf);
    self.active = Some(id);
  }

  /// Detaches the active chunk, writing `active_local_net_allocs` back to `SyncChunkMeta`.
  /// Returns `(id, live_count)` with `live_count` observed via `Acquire`.
  fn detach_active(&mut self) -> Option<(u32, usize)> {
    let id = self.active.take()?;
    let local_net = self.active_local_net_allocs;
    let live = self.active_live();
    // SAFETY: `id` was the active chunk owned by this shard.
    let ptr = unsafe { self.chunk_ptr(id) };
    if live == 0 {
      // SAFETY: Quiescence proven by `active_live()`'s `Acquire` load.
      unsafe { Self::zero_quiescent_counters(ptr) };
    } else {
      // SAFETY: Owner-only field write under `shard.lock`.
      unsafe { chunk_write_local_net(ptr, local_net) };
    }
    let sentinel = Self::empty_ptr();
    self.active_ptr = sentinel;
    self.active_base = sentinel;
    self.active_end = sentinel.addr().get();
    self.active_local_net_allocs = 0;
    self.active_remote_frees = None;
    Some((id, live))
  }

  /// Sweeps up to `budget` nodes (`usize::MAX` for full sweep) across `oversize_head` and
  /// `sealed_head`, returning retired data bytes.
  pub(crate) fn sweep_lists(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    budget: usize,
    force_retire_empty_sealed: bool,
  ) -> usize {
    let mut retired_bytes = 0usize;
    let mut visited = 0usize;

    // Sweep Oversize chunks first (always unconditionally retired once remote_frees == 1).
    let mut cur = if budget == usize::MAX || self.oversize_cursor == DESC_NONE {
      self.oversize_head
    } else {
      self.oversize_cursor
    };
    while cur != DESC_NONE && visited < budget {
      visited += 1;
      // SAFETY: `cur` is a Live chunk on `oversize_head`.
      let ptr = unsafe { self.chunk_ptr(cur) };
      // SAFETY: Owner-only next link and disjoint atomic `remote_frees`.
      let next = unsafe { chunk_read_prev_next(ptr) }.1;
      // SAFETY: Disjoint atomic field projection.
      let remote = unsafe { chunk_remote_frees(ptr) }.load(Ordering::Acquire);
      if remote >= 1 {
        self.unlink_oversize(cur);
        // SAFETY: Quiescence proven via `Acquire`.
        unsafe { Self::zero_quiescent_counters(ptr) };
        retired_bytes = retired_bytes.saturating_add(self.retire_chunk(pool_lock, cur));
      }
      cur = next;
    }
    self.oversize_cursor = cur;

    // Sweep Sealed chunks.
    let mut cur = if budget == usize::MAX || self.sealed_cursor == DESC_NONE {
      self.sealed_head
    } else {
      self.sealed_cursor
    };
    while cur != DESC_NONE && visited < budget {
      visited += 1;
      // SAFETY: `cur` is a Live chunk on `sealed_head`.
      let ptr = unsafe { self.chunk_ptr(cur) };
      // SAFETY: Owner-only fields and disjoint atomic `remote_frees`.
      let next = unsafe { chunk_read_prev_next(ptr) }.1;
      // SAFETY: Owner-only field read.
      let local_net = unsafe { chunk_read_local_net(ptr) };
      // SAFETY: Disjoint atomic field projection.
      let remote = unsafe { chunk_remote_frees(ptr) }.load(Ordering::Acquire);
      if remote >= local_net {
        self.unlink_sealed(cur);
        // SAFETY: Quiescence proven via `Acquire`.
        unsafe { Self::zero_quiescent_counters(ptr) };
        let bytes = if force_retire_empty_sealed {
          self.retire_chunk(pool_lock, cur)
        } else {
          self.emptied_sealed(pool_lock, cur)
        };
        retired_bytes = retired_bytes.saturating_add(bytes);
      }
      cur = next;
    }
    self.sealed_cursor = cur;

    retired_bytes
  }

  #[inline]
  fn commit_bump(&mut self, place: Placement, size: usize) -> NonNull<[u8]> {
    // SAFETY: Validated placement lies inside the active chunk.
    self.active_ptr = unsafe { self.active_base.byte_add(place.end) };
    self.active_local_net_allocs += 1;
    // SAFETY: Validated placement lies inside the active chunk.
    NonNull::slice_from_raw_parts(unsafe { self.active_base.byte_add(place.start) }, size)
  }

  #[cold]
  #[inline(never)]
  fn acquire_ordinary(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    pagemap_gen: u32,
    shard_idx: u16,
    first: Layout,
  ) -> Result<(u32, Placement), ShardAllocErr> {
    let root_addr = self.root.addr().get();
    let chunk_granules = self.chunk_granules;
    let max_chunks = self.max_chunks.unwrap_or(usize::MAX);
    let (id, place) = pool_lock.with(|pool| {
      if pool.total_epoch_chunks >= max_chunks {
        return Err(ShardAllocErr::PoolExhausted);
      }
      let mut fit_failed = false;
      let PoolState {
        granules,
        epoch_descs,
        total_epoch_chunks,
        ..
      } = pool;
      let descs = epoch_descs.as_mut().ok_or(ShardAllocErr::NotEligible)?;
      let acquired = descs.acquire(
        granules,
        chunk_granules,
        granule_size(PAGE_SHIFT),
        |id| SyncTagMode::BumpEpoch {
          pagemap_gen,
          owner_shard: shard_idx,
          desc_id: id,
        },
        |span| match placement(root_addr + span.offset, 0, span.bytes, first) {
          Some(place) => Ok(place),
          None => {
            fit_failed = true;
            Err(AllocError)
          }
        },
        |span, _| SyncChunkMeta::new(span, SyncChunkState::Idle, 0),
      );
      match acquired {
        Ok((id, _, place)) => {
          *total_epoch_chunks += 1;
          Ok((id, place))
        }
        Err(_) if fit_failed => Err(ShardAllocErr::NotEligible),
        Err(_) => Err(ShardAllocErr::PoolExhausted),
      }
    })?;
    self.owned_ordinary_chunks += 1;
    Ok((id, place))
  }

  #[cold]
  #[inline(never)]
  fn allocate_oversize(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let count =
      bytes_to_granules_ceil(layout.size(), PAGE_SHIFT).ok_or(ShardAllocErr::NotEligible)?;
    let max_chunks = self.max_chunks.unwrap_or(usize::MAX);
    let generation = next_gen.fetch_add(1, Ordering::Relaxed);
    let (id, offset) = pool_lock.with(|pool| {
      if pool.total_epoch_chunks >= max_chunks {
        return Err(ShardAllocErr::PoolExhausted);
      }
      let PoolState {
        granules,
        epoch_descs,
        total_epoch_chunks,
        ..
      } = pool;
      let descs = epoch_descs.as_mut().ok_or(ShardAllocErr::NotEligible)?;
      let (id, span, ()) = descs
        .acquire(
          granules,
          count,
          layout.align(),
          |id| SyncTagMode::BumpEpoch {
            pagemap_gen,
            owner_shard: shard_idx,
            desc_id: id,
          },
          |_| Ok(()),
          |span, _| SyncChunkMeta::new(span, SyncChunkState::Oversize, generation),
        )
        .map_err(|_| ShardAllocErr::PoolExhausted)?;
      *total_epoch_chunks += 1;
      Ok((id, span.offset))
    })?;
    self.owned_oversize_chunks += 1;
    self.link_oversize(id);
    // SAFETY: Committed oversize span covers `layout.size()` bytes at `offset`.
    let ptr = unsafe { self.root.byte_add(offset) };
    Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
  }

  /// Fast-path bump allocation from the active chunk, falling back to `allocate_slow`.
  #[inline]
  pub(crate) fn allocate(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let block = if layout.align() <= granule_size(PAGE_SHIFT) {
      let p = self.active_ptr.addr().get();
      let mask = layout.align() - 1;
      let aligned = p.wrapping_add(mask) & !mask;
      let size = layout.size();
      if aligned >= p && aligned <= self.active_end && size <= self.active_end - aligned {
        // SAFETY: Padding and payload fit within the unused active chunk suffix.
        let start = unsafe { self.active_ptr.byte_add(aligned - p) };
        // SAFETY: New cursor is at most one byte past the active chunk end.
        self.active_ptr = unsafe { start.byte_add(size) };
        self.active_local_net_allocs += 1;
        NonNull::slice_from_raw_parts(start, size)
      } else {
        self.allocate_slow(pool_lock, next_gen, pagemap_gen, shard_idx, layout)?
      }
    } else {
      self.allocate_slow(pool_lock, next_gen, pagemap_gen, shard_idx, layout)?
    };
    if zeroed {
      // SAFETY: Exclusive ownership of all returned bytes belongs to the caller.
      unsafe { block.cast::<u8>().as_ptr().write_bytes(0, block.len()) };
    }
    Ok(block)
  }

  #[cold]
  #[inline(never)]
  fn allocate_slow(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let slack = layout.align().saturating_sub(granule_size(PAGE_SHIFT));
    if layout
      .size()
      .checked_add(slack)
      .is_none_or(|bytes| bytes > self.chunk_cap)
    {
      let _ = self.sweep_lists(pool_lock, EPOCH_SWEEP_BUDGET, false);
      return self.allocate_oversize(pool_lock, next_gen, pagemap_gen, shard_idx, layout);
    }

    if slack != 0
      && let Some(place) = placement(
        self.active_base.addr().get(),
        self.active_cursor(),
        self.active_cap(),
        layout,
      )
    {
      return Ok(self.commit_bump(place, layout.size()));
    }

    // If `AUTO_RESET` is enabled and all allocations in `active` were freed remotely, reset
    // `active` in place without sealing or touching `pool.lock`.
    if AUTO_RESET && self.active.is_some() && self.active_live() == 0 {
      self.active_local_net_allocs = 0;
      if let Some(rf) = self.active_remote_frees {
        // SAFETY: Quiescence was just proven by `active_live() == 0` via `Acquire`.
        unsafe { rf.as_ref() }.store(0, Ordering::Relaxed);
      }
      self.active_ptr = self.active_base;
      if let Some(place) = placement(self.active_base.addr().get(), 0, self.active_cap(), layout) {
        return Ok(self.commit_bump(place, layout.size()));
      }
    }

    // Reclaim quiescent sealed/oversize chunks before consulting `pool.lock`.
    let _ = self.sweep_lists(pool_lock, EPOCH_SWEEP_BUDGET, false);

    let (id, place) = if let Some(idle_id) = self.pop_idle() {
      // SAFETY: `idle_id` is a detached quiescent ordinary chunk owned by this shard.
      let ptr = unsafe { self.chunk_ptr(idle_id) };
      // SAFETY: Immutable fields after commit.
      let (off, cap) = unsafe { (chunk_read_offset(ptr), chunk_read_cap(ptr)) };
      match placement(self.root.addr().get() + off, 0, cap, layout) {
        Some(place) => (idle_id, place),
        None => {
          self.push_idle(idle_id);
          return Err(ShardAllocErr::NotEligible);
        }
      }
    } else {
      self.acquire_ordinary(pool_lock, pagemap_gen, shard_idx, layout)?
    };

    self.seal_or_release_active(pool_lock);
    self.activate(next_gen, id);
    Ok(self.commit_bump(place, layout.size()))
  }

  fn seal_or_release_active(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>) {
    if let Some((old_id, live)) = self.detach_active() {
      if live > 0 {
        self.link_sealed(old_id);
      } else {
        let _ = self.emptied_sealed(pool_lock, old_id);
      }
    }
  }

  #[inline]
  fn is_active_tail(&self, addr: usize, old: Layout) -> bool {
    TAIL_LIFO
      && self.active_ptr.addr().get() > self.active_base.addr().get()
      && addr >= self.active_base.addr().get()
      && addr.wrapping_add(old.size()) == self.active_ptr.addr().get()
  }

  /// Attempts to deallocate `addr` directly from the disjoint active chunk.
  ///
  /// Returns `Some(tail_lifo_rewound)` if `addr` belonged to the active chunk, or `None` if it
  /// belongs to an inactive epoch chunk or another engine.
  ///
  /// # Safety
  /// If `addr` lies in `[active_base, active_end)`, it identifies a live epoch allocation fitting
  /// `old` owned by this shard.
  #[inline(always)]
  pub(crate) unsafe fn try_deallocate_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    if self.is_active_tail(addr, old) {
      // SAFETY: Live block ends at the root-derived active cursor.
      let block = unsafe { self.active_ptr.byte_sub(old.size()) };
      if self.zero_on_free {
        // SAFETY: Caller relinquished `0..old.size()`.
        unsafe { epoch_scrub(block, old.size()) };
      }
      self.active_local_net_allocs -= 1;
      if AUTO_RESET && self.active_live() == 0 {
        self.active_local_net_allocs = 0;
        if let Some(rf) = self.active_remote_frees {
          // SAFETY: Quiescence proven via `active_live()`'s `Acquire` load.
          unsafe { rf.as_ref() }.store(0, Ordering::Relaxed);
        }
        self.active_ptr = self.active_base;
        return Some(false);
      }
      self.active_ptr = block;
      return Some(true);
    }
    let rel = addr.wrapping_sub(self.active_base.addr().get());
    if rel >= self.active_cap() {
      return None;
    }
    if self.zero_on_free {
      // SAFETY: `rel..rel+old.size()` lies inside this active chunk's payload.
      unsafe { epoch_scrub(self.active_base.byte_add(rel), old.size()) };
    }
    self.active_local_net_allocs -= 1;
    if AUTO_RESET && self.active_live() == 0 {
      self.active_local_net_allocs = 0;
      if let Some(rf) = self.active_remote_frees {
        // SAFETY: Quiescence proven via `active_live()`'s `Acquire` load.
        unsafe { rf.as_ref() }.store(0, Ordering::Relaxed);
      }
      self.active_ptr = self.active_base;
    }
    Some(false)
  }

  /// Deallocates a live allocation belonging to an inactive (`Sealed` or `Oversize`) chunk owned
  /// by this shard.
  ///
  /// # Safety
  /// `id` names a live `BumpEpoch` chunk owned by this shard containing `addr` fitting `old`.
  #[cold]
  #[inline(never)]
  pub(crate) unsafe fn deallocate_inactive_by_id(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    if self.zero_on_free {
      let off = addr - self.root.addr().get();
      // SAFETY: Caller relinquished `0..old.size()` at `off`.
      unsafe { epoch_scrub(self.root.byte_add(off), old.size()) };
    }
    // SAFETY: `id` is a Live chunk owned by this shard.
    let ptr = unsafe { self.chunk_ptr(id) };
    // SAFETY: Owner-only fields under `shard.lock`.
    let state = unsafe { chunk_read_state(ptr) };
    match state {
      SyncChunkState::Sealed => {
        // SAFETY: Owner-only field update and disjoint atomic `remote_frees` read.
        let local_net = unsafe { chunk_read_local_net(ptr) }.saturating_sub(1);
        // SAFETY: Owner-only field write.
        unsafe { chunk_write_local_net(ptr, local_net) };
        // SAFETY: Disjoint atomic field projection.
        let remote = unsafe { chunk_remote_frees(ptr) }.load(Ordering::Acquire);
        if local_net <= remote {
          self.unlink_sealed(id);
          // SAFETY: Quiescence proven via `Acquire`.
          unsafe { Self::zero_quiescent_counters(ptr) };
          let _ = self.emptied_sealed(pool_lock, id);
        }
      }
      SyncChunkState::Oversize => {
        self.unlink_oversize(id);
        // SAFETY: Single oversize allocation is now relinquished locally.
        unsafe { Self::zero_quiescent_counters(ptr) };
        let _ = self.retire_chunk(pool_lock, id);
      }
      _ => {}
    }
  }

  /// Attempts in-place tail resize in the active chunk (`TAIL_LIFO == true`).
  ///
  /// # Safety
  /// `addr` and `old` identify an exclusively owned live epoch allocation owned by this shard.
  #[inline]
  pub(crate) unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    if !self.is_active_tail(addr, old) {
      return None;
    }
    if new.size() > self.active_end - addr || (addr & (new.align() - 1)) != 0 {
      return None;
    }
    let old_end = self.active_ptr;
    // SAFETY: Live block ends at the root-derived active cursor.
    let block = unsafe { old_end.byte_sub(old.size()) };
    // SAFETY: New payload fits through `active_end`.
    let new_end = unsafe { block.byte_add(new.size()) };
    if self.zero_on_free && new.size() < old.size() {
      // SAFETY: Discarded tail belongs exclusively to the caller until cursor rewind.
      unsafe { epoch_scrub(new_end, old.size() - new.size()) };
    }
    self.active_ptr = new_end;
    if grow_zeroed && old.size() < new.size() {
      // SAFETY: Newly claimed tail lies strictly below `active_ptr`.
      unsafe { old_end.as_ptr().write_bytes(0, new.size() - old.size()) };
    }
    Some(NonNull::slice_from_raw_parts(block, new.size()))
  }

  /// Seals the active chunk (if any) and sweeps quiescent lists.
  pub(crate) fn advance_epoch(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>) {
    let _ = self.sweep_lists(pool_lock, usize::MAX, false);
    self.seal_or_release_active(pool_lock);
  }

  /// Recycles empty active/sealed chunks while leaving live chunks untouched.
  pub(crate) fn reset_idle(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>) {
    let _ = self.sweep_lists(pool_lock, usize::MAX, false);
    if self.active.is_some()
      && self.active_live() == 0
      && let Some((id, _)) = self.detach_active()
    {
      let _ = self.idle_or_retire(pool_lock, id);
    }
    while let Some(id) = self.pop_sealed_empty() {
      let _ = self.idle_or_retire(pool_lock, id);
    }
  }

  /// Resets all chunks after `try_reset_all` has verified zero live epoch allocations globally.
  pub(crate) fn commit_reset_all(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
    abandoned: bool,
  ) {
    if abandoned {
      let _ = self.scavenge_all(pool_lock);
    } else {
      self.reset_idle(pool_lock);
    }
  }

  /// Flushes `SealedEmpty` and excess `Idle` chunks on an `Active`/`Overflow` shard for
  /// `purge(PurgeMode::ToPool)` while preserving the `Active` chunk.
  pub(crate) fn purge_active_shard(
    &mut self,
    pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>,
  ) -> usize {
    let mut bytes = self.sweep_lists(pool_lock, usize::MAX, false);
    while let Some(id) = self.pop_sealed_empty() {
      bytes = bytes.saturating_add(self.retire_chunk(pool_lock, id));
    }
    let keep = if self.release_excess_chunks {
      self.initial_chunks
    } else {
      0
    };
    while self.idle_len > keep {
      let Some(id) = self.pop_idle() else {
        break;
      };
      bytes = bytes.saturating_add(self.retire_chunk(pool_lock, id));
    }
    bytes
  }

  /// Aggressively flushes every quiescent chunk (including an empty `Active` chunk and all `Idle`
  /// chunks down to `0`) for `scavenge_all_shards()` and `Abandoned` shard reaping.
  pub(crate) fn scavenge_all(&mut self, pool_lock: &SyncLock<PoolState<PAGE_SHIFT>>) -> usize {
    let mut bytes = self.sweep_lists(pool_lock, usize::MAX, true);
    if self.active.is_some()
      && self.active_live() == 0
      && let Some((id, _)) = self.detach_active()
    {
      bytes = bytes.saturating_add(self.retire_chunk(pool_lock, id));
    }
    while let Some(id) = self.pop_sealed_empty() {
      bytes = bytes.saturating_add(self.retire_chunk(pool_lock, id));
    }
    while let Some(id) = self.pop_idle() {
      bytes = bytes.saturating_add(self.retire_chunk(pool_lock, id));
    }
    bytes
  }

  /// Accumulates this shard's epoch metrics into an aggregated `EpochStats`.
  pub(crate) fn accumulate_stats(&self, out: &mut EpochStats) -> usize {
    let live = self.live_allocs_total();
    if let Some(id) = self.active {
      out.active_chunk = true;
      out.active_cursor_bytes = out.active_cursor_bytes.saturating_add(self.active_cursor());
      out.active_capacity_bytes = out.active_capacity_bytes.saturating_add(self.active_cap());
      // SAFETY: `id` is the active Live chunk owned by this shard.
      let generation = unsafe { chunk_read_generation(self.chunk_ptr(id)) };
      out.active_generation = out.active_generation.max(generation);
    }
    out.owned_ordinary_chunks = out
      .owned_ordinary_chunks
      .saturating_add(self.owned_ordinary_chunks);
    out.owned_oversize_chunks = out
      .owned_oversize_chunks
      .saturating_add(self.owned_oversize_chunks);
    out.idle_chunks = out.idle_chunks.saturating_add(self.idle_len);
    out.epoch_region_live_allocs = out.epoch_region_live_allocs.saturating_add(live);
    live
  }
}
