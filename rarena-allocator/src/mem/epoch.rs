//! Single-threaded bump chunks backed by the shared granule pool.
//!
//! Only Active, Idle and SealedEmpty chunks need an index. A live Sealed or
//! Oversize chunk remains reachable through every granule of its page-map span.
//! EpochCore holds the authoritative cursor and live count of the Active chunk.
//! Detaching it writes both back before any other state can use its descriptor.

use core::{
  alloc::{AllocError, Layout},
  ptr::NonNull,
};

use super::{
  error::{InitError, ResetError},
  granule::{DESC_NONE, DescriptorPool, GranuleSpanPool, MetadataLayout, Span, TagMode},
  math::{
    abs_align_pad, bytes_to_granules_ceil, checked_align_up, granule_size, granules_to_bytes,
    meta_granules_for_descriptors,
  },
  options::EpochOptions,
  stats::EpochStats,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum ChunkState {
  Active,
  Sealed,
  SealedEmpty,
  Idle,
  Oversize,
  Retired,
}

/// Offsets are region-relative except cursor, which is relative to offset.
/// A descriptor is exclusively in one state, so the two lists share one link.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub(crate) struct ChunkMeta {
  generation: u64,
  offset: usize,
  cap: usize,
  cursor: usize,
  live_allocs: usize,
  start: u32,
  count: u32,
  next: u32,
  state: ChunkState,
}

const _: () = assert!(core::mem::size_of::<ChunkMeta>() == 64);

impl ChunkMeta {
  fn new(span: Span, state: ChunkState, generation: u64, cursor: usize) -> Self {
    Self {
      generation,
      offset: span.offset,
      cap: span.bytes,
      cursor,
      live_allocs: usize::from(state == ChunkState::Oversize),
      start: span.start,
      count: span.count,
      next: DESC_NONE,
      state,
    }
  }
}

#[derive(Clone, Copy)]
struct Placement {
  offset: usize,
  end: usize,
}

#[inline]
fn placement(
  root: usize,
  offset: usize,
  cursor: usize,
  cap: usize,
  layout: Layout,
) -> Option<Placement> {
  let candidate = offset.checked_add(cursor)?;
  let pad = abs_align_pad(root, candidate, layout.align())?;
  let end = cursor.checked_add(pad)?.checked_add(layout.size())?;
  if end > cap {
    return None;
  }
  Some(Placement {
    offset: candidate.checked_add(pad)?,
    end,
  })
}

pub(crate) struct EpochCore<const PAGE_SHIFT: u32, const TAIL_LIFO: bool, const AUTO_RESET: bool> {
  // The active range is disjoint from all other spans. A zero capacity means
  // no active chunk, so a nonzero bump or a range test always misses in that case.
  active: Option<u32>,
  active_offset: usize,
  active_cap: usize,
  active_cursor: usize,
  active_live_allocs: usize,
  pub(crate) epoch_region_live_allocs: usize,
  chunk_cap: usize,
  zero_on_free: bool,
  idle_head: u32,
  idle_len: usize,
  sealed_empty_head: u32,
  owned_ordinary_chunks: usize,
  owned_oversize_chunks: usize,
  next_generation: u64,
  chunk_granules: u32,
  initial_chunks: usize,
  max_chunks: Option<usize>,
  release_excess_chunks: bool,
  descriptors: DescriptorPool<ChunkMeta>,
}

impl<const PAGE_SHIFT: u32, const TAIL_LIFO: bool, const AUTO_RESET: bool>
  EpochCore<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>
{
  /// Validate the full bootstrap, including every descriptor page required by
  /// eager initialization. A lazy arena must still be able to create one chunk.
  pub(crate) fn layout(usable_len: usize, opts: EpochOptions) -> Result<MetadataLayout, InitError> {
    let layout = MetadataLayout::new::<PAGE_SHIFT>(usable_len, 1)?;
    let chunks = opts.initial_chunks.max(1);
    if opts.max_chunks.is_some_and(|max| max < chunks) {
      return Err(InitError::InvalidOptions);
    }
    let pages =
      bytes_to_granules_ceil(opts.chunk_size, PAGE_SHIFT).ok_or(InitError::InvalidOptions)?;
    let descriptors =
      meta_granules_for_descriptors(chunks, PAGE_SHIFT).ok_or(InitError::CapacityTooSmall)?;
    let minimum = chunks
      .checked_mul(pages as usize)
      .and_then(|data| data.checked_add(descriptors))
      .ok_or(InitError::CapacityTooSmall)?;
    if minimum > layout.num_data_granules() as usize {
      return Err(InitError::CapacityTooSmall);
    }
    Ok(layout)
  }

  /// # Safety
  /// pool is fresh, its first descriptor directory belongs exclusively to this
  /// engine, and its backing remains live while the engine exists. All subsequent
  /// operations must pair this engine with this same pool.
  pub(crate) unsafe fn new(
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    opts: EpochOptions,
    zero_on_free: bool,
  ) -> Result<Self, InitError> {
    // SAFETY: The caller reserves this pool's first directory for the engine.
    let engine = unsafe { Self::empty(pool, opts, zero_on_free)? };
    engine.initialize(pool)
  }

  /// # Safety
  /// The directory and backing requirements of new apply here as well.
  unsafe fn empty(
    pool: &GranuleSpanPool<PAGE_SHIFT>,
    opts: EpochOptions,
    zero_on_free: bool,
  ) -> Result<Self, InitError> {
    let chunk_granules =
      bytes_to_granules_ceil(opts.chunk_size, PAGE_SHIFT).ok_or(InitError::InvalidOptions)?;
    let chunk_cap =
      granules_to_bytes(chunk_granules, PAGE_SHIFT).ok_or(InitError::CapacityTooSmall)?;
    Ok(Self {
      active: None,
      active_offset: 0,
      active_cap: 0,
      active_cursor: 0,
      active_live_allocs: 0,
      epoch_region_live_allocs: 0,
      chunk_cap,
      zero_on_free,
      idle_head: DESC_NONE,
      idle_len: 0,
      sealed_empty_head: DESC_NONE,
      owned_ordinary_chunks: 0,
      owned_oversize_chunks: 0,
      next_generation: 1,
      chunk_granules,
      initial_chunks: opts.initial_chunks,
      max_chunks: opts.max_chunks,
      release_excess_chunks: opts.release_excess_chunks,
      // SAFETY: The constructor owns the fresh first directory exclusively.
      descriptors: unsafe { DescriptorPool::new(pool, 0, 1 << 30)? },
    })
  }

  fn initialize(mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>) -> Result<Self, InitError> {
    for i in 0..self.initial_chunks {
      let (id, _) = self
        .acquire_ordinary(pool, None)
        .map_err(|_| InitError::AllocationFailed)?;
      if i == 0 {
        self.activate(id);
      } else {
        self.push_idle(id);
      }
    }
    Ok(self)
  }

  #[inline]
  pub(crate) fn internal_meta_active_bytes(&self) -> usize {
    // These granules form a subset of the checked, live data window.
    granules_to_bytes(self.descriptors.active_meta_granules(), PAGE_SHIFT).unwrap_or(0)
  }

  #[inline]
  fn check_chunk_limit(&self) -> Result<(), AllocError> {
    let count = self
      .owned_ordinary_chunks
      .checked_add(self.owned_oversize_chunks)
      .ok_or(AllocError)?;
    if count >= self.max_chunks.unwrap_or(usize::MAX) {
      return Err(AllocError);
    }
    Ok(())
  }

  /// Fresh slots start detached. Validate the first allocation, if present,
  /// before the single descriptor construction and before sealing the old chunk.
  #[cold]
  #[inline(never)]
  fn acquire_ordinary(
    &mut self,
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    first: Option<Layout>,
  ) -> Result<(u32, Placement), AllocError> {
    self.check_chunk_limit()?;
    let root = pool.root_addr();
    let acquired = self.descriptors.acquire(
      pool,
      self.chunk_granules,
      granule_size(PAGE_SHIFT),
      TagMode::BumpEpoch,
      |span| match first {
        Some(layout) => placement(root, span.offset, 0, span.bytes, layout).ok_or(AllocError),
        None => Ok(Placement {
          offset: span.offset,
          end: 0,
        }),
      },
      |span, _| ChunkMeta::new(span, ChunkState::Idle, 0, 0),
    )?;
    self.owned_ordinary_chunks += 1;
    Ok(acquired)
  }

  #[cold]
  #[inline(never)]
  fn allocate_oversize(
    &mut self,
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self.check_chunk_limit()?;
    let count = bytes_to_granules_ceil(layout.size(), PAGE_SHIFT).ok_or(AllocError)?;
    let generation = self.next_generation;
    let (_, offset) = self.descriptors.acquire(
      pool,
      count,
      layout.align(),
      TagMode::BumpEpoch,
      |span| Ok(span.offset),
      |span, _| ChunkMeta::new(span, ChunkState::Oversize, generation, layout.size()),
    )?;
    self.next_generation = generation.wrapping_add(1);
    self.owned_oversize_chunks += 1;
    self.epoch_region_live_allocs += 1;
    // SAFETY: The aligned span just committed contains the entire request.
    let ptr = unsafe { pool.ptr_at(offset) };
    Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
  }

  fn activate(&mut self, id: u32) {
    let generation = self.next_generation;
    self.next_generation = generation.wrapping_add(1);
    // SAFETY: Only a detached Live ordinary chunk is passed to activate.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    chunk.state = ChunkState::Active;
    chunk.next = DESC_NONE;
    chunk.cursor = 0;
    chunk.live_allocs = 0;
    chunk.generation = generation;
    self.active_offset = chunk.offset;
    self.active_cap = chunk.cap;
    self.active_cursor = 0;
    self.active_live_allocs = 0;
    self.active = Some(id);
  }

  fn sync_active(&mut self) -> Option<u32> {
    let id = self.active?;
    // SAFETY: Only activate installs an ID, after the descriptor is Live.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    chunk.cursor = self.active_cursor;
    chunk.live_allocs = self.active_live_allocs;
    Some(id)
  }

  fn detach_active(&mut self) -> Option<u32> {
    let id = self.sync_active()?;
    self.active = None;
    self.active_offset = 0;
    self.active_cap = 0;
    self.active_cursor = 0;
    self.active_live_allocs = 0;
    Some(id)
  }

  fn push_idle(&mut self, id: u32) {
    // SAFETY: This is a Live, now-empty ordinary chunk detached from its list.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    chunk.state = ChunkState::Idle;
    chunk.cursor = 0;
    chunk.next = self.idle_head;
    self.idle_head = id;
    self.idle_len += 1;
  }

  #[cold]
  #[inline(never)]
  fn pop_idle(&mut self) -> u32 {
    let id = self.idle_head;
    // SAFETY: Called only for a nonempty idle list. Each member stays Live.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    self.idle_head = chunk.next;
    self.idle_len -= 1;
    chunk.next = DESC_NONE;
    id
  }

  fn retire(&mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>, id: u32) -> usize {
    // SAFETY: Retire only detached, Live chunks after their last allocation.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    if chunk.state == ChunkState::Oversize {
      self.owned_oversize_chunks -= 1;
    } else {
      self.owned_ordinary_chunks -= 1;
    }
    let bytes = chunk.cap;
    chunk.state = ChunkState::Retired;
    pool.release_span(chunk.start, chunk.count);
    // SAFETY: The map and every engine list are now free of this ID.
    unsafe { self.descriptors.retire_id(id) };
    bytes
  }

  fn idle_or_retire(&mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>, id: u32) {
    if self.release_excess_chunks && self.idle_len >= self.initial_chunks {
      self.retire(pool, id);
    } else {
      self.push_idle(id);
    }
  }

  fn emptied_sealed(&mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>, id: u32) {
    if AUTO_RESET {
      self.idle_or_retire(pool, id);
    } else {
      // SAFETY: The formerly active or sealed chunk remains Live until reset or purge.
      let chunk = unsafe { self.descriptors.get_mut(id) };
      chunk.state = ChunkState::SealedEmpty;
      chunk.next = self.sealed_empty_head;
      self.sealed_empty_head = id;
    }
  }

  #[inline]
  fn commit_bump(
    &mut self,
    pool: &GranuleSpanPool<PAGE_SHIFT>,
    place: Placement,
    size: usize,
  ) -> NonNull<[u8]> {
    // Every live allocation occupies at least one disjoint byte of the window.
    self.active_cursor = place.end;
    self.active_live_allocs += 1;
    self.epoch_region_live_allocs += 1;
    // SAFETY: The checked placement is inside the root's committed window.
    NonNull::slice_from_raw_parts(unsafe { pool.ptr_at(place.offset) }, size)
  }

  /// The public surface has already handled zero-size operations and admission.
  #[inline]
  pub(crate) fn allocate(
    &mut self,
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // Both the usable root and every span offset are granule aligned, so any
    // smaller layout alignment can be satisfied using the relative cursor alone.
    let size = layout.size();
    if layout.align() <= granule_size(PAGE_SHIFT)
      && size <= self.chunk_cap
      && let Some(start) = checked_align_up(self.active_cursor, layout.align())
      && let Some(end) = start.checked_add(size)
      && end <= self.active_cap
    {
      // offset + cap is bounded by the checked usable length of the pool.
      let place = Placement {
        offset: self.active_offset + start,
        end,
      };
      return Ok(self.commit_bump(pool, place, size));
    }
    self.allocate_slow(pool, layout)
  }

  #[cold]
  #[inline(never)]
  fn allocate_slow(
    &mut self,
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let slack = layout.align().saturating_sub(granule_size(PAGE_SHIFT));
    if layout
      .size()
      .checked_add(slack)
      .is_none_or(|bytes| bytes > self.chunk_cap)
    {
      return self.allocate_oversize(pool, layout);
    }
    // Only over-aligned requests have yet to try the active chunk.
    if slack != 0
      && let Some(place) = placement(
        pool.root_addr(),
        self.active_offset,
        self.active_cursor,
        self.active_cap,
        layout,
      )
    {
      return Ok(self.commit_bump(pool, place, layout.size()));
    }

    let (id, place) = if self.idle_head != DESC_NONE {
      // SAFETY: A nonempty idle list points only to Live, empty ordinary chunks.
      let chunk = unsafe { self.descriptors.get(self.idle_head) };
      let place =
        placement(pool.root_addr(), chunk.offset, 0, chunk.cap, layout).ok_or(AllocError)?;
      (self.pop_idle(), place)
    } else {
      self.acquire_ordinary(pool, Some(layout))?
    };
    self.advance_epoch(pool);
    self.activate(id);
    Ok(self.commit_bump(pool, place, layout.size()))
  }

  #[inline]
  pub(crate) fn allocate_zeroed(
    &mut self,
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let block = self.allocate(pool, layout)?;
    // SAFETY: allocate just granted exclusive access to every returned byte.
    unsafe { block.cast::<u8>().as_ptr().write_bytes(0, block.len()) };
    Ok(block)
  }

  /// Return whether a tail rewind occurred. A last-free automatic reset is
  /// independent of TAIL_LIFO and does not count as a rewind.
  ///
  /// # Safety
  /// off and old identify a nonzero, live allocation owned by this epoch.
  /// The caller relinquishes all access to it.
  #[inline]
  pub(crate) unsafe fn deallocate(
    &mut self,
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    off: usize,
    old: Layout,
  ) -> bool {
    let rel = off.wrapping_sub(self.active_offset);
    if self.zero_on_free {
      // SAFETY: Epoch returns exactly the requested size, so old covers all
      // relinquished bytes without entering any neighboring live allocation.
      unsafe { pool.ptr_at(off).as_ptr().write_bytes(0, old.size()) };
    }
    if rel < self.active_cap {
      self.active_live_allocs -= 1;
      self.epoch_region_live_allocs -= 1;
      if AUTO_RESET && self.active_live_allocs == 0 {
        self.active_cursor = 0;
      } else if TAIL_LIFO && rel.checked_add(old.size()) == Some(self.active_cursor) {
        self.active_cursor = rel;
        return true;
      }
    } else {
      // SAFETY: This live block is outside the disjoint active range.
      unsafe { self.deallocate_inactive(pool, off) };
    }
    false
  }

  /// # Safety
  /// The caller relinquished a live Sealed or Oversize allocation at off.
  #[cold]
  #[inline(never)]
  unsafe fn deallocate_inactive(&mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>, off: usize) {
    let Some(id) = pool.epoch_id(off) else {
      return;
    };
    // SAFETY: Every page of this live allocation names its Live descriptor.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    chunk.live_allocs -= 1;
    self.epoch_region_live_allocs -= 1;
    match chunk.state {
      ChunkState::Sealed if chunk.live_allocs == 0 => self.emptied_sealed(pool, id),
      ChunkState::Oversize => {
        self.retire(pool, id);
      }
      _ => {}
    }
  }

  /// # Safety
  /// off and old identify an exclusively owned, live allocation. Both layouts
  /// are nonzero. None leaves the whole old allocation unchanged for relocation.
  #[inline]
  unsafe fn resize_in_place(
    &mut self,
    pool: &GranuleSpanPool<PAGE_SHIFT>,
    off: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    let rel = off.wrapping_sub(self.active_offset);
    if !TAIL_LIFO || rel >= self.active_cap || rel.checked_add(old.size())? != self.active_cursor {
      return None;
    }
    let end = rel.checked_add(new.size())?;
    // SAFETY: off identifies a live payload inside the active range.
    let block = unsafe { pool.ptr_at(off) };
    if end > self.active_cap || block.addr().get() & (new.align() - 1) != 0 {
      return None;
    }
    if self.zero_on_free && new.size() < old.size() {
      // SAFETY: The tail belongs to the source until the cursor rewinds.
      unsafe {
        block
          .byte_add(new.size())
          .as_ptr()
          .write_bytes(0, old.size() - new.size())
      };
    }
    self.active_cursor = end;
    if grow_zeroed && old.size() < new.size() {
      // SAFETY: This newly claimed tail lies strictly below the committed cursor.
      unsafe {
        block
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, new.size() - old.size())
      };
    }
    Some(NonNull::slice_from_raw_parts(block, new.size()))
  }

  /// # Safety
  /// The block is live and exclusively owned. The nonzero layouts satisfy grow.
  #[inline]
  pub(crate) unsafe fn grow(
    &mut self,
    pool: &GranuleSpanPool<PAGE_SHIFT>,
    off: usize,
    old: Layout,
    new: Layout,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Delegated with the caller's live block and fitting layouts.
    unsafe { self.resize_in_place(pool, off, old, new, false) }
  }

  /// # Safety
  /// The block is live and exclusively owned. The nonzero layouts satisfy grow_zeroed.
  #[inline]
  pub(crate) unsafe fn grow_zeroed(
    &mut self,
    pool: &GranuleSpanPool<PAGE_SHIFT>,
    off: usize,
    old: Layout,
    new: Layout,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Delegated with the caller's live block and fitting layouts.
    unsafe { self.resize_in_place(pool, off, old, new, true) }
  }

  /// # Safety
  /// The block is live and exclusively owned. The nonzero layouts satisfy shrink.
  #[inline]
  pub(crate) unsafe fn shrink(
    &mut self,
    pool: &GranuleSpanPool<PAGE_SHIFT>,
    off: usize,
    old: Layout,
    new: Layout,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Delegated with the caller's live block and fitting layouts.
    unsafe { self.resize_in_place(pool, off, old, new, false) }
  }

  /// Sealing is lazy. A replacement is not required until the next allocation.
  pub(crate) fn advance_epoch(&mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>) {
    if let Some(id) = self.detach_active() {
      // SAFETY: Taking the active ID detaches the corresponding Live descriptor.
      let chunk = unsafe { self.descriptors.get_mut(id) };
      if chunk.live_allocs != 0 {
        chunk.state = ChunkState::Sealed;
      } else {
        self.emptied_sealed(pool, id);
      }
    }
  }

  fn pop_sealed_empty(&mut self) -> Option<u32> {
    let id = self.sealed_empty_head;
    if id == DESC_NONE {
      return None;
    }
    // SAFETY: Entries on this list remain Live until detached for reset or purge.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    self.sealed_empty_head = chunk.next;
    chunk.next = DESC_NONE;
    Some(id)
  }

  pub(crate) fn reset_idle(&mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>) {
    if self.active_live_allocs == 0
      && let Some(id) = self.detach_active()
    {
      self.idle_or_retire(pool, id);
    }
    while let Some(id) = self.pop_sealed_empty() {
      self.idle_or_retire(pool, id);
    }
  }

  pub(crate) fn try_reset_all(
    &mut self,
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
  ) -> Result<(), ResetError> {
    if self.epoch_region_live_allocs != 0 {
      return Err(ResetError::Busy {
        live_allocs: self.epoch_region_live_allocs,
      });
    }
    self.reset_idle(pool);
    Ok(())
  }

  /// Return flushed data bytes, excluding permanently retained metadata pages.
  pub(crate) fn purge_to_pool(&mut self, pool: &mut GranuleSpanPool<PAGE_SHIFT>) -> usize {
    let mut bytes = 0;
    while let Some(id) = self.pop_sealed_empty() {
      bytes += self.retire(pool, id);
    }
    let keep = if self.release_excess_chunks {
      self.initial_chunks
    } else {
      0
    };
    while self.idle_len > keep {
      let id = self.pop_idle();
      bytes += self.retire(pool, id);
    }
    bytes
  }

  pub(crate) fn stats(&self, _pool: &GranuleSpanPool<PAGE_SHIFT>) -> EpochStats {
    let mut stats = EpochStats {
      active_chunk: self.active.is_some(),
      active_cursor_bytes: self.active_cursor,
      active_capacity_bytes: self.active_cap,
      next_generation: self.next_generation,
      owned_ordinary_chunks: self.owned_ordinary_chunks,
      owned_oversize_chunks: self.owned_oversize_chunks,
      idle_chunks: self.idle_len,
      epoch_region_live_allocs: self.epoch_region_live_allocs,
      ..EpochStats::default()
    };
    if let Some(id) = self.active {
      // SAFETY: The active ID names a Live descriptor under the shared guard.
      let chunk = unsafe { self.descriptors.get(id) };
      stats.active_generation = chunk.generation;
    }
    stats
  }
}

#[cfg(test)]
#[allow(
  dead_code,
  reason = "C4 hooks for generation wrap and acquisition rollback tests"
)]
impl<const PAGE_SHIFT: u32, const TAIL_LIFO: bool, const AUTO_RESET: bool>
  EpochCore<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>
{
  /// # Safety
  /// The caller must uphold the same fresh-pool requirements as new.
  pub(crate) unsafe fn new_with_fault(
    pool: &mut GranuleSpanPool<PAGE_SHIFT>,
    opts: EpochOptions,
    zero_on_free: bool,
    point: super::granule::FaultPoint,
    skip: usize,
  ) -> Result<Self, InitError> {
    // SAFETY: The caller supplies a fresh pool as for normal initialization.
    let mut engine = unsafe { Self::empty(pool, opts, zero_on_free)? };
    engine.descriptors.fail_at(point, skip);
    engine.initialize(pool)
  }

  pub(crate) fn set_next_generation(&mut self, generation: u64) {
    self.next_generation = generation;
  }

  pub(crate) fn descriptors_mut(&mut self) -> &mut DescriptorPool<ChunkMeta> {
    let _ = self.sync_active();
    &mut self.descriptors
  }

  pub(crate) fn chunk_heads(&self) -> (Option<u32>, u32, u32) {
    (self.active, self.idle_head, self.sealed_empty_head)
  }
}

#[cfg(test)]
#[test]
fn c4_active_replacement_rollback_and_sealed_frees() {
  use super::granule::FaultPoint;
  use core::mem::MaybeUninit;

  // One prefix page, one descriptor page and two adjacent ordinary chunks.
  #[repr(C, align(8192))]
  struct Backing([MaybeUninit<u8>; 4 * 4096]);
  let mut storage = Backing([MaybeUninit::new(0); 4 * 4096]);
  let opts = EpochOptions::new().with_chunk_size(4096);
  let layout = EpochCore::<12, true, true>::layout(storage.0.len(), opts).unwrap();
  let root = NonNull::from(&mut storage.0).cast::<u8>();
  // SAFETY: The aligned storage stays exclusively assigned to this pool and
  // its one descriptor directory. Its entire prefix is initialized to zero.
  let mut pool = unsafe { GranuleSpanPool::<12>::new(root, layout) };
  // SAFETY: This fresh pool and directory are used only by this engine.
  let mut epoch = unsafe { EpochCore::<12, true, true>::new(&mut pool, opts, true) }.unwrap();
  let half = Layout::new::<[u8; 2048]>();
  let small = Layout::new::<[u8; 64]>();
  let offset = |block: NonNull<[u8]>| block.cast::<u8>().addr().get() - root.addr().get();
  let first = offset(epoch.allocate(&mut pool, half).unwrap());
  let second = offset(epoch.allocate(&mut pool, half).unwrap());
  let old_id = epoch.active.unwrap();
  let before = epoch.stats(&pool);
  assert_eq!(before.active_cursor_bytes, 4096);
  // Inject directly so this test never flushes the active cache before sealing.
  epoch.descriptors.fail_at(FaultPoint::Validated, 0);
  assert!(epoch.allocate(&mut pool, small).is_err());
  assert_eq!(epoch.stats(&pool), before);
  assert_eq!(epoch.active_live_allocs, 2);
  pool.verify_invariants();

  let next = offset(epoch.allocate(&mut pool, small).unwrap());
  assert_eq!(second + half.size(), next);
  // SAFETY: Both allocations in the original chunk are still live.
  let old = unsafe { epoch.descriptors.get(old_id) };
  assert_eq!(old.state, ChunkState::Sealed);
  assert_eq!((old.cursor, old.live_allocs), (4096, 2));
  let stricter = Layout::from_size_align(128, 8192).unwrap();
  // SAFETY: next is the new active tail. Its address is 4096 modulo 8192.
  assert!(unsafe { epoch.grow(&pool, next, small, stricter) }.is_none());
  // SAFETY: These disjoint blocks are live with their original layouts.
  unsafe {
    epoch.deallocate(&mut pool, first, half);
    epoch.deallocate(&mut pool, next, small);
  }
  assert_eq!(epoch.stats(&pool).active_cursor_bytes, 0);
  let larger = Layout::new::<[u8; 2049]>();
  // SAFETY: second is still live. Its end coincides with the empty active
  // cursor, but its start is outside the active range.
  assert!(unsafe { epoch.grow(&pool, second, half, larger) }.is_none());
  epoch.advance_epoch(&mut pool);
  assert_eq!(epoch.stats(&pool).active_capacity_bytes, 0);
  // SAFETY: Sealing the empty chunk did not invalidate second.
  assert!(unsafe { epoch.grow(&pool, second, half, larger) }.is_none());
  let reused = offset(epoch.allocate(&mut pool, small).unwrap());
  assert_eq!(reused, next);
  // SAFETY: The original sealed chunk still owns second.
  unsafe { epoch.deallocate(&mut pool, second, half) };
  assert_eq!(epoch.active_live_allocs, 1);
  assert_eq!(epoch.stats(&pool).active_cursor_bytes, small.size());
  assert_eq!(epoch.epoch_region_live_allocs, 1);
  // SAFETY: The new active allocation survived the sealed chunk's last free.
  unsafe { epoch.deallocate(&mut pool, reused, small) };
  epoch.try_reset_all(&mut pool).unwrap();
  pool.verify_invariants();
}
