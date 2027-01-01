//! Single-threaded bump chunks backed by the shared granule pool.
//!
//! Only Active, Idle and SealedEmpty chunks need an index. A live Sealed or
//! Oversize chunk remains reachable through every granule of its page-map span.
//! EpochEngine holds the authoritative cursor and live count of the Active chunk.
//! Detaching it writes both back before any other state can use its descriptor.

use core::{
  alloc::{AllocError, Layout},
  marker::PhantomData,
  num::NonZeroUsize,
  ptr::NonNull,
};

use super::{
  config::Config,
  error::{Busy, InitError},
  granule::{DESC_NONE, DescriptorPool, GranulePool, Span, TagMode},
  math::{abs_align_pad, bytes_to_granules_ceil, granule_size, granules_to_bytes, run_for},
  options::{ArenaOptions, EpochOptions},
  scrub::scrub,
  stats::EpochStats,
};
#[cfg(test)]
use super::{
  engine::Hybrid,
  granule::{MetadataLayout, NO_DRAWERS},
  test_config::Pages4K,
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
  // Both endpoints are relative to the chunk base.
  start: usize,
  end: usize,
}

#[inline]
fn placement(base: usize, cursor: usize, cap: usize, layout: Layout) -> Option<Placement> {
  let start = cursor.checked_add(abs_align_pad(base, cursor, layout.align())?)?;
  let end = start.checked_add(layout.size())?;
  (end <= cap).then_some(Placement { start, end })
}

/// Makes a block shorter where it is, wherever it lies in its chunk. `None` if the new layout is longer, or if the
/// address does not suit its alignment, and then nothing has happened.
///
/// What the block gives up comes back with the chunk. That counts its blocks and not their bytes, so its engine does
/// not have to know.
///
/// A block that is longer than an ordinary chunk has one to itself, which comes back at once if the block moves. If
/// it becomes less than half as long, it stays only in the `last` attempt, when nothing else has room for it.
///
/// # Safety
/// `block` is a live block of the epoch engine that `opts` describes, it fits `old`, and the pointer is valid for all
/// of it. The caller has the block for itself, and gives up what lies behind the new length.
#[inline]
pub(crate) unsafe fn shorten_in_chunk<C: Config>(
  block: NonNull<u8>,
  old: Layout,
  new: Layout,
  opts: &ArenaOptions,
  last: bool,
) -> Option<NonNull<[u8]>> {
  let given_up = old.size().checked_sub(new.size())?;
  if block.addr().get() & (new.align() - 1) != 0 {
    return None;
  }
  let granules = |bytes| bytes_to_granules_ceil(bytes, C::GRANULE_SHIFT);
  if !last
    && new.size() < old.size() / 2
    && granules(old.size()) > granules(opts.epoch().chunk_size())
  {
    return None;
  }
  if opts.memory().zero_on_free() {
    // SAFETY: These are the last bytes of the block, and the caller gives them up.
    unsafe { scrub(block.byte_add(new.size()), given_up) };
  }
  Some(NonNull::slice_from_raw_parts(block, new.size()))
}

/// How long chunks are, in granules.
#[derive(Clone, Copy)]
pub(crate) struct ChunkRules {
  /// An ordinary chunk.
  pub(crate) chunk: u32,
  /// All chunks together, as `max_chunks` says.
  limit: usize,
}

impl ChunkRules {
  pub(crate) fn new(opts: EpochOptions, page_shift: u32) -> Option<Self> {
    let chunk = bytes_to_granules_ceil(opts.chunk_size(), page_shift)?;
    let limit = opts
      .max_chunks()
      .map_or(usize::MAX, |chunks| chunks.saturating_mul(chunk as usize));
    Some(Self { chunk, limit })
  }

  /// What a chunk of `count` granules counts for the limit: a longer one is one chunk, and a shorter
  /// one is only a part.
  #[inline]
  pub(crate) fn counted(self, count: u32) -> usize {
    count.min(self.chunk) as usize
  }

  /// Whether the limit leaves room for a chunk of `count` granules beside others that count `used`.
  #[inline]
  pub(crate) fn allow(self, count: u32, used: usize) -> bool {
    self.counted(count) <= self.limit.saturating_sub(used)
  }

  /// The length and the alignment of the next ordinary chunk.
  ///
  /// If there is no run of the configured length, or the limit does not leave as much, a chunk is only as long as
  /// its `first` block needs, wherever the chunk begins. In the `last` attempt it is no longer than the block
  /// itself, and begins where the block can.
  pub(crate) fn next_chunk(
    self,
    page_shift: u32,
    used: usize,
    first: Option<Layout>,
    last: bool,
    has_run: impl FnOnce(u32) -> bool,
  ) -> Option<(u32, usize)> {
    let granule = granule_size(page_shift);
    if self.allow(self.chunk, used) && has_run(self.chunk) {
      return Some((self.chunk, granule));
    }
    let first = first?;
    let (short, align) = if last {
      (
        bytes_to_granules_ceil(first.size(), page_shift)?,
        first.align(),
      )
    } else {
      (run_for(first, page_shift)?, granule)
    };
    (short < self.chunk && self.allow(short, used)).then_some((short, align))
  }
}

#[repr(C)]
pub struct EpochEngine<C> {
  // The root-derived cursor stays in [active_base, active_end], inclusive.
  // With no active chunk all three addresses equal the aligned sentinel.
  active_ptr: NonNull<u8>,
  active_end: usize,
  active_live_allocs: usize,
  active_base: NonNull<u8>,
  zero_on_free: bool,
  release_excess_chunks: bool,
  rules: ChunkRules,
  active: Option<u32>,
  // Sum of live allocations in Sealed and Oversize chunks. Only detachment,
  // oversize acquisition and inactive frees change it.
  inactive_live_allocs: usize,
  chunk_cap: usize,
  idle_head: u32,
  sealed_empty_head: u32,
  idle_len: usize,
  owned_ordinary_chunks: usize,
  owned_oversize_chunks: usize,
  /// The ordinary chunks that are shorter than the rules say.
  short_chunks: usize,
  /// What all chunks count for the limit of the rules.
  counted_granules: usize,
  next_generation: u64,
  initial_chunks: usize,
  descriptors: DescriptorPool<ChunkMeta>,
  _config: PhantomData<C>,
}

impl<C: Config> EpochEngine<C> {
  /// The granules of the chunks that the engine starts with, or of its first one.
  pub(crate) fn min_span_granules(opts: EpochOptions) -> Result<usize, InitError> {
    let chunks = opts.initial_chunks().max(1);
    if opts.max_chunks().is_some_and(|max| max < chunks) {
      return Err(EpochOptions::BAD_MAX_CHUNKS);
    }
    let pages = bytes_to_granules_ceil(opts.chunk_size(), C::GRANULE_SHIFT)
      .ok_or(EpochOptions::BAD_CHUNK_SIZE)?;
    chunks
      .checked_mul(pages as usize)
      .ok_or(InitError::CapacityTooSmall)
  }

  /// # Safety
  /// `pool` is fresh, `directory` belongs exclusively to this engine, and its backing remains live
  /// while the engine exists. All subsequent operations must pair this engine with this same pool.
  pub(crate) unsafe fn new_with_directory(
    pool: &mut GranulePool<C>,
    directory: usize,
    opts: EpochOptions,
    zero_on_free: bool,
  ) -> Result<Self, InitError> {
    // SAFETY: The caller reserves `directory` in `pool` exclusively for this engine.
    let engine = unsafe { Self::empty_with_directory(pool, directory, opts, zero_on_free)? };
    engine.initialize(pool)
  }

  /// # Safety
  /// The directory and backing requirements of `new_with_directory` apply here as well.
  unsafe fn empty_with_directory(
    pool: &mut GranulePool<C>,
    directory: usize,
    opts: EpochOptions,
    zero_on_free: bool,
  ) -> Result<Self, InitError> {
    let rules = ChunkRules::new(opts, C::GRANULE_SHIFT).ok_or(EpochOptions::BAD_CHUNK_SIZE)?;
    let chunk_cap =
      granules_to_bytes(rules.chunk, C::GRANULE_SHIFT).ok_or(InitError::CapacityTooSmall)?;
    let sentinel = Self::empty_ptr();
    Ok(Self {
      active_ptr: sentinel,
      active_end: sentinel.addr().get(),
      active_live_allocs: 0,
      active_base: sentinel,
      zero_on_free,
      release_excess_chunks: opts.release_excess_chunks(),
      rules,
      active: None,
      inactive_live_allocs: 0,
      chunk_cap,
      idle_head: DESC_NONE,
      sealed_empty_head: DESC_NONE,
      idle_len: 0,
      owned_ordinary_chunks: 0,
      owned_oversize_chunks: 0,
      short_chunks: 0,
      counted_granules: 0,
      next_generation: 1,
      initial_chunks: opts.initial_chunks(),
      // SAFETY: The constructor owns `directory` exclusively.
      descriptors: unsafe { DescriptorPool::new(pool, directory, 1 << 30)? },
      _config: PhantomData,
    })
  }

  #[inline]
  fn empty_ptr() -> NonNull<u8> {
    // Validated page shifts give a nonzero granule size. This zero-capacity
    // sentinel is used only for address arithmetic and is never dereferenced.
    let addr = NonZeroUsize::new(granule_size(C::GRANULE_SHIFT)).unwrap_or(NonZeroUsize::MIN);
    NonNull::without_provenance(addr)
  }

  #[inline]
  fn active_cap(&self) -> usize {
    self.active_end - self.active_base.addr().get()
  }

  #[inline]
  fn active_cursor(&self) -> usize {
    self.active_ptr.addr().get() - self.active_base.addr().get()
  }

  fn initialize(mut self, pool: &mut GranulePool<C>) -> Result<Self, InitError> {
    for i in 0..self.initial_chunks {
      let (id, _) = self
        .acquire_ordinary(pool, None)
        .map_err(|AllocError| InitError::CapacityTooSmall)?;
      if i == 0 {
        self.activate(pool, id);
      } else {
        self.push_idle(id);
      }
    }
    Ok(self)
  }

  #[inline]
  pub(crate) fn epoch_region_live_allocs(&self) -> usize {
    // Each nonzero allocation occupies at least one disjoint byte of the
    // isize-bounded window.
    self.active_live_allocs + self.inactive_live_allocs
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  pub(crate) fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }

  #[inline]
  pub(crate) fn descriptor_bytes(&self) -> usize {
    // These granules form a subset of the checked, live data window.
    granules_to_bytes(self.descriptors.meta_granules(), C::GRANULE_SHIFT).unwrap_or(0)
  }

  /// The granules that serve this block, if they begin in the right place. `None` if `max_chunks` rules it out for
  /// good.
  pub(crate) fn granules_for(&self, layout: Layout) -> Option<u32> {
    bytes_to_granules_ceil(layout.size(), C::GRANULE_SHIFT)
      .filter(|&count| self.rules.allow(count, 0))
  }

  /// Fresh slots start detached. Validate the first allocation, if present,
  /// before the single descriptor construction and before sealing the old chunk.
  #[cold]
  #[inline(never)]
  fn acquire_ordinary(
    &mut self,
    pool: &mut GranulePool<C>,
    first: Option<Layout>,
  ) -> Result<(u32, Placement), AllocError> {
    let (count, align) = self
      .rules
      .next_chunk(
        C::GRANULE_SHIFT,
        self.counted_granules,
        first,
        pool.tries_every_run(),
        |count| pool.find_span(count).is_some(),
      )
      .ok_or(AllocError)?;
    let root = pool.root_addr();
    let acquired = self.descriptors.acquire(
      pool,
      count,
      align,
      TagMode::BumpEpoch,
      |span| match first {
        Some(layout) => placement(root + span.offset, 0, span.bytes, layout).ok_or(AllocError),
        None => Ok(Placement { start: 0, end: 0 }),
      },
      |span, _| ChunkMeta::new(span, ChunkState::Idle, 0, 0),
    )?;
    self.owned_ordinary_chunks += 1;
    self.short_chunks += usize::from(count < self.rules.chunk);
    self.counted_granules += self.rules.counted(count);
    Ok(acquired)
  }

  #[cold]
  #[inline(never)]
  fn allocate_oversize(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let count = bytes_to_granules_ceil(layout.size(), C::GRANULE_SHIFT).ok_or(AllocError)?;
    if !self.rules.allow(count, self.counted_granules) {
      return Err(AllocError);
    }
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
    self.counted_granules += self.rules.counted(count);
    self.inactive_live_allocs += 1;
    // SAFETY: The aligned span just committed contains the entire request.
    let ptr = unsafe { pool.ptr_at(offset) };
    Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
  }

  fn activate(&mut self, pool: &GranulePool<C>, id: u32) {
    let generation = self.next_generation;
    self.next_generation = generation.wrapping_add(1);
    // SAFETY: Only a detached Live ordinary chunk is passed to activate.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    chunk.state = ChunkState::Active;
    chunk.next = DESC_NONE;
    chunk.cursor = 0;
    chunk.live_allocs = 0;
    chunk.generation = generation;
    // SAFETY: This live chunk owns the checked span [offset, offset + cap).
    // Cache a pointer derived from the root, never from a caller's allocation.
    let base = unsafe { pool.ptr_at(chunk.offset) };
    self.active_ptr = base;
    self.active_end = base.addr().get() + chunk.cap;
    self.active_live_allocs = 0;
    self.active_base = base;
    self.active = Some(id);
  }

  fn sync_active(&mut self) -> Option<u32> {
    let id = self.active?;
    let cursor = self.active_cursor();
    // SAFETY: Only activate installs an ID, after the descriptor is Live.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    chunk.cursor = cursor;
    chunk.live_allocs = self.active_live_allocs;
    Some(id)
  }

  fn detach_active(&mut self) -> Option<u32> {
    let id = self.sync_active()?;
    self.inactive_live_allocs += self.active_live_allocs;
    self.active = None;
    let sentinel = Self::empty_ptr();
    self.active_ptr = sentinel;
    self.active_end = sentinel.addr().get();
    self.active_live_allocs = 0;
    self.active_base = sentinel;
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

  fn retire(&mut self, pool: &mut GranulePool<C>, id: u32) -> usize {
    // SAFETY: Retire only detached, Live chunks after their last allocation.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    let (start, count, bytes) = (chunk.start, chunk.count, chunk.cap);
    let state = core::mem::replace(&mut chunk.state, ChunkState::Retired);
    if state == ChunkState::Oversize {
      self.owned_oversize_chunks -= 1;
    } else {
      self.owned_ordinary_chunks -= 1;
      self.short_chunks -= usize::from(count < self.rules.chunk);
    }
    self.counted_granules -= self.rules.counted(count);
    pool.release_span(start, count);
    // SAFETY: The map and every engine list are now free of this ID.
    unsafe { self.descriptors.retire_id(id) };
    bytes
  }

  fn idle_or_retire(&mut self, pool: &mut GranulePool<C>, id: u32) {
    // SAFETY: The chunk is Live, empty and detached.
    let short = unsafe { self.descriptors.get(id) }.count < self.rules.chunk;
    // Every idle chunk holds any ordinary block. A short one goes back: next to its neighbours, it can
    // become a run of full length.
    if short || (self.release_excess_chunks && self.idle_len >= self.initial_chunks) {
      self.retire(pool, id);
    } else {
      self.push_idle(id);
    }
  }

  fn emptied_sealed(&mut self, pool: &mut GranulePool<C>, id: u32) {
    if C::EPOCH_AUTO_RESET {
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
  fn commit_bump(&mut self, place: Placement, size: usize) -> NonNull<[u8]> {
    // SAFETY: The validated placement ends at most one byte past the chunk.
    self.active_ptr = unsafe { self.active_base.byte_add(place.end) };
    self.active_live_allocs += 1;
    // SAFETY: The checked, nonempty placement lies inside the active chunk.
    NonNull::slice_from_raw_parts(unsafe { self.active_base.byte_add(place.start) }, size)
  }

  /// Allocates at the cursor of the active chunk, if the block fits behind it.
  ///
  /// The public surface has already handled zero-size operations and admission.
  #[inline(always)]
  pub(crate) fn allocate_at_hand(&mut self, layout: Layout) -> Option<NonNull<[u8]>> {
    if layout.align() <= granule_size(C::GRANULE_SHIFT) {
      // The end is granule-aligned, even for the empty sentinel. Layout's
      // alignment divides it, so p <= end implies p + mask cannot wrap and
      // p <= aligned <= end. A nonzero request always misses the sentinel.
      let p = self.active_ptr.addr().get();
      let mask = layout.align() - 1;
      let aligned = p.wrapping_add(mask) & !mask;
      let size = layout.size();
      if size <= self.active_end - aligned {
        // SAFETY: The padding and payload fit in the unused part of this
        // chunk. Both pointers retain the region provenance of the cursor.
        let start = unsafe { self.active_ptr.byte_add(aligned - p) };
        // SAFETY: The new cursor is at most one past the last chunk byte.
        self.active_ptr = unsafe { start.byte_add(size) };
        self.active_live_allocs += 1;
        return Some(NonNull::slice_from_raw_parts(start, size));
      }
    }
    None
  }

  /// Allocates at the cursor, in another chunk if the active one is full.
  #[inline]
  pub(crate) fn allocate(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    match self.allocate_at_hand(layout) {
      Some(block) => Ok(block),
      None => self.allocate_slow(pool, layout),
    }
  }

  #[cold]
  #[inline(never)]
  fn allocate_slow(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let slack = layout
      .align()
      .saturating_sub(granule_size(C::GRANULE_SHIFT));
    // An ordinary chunk may begin where such a block does not fit into it.
    let oversize = layout
      .size()
      .checked_add(slack)
      .is_none_or(|bytes| bytes > self.chunk_cap);
    // Only over-aligned requests have yet to try the active chunk. An oversize one does so in the last attempt.
    if slack != 0
      && (!oversize || pool.tries_every_run())
      && let Some(place) = placement(
        self.active_base.addr().get(),
        self.active_cursor(),
        self.active_cap(),
        layout,
      )
    {
      return Ok(self.commit_bump(place, layout.size()));
    }
    if oversize {
      return self.allocate_oversize(pool, layout);
    }

    let (id, place) = if self.idle_head != DESC_NONE {
      // SAFETY: A nonempty idle list points only to Live, empty ordinary chunks.
      let chunk = unsafe { self.descriptors.get(self.idle_head) };
      let place =
        placement(pool.root_addr() + chunk.offset, 0, chunk.cap, layout).ok_or(AllocError)?;
      (self.pop_idle(), place)
    } else {
      self.acquire_ordinary(pool, Some(layout))?
    };
    self.advance_epoch(pool);
    self.activate(pool, id);
    Ok(self.commit_bump(place, layout.size()))
  }

  #[inline]
  pub(crate) fn allocate_zeroed(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let block = self.allocate(pool, layout)?;
    // SAFETY: allocate just granted exclusive access to every returned byte.
    unsafe { block.cast::<u8>().as_ptr().write_bytes(0, block.len()) };
    Ok(block)
  }

  #[inline]
  fn is_active_tail(&self, addr: usize, old: Layout) -> bool {
    // A live active block puts the cursor strictly above the base. For a
    // valid nonempty allocation, addr + size cannot wrap. If it ends at
    // this cursor, its last byte is in the active span, which is disjoint
    // from every other span. At an empty cursor a sealed neighbor could
    // also end at the base, hence the live-count check.
    C::EPOCH_TAIL_REUSE
      && self.active_live_allocs != 0
      && addr.wrapping_add(old.size()) == self.active_ptr.addr().get()
  }

  /// Attempts to deallocate `addr` directly from the disjoint active chunk without touching
  /// `PageMap`. Returns `Some(rewound)` if `addr` belonged to the active chunk, or `None` if it
  /// belongs to an inactive epoch chunk or another engine in a composite arena.
  ///
  /// # Safety
  /// If `addr` lies in `[active_base, active_end)`, it identifies a live allocation fitting `old`
  /// and the caller relinquishes all access to it.
  #[inline(always)]
  pub(crate) unsafe fn try_deallocate_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    if self.is_active_tail(addr, old) {
      // SAFETY: The live block ends at the root-derived active cursor.
      let block = unsafe { self.active_ptr.byte_sub(old.size()) };
      if self.zero_on_free {
        // SAFETY: The caller relinquishes exactly these payload bytes.
        unsafe { scrub(block, old.size()) };
      }
      self.active_live_allocs -= 1;
      if C::EPOCH_AUTO_RESET && self.active_live_allocs == 0 {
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
      // SAFETY: Epoch returns exactly the requested size, so old covers all
      // relinquished bytes without entering any neighboring live allocation.
      unsafe { scrub(self.active_base.byte_add(rel), old.size()) };
    }
    self.active_live_allocs -= 1;
    if C::EPOCH_AUTO_RESET && self.active_live_allocs == 0 {
      self.active_ptr = self.active_base;
    }
    Some(false)
  }

  /// Return whether a tail rewind occurred. A last-free automatic reset is
  /// independent of EPOCH_TAIL_REUSE and does not count as a rewind.
  ///
  /// # Safety
  /// addr and old identify a nonzero, live allocation owned by this epoch.
  /// The caller relinquishes all access to it.
  #[inline]
  pub(crate) unsafe fn deallocate_addr(
    &mut self,
    pool: &mut GranulePool<C>,
    addr: usize,
    old: Layout,
  ) -> bool {
    // SAFETY: Caller guarantees `addr` and `old` identify a live epoch allocation.
    if let Some(rewound) = unsafe { self.try_deallocate_active(addr, old) } {
      return rewound;
    }
    // SAFETY: This live region block is outside the disjoint active range.
    unsafe { self.deallocate_inactive(pool, addr, old) };
    false
  }

  /// # Safety
  /// The caller relinquished a live Sealed or Oversize allocation at addr.
  #[cold]
  #[inline(never)]
  unsafe fn deallocate_inactive(&mut self, pool: &mut GranulePool<C>, addr: usize, old: Layout) {
    let off = addr.wrapping_sub(pool.root_addr());
    let Some(id) = pool.epoch_id(off) else {
      pool.ignore_free();
      return;
    };
    if self.zero_on_free {
      // SAFETY: This live block still owns exactly old.size() bytes at off.
      unsafe { scrub(pool.ptr_at(off), old.size()) };
    }
    // SAFETY: Every page of this live allocation names its Live descriptor.
    let chunk = unsafe { self.descriptors.get_mut(id) };
    chunk.live_allocs -= 1;
    self.inactive_live_allocs -= 1;
    match chunk.state {
      ChunkState::Sealed if chunk.live_allocs == 0 => self.emptied_sealed(pool, id),
      ChunkState::Oversize => {
        self.retire(pool, id);
      }
      _ => {}
    }
  }

  /// # Safety
  /// addr and old identify an exclusively owned, live allocation. Both layouts
  /// are nonzero. None leaves the whole old allocation unchanged for relocation.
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
    // The tail's start lies below the cursor and hence below active_end.
    if new.size() > self.active_end - addr || addr & (new.align() - 1) != 0 {
      return None;
    }
    let old_end = self.active_ptr;
    // SAFETY: The live block ends at the root-derived active cursor.
    let block = unsafe { old_end.byte_sub(old.size()) };
    // SAFETY: The new payload fits through the end of this chunk.
    let new_end = unsafe { block.byte_add(new.size()) };
    if self.zero_on_free && new.size() < old.size() {
      // SAFETY: The tail belongs to the source until the cursor rewinds.
      unsafe { scrub(new_end, old.size() - new.size()) };
    }
    self.active_ptr = new_end;
    if grow_zeroed && old.size() < new.size() {
      // SAFETY: This newly claimed tail lies strictly below the committed cursor.
      unsafe { old_end.as_ptr().write_bytes(0, new.size() - old.size()) };
    }
    Some(NonNull::slice_from_raw_parts(block, new.size()))
  }

  /// Sealing is lazy. A replacement is not required until the next allocation.
  pub(crate) fn advance_epoch(&mut self, pool: &mut GranulePool<C>) {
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

  pub(crate) fn reset_idle(&mut self, pool: &mut GranulePool<C>) {
    if self.active_live_allocs == 0
      && let Some(id) = self.detach_active()
    {
      self.idle_or_retire(pool, id);
    }
    while let Some(id) = self.pop_sealed_empty() {
      self.idle_or_retire(pool, id);
    }
  }

  pub(crate) fn try_reset_all(&mut self, pool: &mut GranulePool<C>) -> Result<(), Busy> {
    let live_allocs = self.epoch_region_live_allocs();
    if live_allocs != 0 {
      return Err(Busy::new(live_allocs, ()));
    }
    self.reset_idle(pool);
    Ok(())
  }

  /// Return flushed data bytes, excluding permanently retained metadata pages.
  pub(crate) fn purge_to_pool(&mut self, pool: &mut GranulePool<C>) -> usize {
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

  /// Whether there is a chunk without a live block.
  #[inline]
  pub(crate) fn has_empty_chunks(&self) -> bool {
    self.idle_len != 0
      || self.sealed_empty_head != DESC_NONE
      || (self.active.is_some() && self.active_live_allocs == 0)
  }

  /// Return every chunk without a live block, the active one and the initial ones too.
  pub(crate) fn flush(&mut self, pool: &mut GranulePool<C>) {
    if self.active_live_allocs == 0
      && let Some(id) = self.detach_active()
    {
      self.retire(pool, id);
    }
    while let Some(id) = self.pop_sealed_empty() {
      self.retire(pool, id);
    }
    while self.idle_len != 0 {
      let id = self.pop_idle();
      self.retire(pool, id);
    }
  }

  pub(crate) fn stats(&self, _pool: &GranulePool<C>) -> EpochStats {
    let mut stats = EpochStats {
      active_chunk: self.active.is_some(),
      active_cursor_bytes: self.active_cursor(),
      active_capacity_bytes: self.active_cap(),
      next_generation: self.next_generation,
      owned_ordinary_chunks: self.owned_ordinary_chunks,
      owned_oversize_chunks: self.owned_oversize_chunks,
      idle_chunks: self.idle_len,
      short_chunks: self.short_chunks,
      epoch_region_live_allocs: self.epoch_region_live_allocs(),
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
impl<C: Config> EpochEngine<C> {
  /// Validate the full bootstrap. A lazy arena must still be able to create one chunk.
  pub(crate) fn layout(usable_len: usize, opts: EpochOptions) -> Result<MetadataLayout, InitError> {
    let layout = MetadataLayout::for_granules(C::GRANULE_SHIFT, usable_len, 1, NO_DRAWERS)?;
    if Self::min_span_granules(opts)? > layout.num_span_granules() as usize {
      return Err(InitError::CapacityTooSmall);
    }
    Ok(layout)
  }

  /// # Safety
  /// pool is fresh, its first descriptor directory belongs exclusively to this
  /// engine, and its backing remains live while the engine exists. All subsequent
  /// operations must pair this engine with this same pool.
  pub(crate) unsafe fn new(
    pool: &mut GranulePool<C>,
    opts: EpochOptions,
    zero_on_free: bool,
  ) -> Result<Self, InitError> {
    // SAFETY: The caller reserves this pool's first directory for the engine.
    unsafe { Self::new_with_directory(pool, 0, opts, zero_on_free) }
  }

  /// # Safety
  /// The caller must uphold the same fresh-pool requirements as new.
  pub(crate) unsafe fn new_with_fault(
    pool: &mut GranulePool<C>,
    opts: EpochOptions,
    zero_on_free: bool,
    point: super::granule::FaultPoint,
    skip: usize,
  ) -> Result<Self, InitError> {
    // SAFETY: The caller supplies a fresh pool as for normal initialization.
    let mut engine = unsafe { Self::empty_with_directory(pool, 0, opts, zero_on_free)? };
    engine.descriptors.fail_at(point, skip);
    engine.initialize(pool)
  }

  pub(crate) fn set_next_generation(&mut self, generation: u64) {
    self.next_generation = generation;
  }

  /// # Safety
  /// off is the pool-relative offset of a live block fitting old.
  pub(crate) unsafe fn deallocate(
    &mut self,
    pool: &mut GranulePool<C>,
    off: usize,
    old: Layout,
  ) -> bool {
    let addr = pool.root_addr() + off;
    // SAFETY: The caller transfers ownership of that live block.
    unsafe { self.deallocate_addr(pool, addr, old) }
  }

  pub(crate) fn descriptors_mut(&mut self) -> &mut DescriptorPool<ChunkMeta> {
    let _ = self.sync_active();
    &mut self.descriptors
  }

  pub(crate) fn chunk_heads(&self) -> (Option<u32>, u32, u32) {
    (self.active, self.idle_head, self.sealed_empty_head)
  }

  /// Compares the counts of the engine with the chunks that the page map names.
  pub(crate) fn verify_invariants(&self, pool: &GranulePool<C>) {
    let (mut ordinary, mut oversize, mut short, mut counted) = (0, 0, 0, 0);
    let mut g = 0;
    while g < pool.num_data_granules() {
      let off = pool.metadata_bytes() + ((g as usize) << C::GRANULE_SHIFT);
      let Some(id) = pool.epoch_id(off) else {
        g += 1;
        continue;
      };
      // SAFETY: Only Live IDs are in the page map.
      let chunk = unsafe { self.descriptors.get(id) };
      assert_eq!((chunk.start, chunk.offset), (g, off));
      assert_eq!(chunk.cap, (chunk.count as usize) << C::GRANULE_SHIFT);
      if chunk.state == ChunkState::Oversize {
        oversize += 1;
      } else {
        ordinary += 1;
        short += usize::from(chunk.count < self.rules.chunk);
        assert!(chunk.count <= self.rules.chunk);
        assert!(chunk.state != ChunkState::Idle || chunk.count == self.rules.chunk);
      }
      counted += self.rules.counted(chunk.count);
      g += chunk.count;
    }
    assert_eq!(
      (ordinary, oversize, short, counted),
      (
        self.owned_ordinary_chunks,
        self.owned_oversize_chunks,
        self.short_chunks,
        self.counted_granules
      )
    );
    assert!(counted <= self.rules.limit);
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
  let layout = EpochEngine::<Pages4K<Hybrid>>::layout(storage.0.len(), opts).unwrap();
  let root = NonNull::from(&mut storage.0).cast::<u8>();
  // SAFETY: The aligned storage stays exclusively assigned to this pool and
  // its one descriptor directory. Its entire prefix is initialized to zero.
  let mut pool = unsafe {
    GranulePool::<Pages4K<Hybrid>>::new(
      root,
      layout,
      #[cfg(rarena_asan_poison)]
      false,
    )
  };
  // SAFETY: This fresh pool and directory are used only by this engine.
  let mut epoch = unsafe { EpochEngine::<Pages4K<Hybrid>>::new(&mut pool, opts, true) }.unwrap();
  let half = Layout::new::<[u8; 2048]>();
  let small = Layout::new::<[u8; 64]>();
  let offset = |block: NonNull<[u8]>| block.cast::<u8>().addr().get() - root.addr().get();
  let first = offset(epoch.allocate(&mut pool, half).unwrap());
  let second = offset(epoch.allocate(&mut pool, half).unwrap());
  let old_id = epoch.active.unwrap();
  let before = epoch.stats(&pool);
  assert_eq!(before.active_cursor_bytes(), 4096);
  assert_eq!(before.epoch_region_live_allocs(), 2);
  // The relative end can exceed isize::MAX even for a valid new Layout.
  let huge = Layout::from_size_align(isize::MAX as usize, 1).unwrap();
  // SAFETY: second is the live tail and huge satisfies the grow size relation.
  assert!(unsafe { epoch.resize_in_place(pool.root_addr() + second, half, huge, false) }.is_none());
  assert_eq!(epoch.stats(&pool), before);
  // Inject directly so this test never flushes the active cache before sealing.
  epoch.descriptors.fail_at(FaultPoint::Validated, 0);
  assert!(epoch.allocate(&mut pool, small).is_err());
  assert_eq!(epoch.stats(&pool), before);
  assert_eq!(epoch.active_live_allocs, 2);
  pool.verify_invariants();

  let next = offset(epoch.allocate(&mut pool, small).unwrap());
  assert_eq!(second + half.size(), next);
  assert_eq!(epoch.inactive_live_allocs, 2);
  assert_eq!(epoch.epoch_region_live_allocs(), 3);
  assert_eq!(epoch.try_reset_all(&mut pool), Err(Busy::new(3, ())));
  // SAFETY: Both allocations in the original chunk are still live.
  let old = unsafe { epoch.descriptors.get(old_id) };
  assert_eq!(old.state, ChunkState::Sealed);
  assert_eq!((old.cursor, old.live_allocs), (4096, 2));
  let stricter = Layout::from_size_align(128, 8192).unwrap();
  // SAFETY: next is the new active tail. Its address is 4096 modulo 8192.
  assert!(
    unsafe { epoch.resize_in_place(pool.root_addr() + next, small, stricter, false) }.is_none()
  );
  // SAFETY: These disjoint blocks are live with their original layouts.
  unsafe {
    epoch.deallocate(&mut pool, first, half);
    epoch.deallocate(&mut pool, next, small);
  }
  assert_eq!(epoch.stats(&pool).active_cursor_bytes(), 0);
  let larger = Layout::new::<[u8; 2049]>();
  // SAFETY: second is still live. Its end coincides with the empty active
  // cursor, but its start is outside the active range.
  assert!(
    unsafe { epoch.resize_in_place(pool.root_addr() + second, half, larger, false) }.is_none()
  );
  epoch.advance_epoch(&mut pool);
  assert_eq!(epoch.stats(&pool).active_capacity_bytes(), 0);
  assert_eq!(epoch.try_reset_all(&mut pool), Err(Busy::new(1, ())));
  // SAFETY: Sealing the empty chunk did not invalidate second.
  assert!(
    unsafe { epoch.resize_in_place(pool.root_addr() + second, half, larger, false) }.is_none()
  );
  let reused = offset(epoch.allocate(&mut pool, small).unwrap());
  assert_eq!(reused, next);
  // SAFETY: The original sealed chunk still owns second.
  unsafe { epoch.deallocate(&mut pool, second, half) };
  assert_eq!(epoch.active_live_allocs, 1);
  assert_eq!(epoch.stats(&pool).active_cursor_bytes(), small.size());
  assert_eq!(epoch.epoch_region_live_allocs(), 1);
  // SAFETY: The new active allocation survived the sealed chunk's last free.
  unsafe { epoch.deallocate(&mut pool, reused, small) };
  epoch.try_reset_all(&mut pool).unwrap();
  pool.verify_invariants();
}
