//! Atomic 64-bit `PageMap`, shared `SyncGranuleSpanPool`, and atomic descriptor pools.
//!
//! All metadata tables live in the reserved prefix of `Region`. Once initialized, every
//! operational `PageMap` entry is accessed exclusively through `&AtomicU64` and every active
//! descriptor directory entry is accessed exclusively through `&AtomicPtr<u8>`.

use core::{
  alloc::{AllocError, Layout},
  marker::PhantomData,
  mem::{align_of, size_of},
  ptr::{self, NonNull},
};

#[cfg(not(all(loom, test)))]
pub use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};
#[cfg(all(loom, test))]
pub use loom::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};

#[cfg(rarena_asan_poison)]
use super::super::granule::{invalidate, restore};
use super::super::{
  error::InitError,
  granule::{
    DESC_NONE, GranuleBin, LINK_NONE, PARTIAL_BIN_SCAN_LIMIT, RunIndex, SLOT_BYTES, Span, SpanLink,
    map_granule_insert, map_granule_search,
  },
  math::{
    MAX_GRANULES, abs_align_pad, bytes_to_granules_ceil, checked_align_up, granule_range_bytes,
    granule_size, granules_to_bytes, is_valid_page_shift, meta_granules_for_descriptors,
    metas_per_granule,
  },
};

/// Maximum descriptor ID strictly expressible in the 29-bit descriptor payload (`< DESC_NONE`).
pub(crate) const SYNC_MAX_DESC_IDS: u32 = MAX_GRANULES;

const TAG_SHIFT: u32 = 60;
const GEN_SHIFT: u32 = 41;
const SHARD_SHIFT: u32 = 29;
const GEN_MASK: u64 = (1u64 << 19) - 1;
const SHARD_MASK: u64 = (1u64 << 12) - 1;
const DESC_MASK: u64 = (1u64 << 29) - 1;

const TAG_FREE_OR_UNASSIGNED: u64 = 0x0;
const TAG_SENTINEL: u64 = 0x1;
const TAG_HUGE_SPAN: u64 = 0x2;
const TAG_SMALL_SLAB: u64 = 0x4;
const TAG_TLSF_SPAN: u64 = 0x5;
const TAG_BUMP_EPOCH: u64 = 0x6;

/// Decoded 64-bit `AtomicPageMapEntry` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub(crate) struct AtomicPageMapEntry(pub(crate) u64);

impl AtomicPageMapEntry {
  pub(crate) const UNASSIGNED: Self = Self(0);
  pub(crate) const INTERNAL_META: Self = Self(TAG_SENTINEL << TAG_SHIFT);
  pub(crate) const HUGE_TAIL: Self = Self((TAG_SENTINEL << TAG_SHIFT) | 1);
  pub(crate) const HUGE_INTERIOR: Self = Self((TAG_SENTINEL << TAG_SHIFT) | 2);

  #[inline]
  pub(crate) const fn free(len: u32) -> Self {
    Self(len as u64)
  }

  #[inline]
  pub(crate) const fn huge(count: u32) -> Self {
    Self((TAG_HUGE_SPAN << TAG_SHIFT) | (count as u64))
  }

  #[inline]
  const fn sharded(tag: u64, pagemap_gen: u32, owner_shard: u16, desc_id: u32) -> Self {
    Self(
      (tag << TAG_SHIFT)
        | (((pagemap_gen as u64) & GEN_MASK) << GEN_SHIFT)
        | (((owner_shard as u64) & SHARD_MASK) << SHARD_SHIFT)
        | ((desc_id as u64) & DESC_MASK),
    )
  }

  #[inline]
  pub(crate) const fn small_slab(pagemap_gen: u32, owner_shard: u16, desc_id: u32) -> Self {
    Self::sharded(TAG_SMALL_SLAB, pagemap_gen, owner_shard, desc_id)
  }

  #[inline]
  pub(crate) const fn tlsf_span(pagemap_gen: u32, owner_shard: u16, desc_id: u32) -> Self {
    Self::sharded(TAG_TLSF_SPAN, pagemap_gen, owner_shard, desc_id)
  }

  #[inline]
  pub(crate) const fn bump_epoch(pagemap_gen: u32, owner_shard: u16, desc_id: u32) -> Self {
    Self::sharded(TAG_BUMP_EPOCH, pagemap_gen, owner_shard, desc_id)
  }

  #[inline]
  pub(crate) const fn tag(self) -> u64 {
    self.0 >> TAG_SHIFT
  }

  #[inline]
  pub(crate) const fn free_len(self) -> Option<u32> {
    if self.tag() == TAG_FREE_OR_UNASSIGNED && self.0 != 0 && self.0 <= MAX_GRANULES as u64 {
      Some(self.0 as u32)
    } else {
      None
    }
  }

  #[inline]
  pub(crate) const fn huge_len(self) -> Option<u32> {
    if self.tag() == TAG_HUGE_SPAN
      && (self.0 & !(0xF << TAG_SHIFT)) <= MAX_GRANULES as u64
      && (self.0 & (MAX_GRANULES as u64)) != 0
    {
      Some((self.0 & (MAX_GRANULES as u64)) as u32)
    } else {
      None
    }
  }

  #[inline(always)]
  pub(crate) const fn pagemap_gen(self) -> u32 {
    ((self.0 >> GEN_SHIFT) & GEN_MASK) as u32
  }

  #[inline(always)]
  pub(crate) const fn owner_shard(self) -> u16 {
    ((self.0 >> SHARD_SHIFT) & SHARD_MASK) as u16
  }

  #[inline(always)]
  pub(crate) const fn desc_id(self) -> u32 {
    (self.0 & DESC_MASK) as u32
  }

  #[inline(always)]
  pub(crate) const fn decode(self, granule: u32) -> Option<SyncPageOwner> {
    match self.tag() {
      TAG_SMALL_SLAB => Some(SyncPageOwner::SmallSlab {
        pagemap_gen: self.pagemap_gen(),
        owner_shard: self.owner_shard(),
        desc_id: self.desc_id(),
      }),
      TAG_TLSF_SPAN => Some(SyncPageOwner::TlsfSpan {
        pagemap_gen: self.pagemap_gen(),
        owner_shard: self.owner_shard(),
        desc_id: self.desc_id(),
      }),
      TAG_BUMP_EPOCH => Some(SyncPageOwner::BumpEpoch {
        pagemap_gen: self.pagemap_gen(),
        owner_shard: self.owner_shard(),
        desc_id: self.desc_id(),
      }),
      TAG_HUGE_SPAN => match self.huge_len() {
        Some(count) => Some(SyncPageOwner::HugeSpan {
          start: granule,
          count,
        }),
        None => None,
      },
      _ => None,
    }
  }
}

/// Decoded live physical owner from one 64-bit `AtomicPageMapEntry` Acquire load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SyncPageOwner {
  SmallSlab {
    pagemap_gen: u32,
    owner_shard: u16,
    desc_id: u32,
  },
  TlsfSpan {
    pagemap_gen: u32,
    owner_shard: u16,
    desc_id: u32,
  },
  BumpEpoch {
    pagemap_gen: u32,
    owner_shard: u16,
    desc_id: u32,
  },
  HugeSpan {
    start: u32,
    count: u32,
  },
}

/// Publication tag mode written after descriptor commit.
#[derive(Clone, Copy)]
pub(crate) enum SyncTagMode {
  SmallSlab {
    pagemap_gen: u32,
    owner_shard: u16,
    desc_id: u32,
  },
  TlsfSpan {
    pagemap_gen: u32,
    owner_shard: u16,
    desc_id: u32,
  },
  BumpEpoch {
    pagemap_gen: u32,
    owner_shard: u16,
    desc_id: u32,
  },
}

impl SyncTagMode {
  #[inline]
  fn entry(self) -> AtomicPageMapEntry {
    match self {
      Self::SmallSlab {
        pagemap_gen,
        owner_shard,
        desc_id,
      } => AtomicPageMapEntry::small_slab(pagemap_gen, owner_shard, desc_id),
      Self::TlsfSpan {
        pagemap_gen,
        owner_shard,
        desc_id,
      } => AtomicPageMapEntry::tlsf_span(pagemap_gen, owner_shard, desc_id),
      Self::BumpEpoch {
        pagemap_gen,
        owner_shard,
        desc_id,
      } => AtomicPageMapEntry::bump_epoch(pagemap_gen, owner_shard, desc_id),
    }
  }
}

/// Checked metadata prefix layout for concurrent arenas (descriptor directories of
/// `AtomicPtr<u8>`, `SpanLinks`, and aligned 64-bit `AtomicU64` `PageMap`).
#[derive(Clone, Copy, Debug)]
pub struct SyncMetadataLayout {
  pub(crate) dir_len: usize,
  dir_bytes_each: usize,
  directories: usize,
  links_off: usize,
  pub(crate) pagemap_off: usize,
  pub(crate) metadata_reserved_bytes: usize,
  num_data_granules: u32,
}

impl SyncMetadataLayout {
  pub(crate) fn new(
    page_shift: u32,
    usable_len: usize,
    directories: usize,
  ) -> Result<Self, InitError> {
    Self::with_atomics(
      page_shift,
      usable_len,
      directories,
      size_of::<AtomicPtr<u8>>(),
      size_of::<AtomicU64>(),
      align_of::<AtomicU64>(),
    )
  }

  /// Computes layout using explicit pointer and atomic page-map entry sizes/alignments.
  pub(crate) fn with_atomics(
    page_shift: u32,
    usable_len: usize,
    directories: usize,
    ptr_size: usize,
    pm_size: usize,
    pm_align: usize,
  ) -> Result<Self, InitError> {
    if !is_valid_page_shift(page_shift) || !(1..=3).contains(&directories) {
      return Err(InitError::InvalidOptions);
    }
    let total = usable_len >> page_shift;
    if total > MAX_GRANULES as usize {
      return Err(InitError::ExceedsMaxGranules);
    }
    if total == 0 {
      return Err(InitError::CapacityTooSmall);
    }
    let overflow = InitError::ExceedsMaxGranules;
    let dir_len = meta_granules_for_descriptors(total, page_shift).ok_or(overflow)?;
    let dir_bytes_each = dir_len.checked_mul(ptr_size).ok_or(overflow)?;
    let dir_end = dir_bytes_each.checked_mul(directories).ok_or(overflow)?;
    let links_off = checked_align_up(dir_end, align_of::<SpanLink>()).ok_or(overflow)?;
    let links_end = links_off
      .checked_add(total.checked_mul(size_of::<SpanLink>()).ok_or(overflow)?)
      .ok_or(overflow)?;
    let pagemap_off = checked_align_up(links_end, pm_align).ok_or(overflow)?;
    let end = pagemap_off
      .checked_add(total.checked_mul(pm_size).ok_or(overflow)?)
      .ok_or(overflow)?;
    let reserved = bytes_to_granules_ceil(end, page_shift).ok_or(overflow)?;
    if reserved as usize >= total {
      return Err(InitError::CapacityTooSmall);
    }
    Ok(Self {
      dir_len,
      dir_bytes_each,
      directories,
      links_off,
      pagemap_off,
      metadata_reserved_bytes: granules_to_bytes(reserved, page_shift).ok_or(overflow)?,
      num_data_granules: (total as u32) - reserved,
    })
  }

  #[inline]
  pub(crate) fn directory_offset(&self, index: usize) -> Option<usize> {
    if index >= self.directories {
      return None;
    }
    self.dir_bytes_each.checked_mul(index)
  }

  #[inline]
  pub(crate) fn num_data_granules(&self) -> u32 {
    self.num_data_granules
  }

  #[cfg(test)]
  pub(crate) fn table_offsets(&self) -> (usize, usize, usize, usize, usize) {
    (
      self.dir_len,
      self.dir_bytes_each,
      self.links_off,
      self.pagemap_off,
      self.metadata_reserved_bytes,
    )
  }
}

/// Resolves a 64-byte descriptor slot from an atomic descriptor directory without holding
/// `pool.lock`, synchronizing with the directory publication store via `Acquire`.
///
/// # Safety
/// `directory` must be a valid initialized atomic descriptor directory for a region with
/// `page_shift >= 6`, and `id` must refer to a descriptor whose directory slot was published via
/// `Release` before this lookup.
#[inline(always)]
pub(crate) unsafe fn lookup_dir_slot<T>(
  page_shift: u32,
  directory: NonNull<AtomicPtr<u8>>,
  id: u32,
) -> NonNull<T> {
  debug_assert!(page_shift >= 6);
  let shift = page_shift - 6;
  let mask = (1usize << shift) - 1;
  let dir_idx = (id >> shift) as usize;
  let slot_idx = (id as usize) & mask;
  // SAFETY: `dir_idx` was provisioned and published with `Release` before `id` became visible.
  unsafe {
    let base = (&*directory.as_ptr().add(dir_idx)).load(Ordering::Acquire);
    NonNull::new_unchecked(base.byte_add(slot_idx * SLOT_BYTES).cast::<T>())
  }
}

/// Shared granule span pool protected by the Level-2 `pool.lock`.
///
/// Every operational `PageMap` entry is accessed strictly through `&AtomicU64` so concurrent
/// lock-free foreign readers can load live ownership tags with `Ordering::Acquire`.
pub(crate) struct SyncGranuleSpanPool<const PAGE_SHIFT: u32> {
  root: NonNull<u8>,
  layout: SyncMetadataLayout,
  links: NonNull<SpanLink>,
  pages: NonNull<AtomicU64>,
  bins: RunIndex,
  free_count: u32,
  #[cfg(rarena_asan_poison)]
  poison: bool,
}

// SAFETY: Access to `SyncGranuleSpanPool` is serialized by `SyncLock<PoolState>`, and `root`
// remains valid for the lifetime of the enclosing `SyncCell`.
unsafe impl<const PAGE_SHIFT: u32> Send for SyncGranuleSpanPool<PAGE_SHIFT> {}

impl<const PAGE_SHIFT: u32> SyncGranuleSpanPool<PAGE_SHIFT> {
  /// # Safety
  /// `root` must point to a granule-aligned, non-wrapping region matching `layout` and
  /// `PAGE_SHIFT` whose metadata prefix `[0..metadata_reserved_bytes)` was just zeroed.
  pub(crate) unsafe fn new(
    root: NonNull<u8>,
    layout: SyncMetadataLayout,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Self {
    // SAFETY: Checked prefix offsets lie strictly inside the aligned zeroed prefix.
    let (links, pages) = unsafe {
      let links = root.byte_add(layout.links_off).cast::<SpanLink>();
      links
        .as_ptr()
        .write_bytes(0xff, layout.num_data_granules as usize);
      let pages = root.byte_add(layout.pagemap_off).cast::<AtomicU64>();
      #[cfg(all(loom, test))]
      {
        for g in 0..(layout.num_data_granules as usize) {
          ptr::write(pages.as_ptr().add(g), AtomicU64::new(0));
        }
        for d in 0..layout.directories {
          if let Some(dir_off) = layout.directory_offset(d) {
            let dir = root.byte_add(dir_off).cast::<AtomicPtr<u8>>();
            for i in 0..layout.dir_len {
              ptr::write(dir.as_ptr().add(i), AtomicPtr::new(ptr::null_mut()));
            }
          }
        }
      }
      (links, pages)
    };
    let mut pool = Self {
      root,
      layout,
      links,
      pages,
      bins: RunIndex::EMPTY,
      free_count: 0,
      #[cfg(rarena_asan_poison)]
      poison,
    };
    pool.insert_run(0, layout.num_data_granules);
    #[cfg(rarena_asan_poison)]
    if poison && let Some(span) = pool.span(0, layout.num_data_granules) {
      // SAFETY: All data granules start free in this exclusively owned region.
      unsafe { invalidate(pool.ptr_at(span.offset), span.bytes) };
    }
    pool
  }

  /// Drops Loom-tracked atomic objects in operational `PageMap` and directory entries during
  /// clean last-owner destruction.
  ///
  /// # Safety
  /// Must be called at most once during exclusive last-owner teardown when no live allocations
  /// or concurrent readers remain.
  #[cfg(all(loom, test))]
  pub(crate) unsafe fn drop_loom_atomics(&mut self) {
    // SAFETY: Every operational entry was initialized via `ptr::write` in `Self::new`.
    unsafe {
      for g in 0..(self.layout.num_data_granules as usize) {
        ptr::drop_in_place(self.pages.as_ptr().add(g));
      }
      for d in 0..self.layout.directories {
        if let Some(dir_off) = self.layout.directory_offset(d) {
          let dir = self.root.byte_add(dir_off).cast::<AtomicPtr<u8>>();
          for i in 0..self.layout.dir_len {
            ptr::drop_in_place(dir.as_ptr().add(i));
          }
        }
      }
    }
  }

  #[inline]
  pub(crate) fn layout(&self) -> SyncMetadataLayout {
    self.layout
  }

  #[inline]
  pub(crate) fn pagemap_ptr(&self) -> NonNull<AtomicU64> {
    self.pages
  }

  #[inline]
  pub(crate) fn directory_ptr(&self, index: usize) -> Option<NonNull<AtomicPtr<u8>>> {
    let off = self.layout.directory_offset(index)?;
    // SAFETY: Checked directory offset lies within the aligned prefix.
    Some(unsafe { self.root.byte_add(off).cast::<AtomicPtr<u8>>() })
  }

  #[inline]
  pub(crate) fn metadata_reserved_bytes(&self) -> usize {
    self.layout.metadata_reserved_bytes
  }

  #[inline]
  pub(crate) fn num_data_granules(&self) -> u32 {
    self.layout.num_data_granules
  }

  #[inline]
  pub(crate) fn free_granule_count(&self) -> u32 {
    self.free_count
  }

  #[inline]
  pub(crate) fn root_addr(&self) -> usize {
    self.root.addr().get()
  }

  /// # Safety
  /// `off` must lie within the usable window `[0..usable_len]`.
  #[inline]
  pub(crate) unsafe fn ptr_at(&self, off: usize) -> NonNull<u8> {
    // SAFETY: Caller supplies an in-bounds offset from this live region root.
    unsafe { self.root.byte_add(off) }
  }

  #[inline]
  fn data_range(&self, start: u32, count: u32) -> Option<(usize, usize)> {
    granule_range_bytes(
      start,
      count,
      PAGE_SHIFT,
      self
        .root_addr()
        .checked_add(self.metadata_reserved_bytes())?,
      granules_to_bytes(self.num_data_granules(), PAGE_SHIFT)?,
    )
  }

  #[inline]
  pub(crate) fn span(&self, start: u32, count: u32) -> Option<Span> {
    let (begin, end) = self.data_range(start, count)?;
    Some(Span {
      start,
      count,
      offset: self.metadata_reserved_bytes().checked_add(begin)?,
      bytes: end - begin,
    })
  }

  #[inline]
  fn page_atomic(&self, g: u32) -> Option<&AtomicU64> {
    if g >= self.num_data_granules() {
      return None;
    }
    // SAFETY: `g < num_data_granules` indexes an initialized operational `AtomicU64`.
    Some(unsafe { &*self.pages.as_ptr().add(g as usize) })
  }

  #[inline]
  fn page_relaxed(&self, g: u32) -> AtomicPageMapEntry {
    match self.page_atomic(g) {
      Some(slot) => AtomicPageMapEntry(slot.load(Ordering::Relaxed)),
      None => AtomicPageMapEntry::UNASSIGNED,
    }
  }

  #[inline]
  pub(crate) fn store_page(&self, g: u32, value: AtomicPageMapEntry, order: Ordering) {
    if let Some(slot) = self.page_atomic(g) {
      slot.store(value.0, order);
    }
  }

  #[inline]
  fn link(&self, g: u32) -> SpanLink {
    if g >= self.num_data_granules() {
      return SpanLink::EMPTY;
    }
    // SAFETY: `pool.lock` serializes all `SpanLink` accesses within `0..num_data_granules`.
    unsafe { self.links.as_ptr().add(g as usize).read() }
  }

  #[inline]
  fn set_link(&mut self, g: u32, link: SpanLink) {
    if g < self.num_data_granules() {
      // SAFETY: `pool.lock` serializes all `SpanLink` accesses within `0..num_data_granules`.
      unsafe { self.links.as_ptr().add(g as usize).write(link) }
    }
  }

  fn insert_run(&mut self, start: u32, len: u32) {
    let entry = AtomicPageMapEntry::free(len);
    self.store_page(start, entry, Ordering::Relaxed);
    if len > 1 {
      self.store_page(start + len - 1, entry, Ordering::Relaxed);
    }
    let bin = map_granule_insert(len);
    let head = self.bins.head(bin);
    self.set_link(
      start,
      SpanLink {
        prev: LINK_NONE,
        next: head,
      },
    );
    if head != LINK_NONE {
      self.set_link(
        head,
        SpanLink {
          prev: start,
          ..self.link(head)
        },
      );
    }
    self.bins.set_head(bin, start);
    self.free_count += len;
  }

  fn unlink_run(&mut self, start: u32, len: u32) {
    let bin = map_granule_insert(len);
    let SpanLink { prev, next } = self.link(start);
    if prev != LINK_NONE {
      self.set_link(
        prev,
        SpanLink {
          next,
          ..self.link(prev)
        },
      );
    } else {
      self.bins.set_head(bin, next);
    }
    if next != LINK_NONE {
      self.set_link(
        next,
        SpanLink {
          prev,
          ..self.link(next)
        },
      );
    }
    self.set_link(start, SpanLink::EMPTY);
    self.store_page(start, AtomicPageMapEntry::UNASSIGNED, Ordering::Relaxed);
    if len > 1 {
      self.store_page(
        start + len - 1,
        AtomicPageMapEntry::UNASSIGNED,
        Ordering::Relaxed,
      );
    }
    self.free_count -= len;
  }

  fn find_span(&self, req: u32) -> Option<(u32, u32)> {
    if !(1..=MAX_GRANULES).contains(&req) {
      return None;
    }
    if req <= 15 {
      let mask = self.bins.small_bitmap & (!0u16 << (req - 1));
      if mask != 0 {
        let i = mask.trailing_zeros();
        return Some((self.bins.head(GranuleBin::Small(i as usize)), i + 1));
      }
      let start = self.bins.first_large(0, 0)?;
      return Some((start, self.page_relaxed(start).free_len()?));
    }

    if let Some((fl, sl)) = map_granule_search(req)
      && let Some(start) = self.bins.first_large(fl, sl)
    {
      return Some((start, self.page_relaxed(start).free_len()?));
    }

    let mut cur = self.bins.head(map_granule_insert(req));
    for _ in 0..PARTIAL_BIN_SCAN_LIMIT {
      if cur == LINK_NONE {
        break;
      }
      let len = self.page_relaxed(cur).free_len()?;
      if len >= req {
        return Some((cur, len));
      }
      cur = self.link(cur).next;
    }
    None
  }

  /// Unlinks an aligned run of `req` granules, leaving its `PageMap` entries `Unassigned` until
  /// the caller commits and publishes ownership via `publish_span_tag`.
  pub(crate) fn alloc_untagged_aligned(&mut self, req: u32, align: usize) -> Option<Span> {
    if !(1..=MAX_GRANULES).contains(&req) || !align.is_power_of_two() {
      return None;
    }
    let align_g = u32::try_from((align >> PAGE_SHIFT).max(1)).ok()?;
    let total = req.checked_add(align_g - 1)?;
    if total > MAX_GRANULES {
      return None;
    }
    granules_to_bytes(req, PAGE_SHIFT)?;
    let (start, found) = self.find_span(total)?;
    let (rel_start, _) = self.data_range(start, found)?;
    let base = self
      .root_addr()
      .checked_add(self.metadata_reserved_bytes())?;
    let pad = abs_align_pad(base, rel_start, align)?;
    let prefix = u32::try_from(pad >> PAGE_SHIFT).ok()?;
    let aligned = start.checked_add(prefix)?;
    let end = aligned.checked_add(req)?;
    let found_end = start.checked_add(found)?;
    if end > found_end {
      return None;
    }
    let span = self.span(aligned, req)?;

    self.unlink_run(start, found);
    if prefix != 0 {
      self.insert_run(start, prefix);
    }
    if end < found_end {
      self.insert_run(end, found_end - end);
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: `[span.offset .. +span.bytes)` is now exclusively detached for the caller.
      unsafe { restore(self.ptr_at(span.offset), span.bytes) };
    }
    Some(span)
  }

  /// Publishes live ownership tags with `Ordering::Release` after descriptor commit.
  pub(crate) fn publish_span_tag(&self, span: Span, mode: SyncTagMode) {
    let entry = mode.entry();
    match mode {
      SyncTagMode::SmallSlab { .. } => {
        self.store_page(span.start, entry, Ordering::Release);
      }
      SyncTagMode::TlsfSpan { .. } | SyncTagMode::BumpEpoch { .. } => {
        let end = span.start + span.count;
        for g in span.start..end {
          self.store_page(g, entry, Ordering::Release);
        }
      }
    }
  }

  fn free_successor(&self, start: u32) -> Option<(u32, u32)> {
    let len = self.page_relaxed(start).free_len()?;
    let end = start.checked_add(len)?;
    (end <= self.num_data_granules() && self.page_relaxed(end - 1).free_len() == Some(len))
      .then_some((len, end))
  }

  /// Coalesces and re-inserts a relinquished run of granules whose `PageMap` endpoints are clear.
  pub(crate) fn free_granules(&mut self, start: u32, count: u32) {
    let Some(end) = start.checked_add(count) else {
      return;
    };
    if count == 0 || end > self.num_data_granules() {
      return;
    }
    #[cfg(rarena_asan_poison)]
    if self.poison
      && let Some(span) = self.span(start, count)
    {
      // SAFETY: Relinquished granules return to the free run pool.
      unsafe { invalidate(self.ptr_at(span.offset), span.bytes) };
    }
    let mut merged = start;
    let mut len = count;
    if start != 0
      && let Some(prev) = self.page_relaxed(start - 1).free_len()
      && prev <= start
      && self.page_relaxed(start - prev).free_len() == Some(prev)
    {
      merged = start - prev;
      self.unlink_run(merged, prev);
      len += prev;
    }
    if let Some((next, _)) = self.free_successor(end) {
      self.unlink_run(end, next);
      len += next;
    }
    if merged != start {
      self.store_page(start, AtomicPageMapEntry::UNASSIGNED, Ordering::Relaxed);
    }
    if merged + len != end {
      self.store_page(end - 1, AtomicPageMapEntry::UNASSIGNED, Ordering::Relaxed);
    }
    self.insert_run(merged, len);
  }

  /// Clears all `PageMap` entries across `[start..start+count)` and returns the span to the pool.
  pub(crate) fn release_span(&mut self, start: u32, count: u32) {
    if let Some(end) = start.checked_add(count)
      && end <= self.num_data_granules()
    {
      for g in start..end {
        self.store_page(g, AtomicPageMapEntry::UNASSIGNED, Ordering::Relaxed);
      }
      self.free_granules(start, count);
    }
  }

  /// Allocates a direct `HugeSpan` under `pool.lock` and publishes its boundary entries.
  pub(crate) fn alloc_huge(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let req_g = bytes_to_granules_ceil(layout.size(), PAGE_SHIFT).ok_or(AllocError)?;
    let span = self
      .alloc_untagged_aligned(req_g, layout.align())
      .ok_or(AllocError)?;
    self.store_page(
      span.start,
      AtomicPageMapEntry::huge(req_g),
      Ordering::Release,
    );
    if req_g > 1 {
      self.store_page(
        span.start + req_g - 1,
        AtomicPageMapEntry::HUGE_TAIL,
        Ordering::Release,
      );
    }
    // SAFETY: Detached span lies inside the region window and is unpoisoned.
    let ptr = unsafe { self.ptr_at(span.offset) };
    if zeroed {
      // SAFETY: Exclusive ownership of the newly allocated span belongs to the caller.
      unsafe { ptr.as_ptr().write_bytes(0, span.bytes) };
    }
    Ok(NonNull::slice_from_raw_parts(ptr, span.bytes))
  }

  /// Releases a `HugeSpan` after the caller has performed any optional `zero_on_free` scrub
  /// outside `pool.lock`.
  pub(crate) fn deallocate_huge_after_scrub(&mut self, start: u32, count: u32) {
    self.store_page(start, AtomicPageMapEntry::UNASSIGNED, Ordering::Relaxed);
    if count > 1 {
      self.store_page(
        start + count - 1,
        AtomicPageMapEntry::UNASSIGNED,
        Ordering::Relaxed,
      );
    }
    self.free_granules(start, count);
  }

  /// Shrinks a live `HugeSpan` from `old_g` down to `new_g` after optional tail scrubbing outside
  /// `pool.lock`.
  pub(crate) fn shrink_huge_after_scrub(
    &mut self,
    start: u32,
    old_g: u32,
    new_g: u32,
  ) -> Option<NonNull<[u8]>> {
    if new_g == 0 || new_g >= old_g {
      return None;
    }
    let span = self.span(start, new_g)?;
    // Publish retained boundaries before freeing the tail so backward coalescing never merges it.
    self.store_page(start, AtomicPageMapEntry::huge(new_g), Ordering::Release);
    if new_g > 1 {
      self.store_page(
        start + new_g - 1,
        AtomicPageMapEntry::HUGE_TAIL,
        Ordering::Release,
      );
    }
    self.free_granules(start + new_g, old_g - new_g);
    // SAFETY: Retained `[start .. start + new_g)` remains exclusively live.
    let ptr = unsafe { self.ptr_at(span.offset) };
    Some(NonNull::slice_from_raw_parts(ptr, span.bytes))
  }

  /// Attempts in-place `HugeSpan` same-granule-count resize or successor growth (Paths 1 & 3).
  ///
  /// Returns `Some((block, old_bytes))` on success, or `None` when relocation is needed.
  ///
  /// # Safety
  /// `start` identifies an exclusively owned live `HugeSpan` fitting `old`, and `new` satisfies
  /// the resize contract.
  pub(crate) unsafe fn grow_or_same_huge_in_place(
    &mut self,
    start: u32,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<(NonNull<[u8]>, usize)> {
    let old_g = self.page_relaxed(start).huge_len()?;
    let span = self.span(start, old_g)?;
    // SAFETY: `span` validated the live start offset.
    let source = unsafe { self.ptr_at(span.offset) };
    if source.addr().get() & (new.align() - 1) != 0 {
      return None;
    }
    let new_g = bytes_to_granules_ceil(new.size(), PAGE_SHIFT)?;
    if new_g == old_g {
      if grow_zeroed {
        // SAFETY: Caller owns `[old.size() .. span.bytes)` exclusively.
        unsafe {
          source
            .byte_add(old.size())
            .as_ptr()
            .write_bytes(0, span.bytes - old.size());
        }
      }
      return Some((
        NonNull::slice_from_raw_parts(source, span.bytes),
        span.bytes,
      ));
    }
    if new_g < old_g {
      return None;
    }
    let need = new_g - old_g;
    let succ = start.checked_add(old_g)?;
    if succ >= self.num_data_granules() {
      return None;
    }
    let (avail, _) = self.free_successor(succ)?;
    if avail < need {
      return None;
    }
    let (rel_start, rel_end) = self.data_range(start, new_g)?;
    let bytes = rel_end - rel_start;
    let end = start + new_g;
    self.unlink_run(succ, avail);
    self.store_page(start, AtomicPageMapEntry::huge(new_g), Ordering::Release);
    if succ < end - 1 {
      self.store_page(succ, AtomicPageMapEntry::HUGE_INTERIOR, Ordering::Relaxed);
    }
    self.store_page(end - 1, AtomicPageMapEntry::HUGE_TAIL, Ordering::Release);
    if avail > need {
      self.insert_run(end, avail - need);
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: `[span.bytes .. bytes)` is the newly claimed successor run.
      unsafe { restore(source.byte_add(span.bytes), bytes - span.bytes) };
    }
    if grow_zeroed {
      // SAFETY: Caller owns `[old.size() .. bytes)` exclusively.
      unsafe {
        source
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, bytes - old.size());
      }
    }
    Some((NonNull::slice_from_raw_parts(source, bytes), span.bytes))
  }

  fn runs_from(&self, head: u32) -> impl Iterator<Item = (u32, u32)> + '_ {
    let mut cur = head;
    core::iter::from_fn(move || {
      if cur == LINK_NONE {
        return None;
      }
      let start = cur;
      let len = self.page_relaxed(start).free_len()?;
      cur = self.link(start).next;
      Some((start, len))
    })
  }

  #[cfg(feature = "std")]
  pub(crate) fn free_runs(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
    self
      .bins
      .small_heads
      .iter()
      .chain(self.bins.large_heads.iter().flatten())
      .flat_map(|&head| self.runs_from(head))
  }

  pub(crate) fn largest_free_span_granules(&self) -> u32 {
    if self.bins.fl_bitmap == 0 {
      return u16::BITS - self.bins.small_bitmap.leading_zeros();
    }
    let fl = (u32::BITS - 1 - self.bins.fl_bitmap.leading_zeros()) as usize;
    let Some(&bits) = self.bins.sl_bitmap.get(fl) else {
      return 0;
    };
    if bits == 0 {
      return 0;
    }
    let sl = (u8::BITS - 1 - bits.leading_zeros()) as usize;
    self
      .runs_from(self.bins.head(GranuleBin::Large(fl, sl)))
      .map(|(_, len)| len)
      .max()
      .unwrap_or(0)
  }
}

/// Detached descriptor reservation private to one `pool.lock` transaction.
pub(crate) struct SyncReservation<T> {
  pub(crate) id: u32,
  slot: NonNull<T>,
  fresh_meta: Option<(usize, u32)>,
}

/// Atomic-directory descriptor pool protected by `pool.lock` for allocation/retirement while
/// supporting lock-free `Acquire` slot resolution via `directory`.
pub(crate) struct SyncDescriptorPool<T> {
  directory: NonNull<AtomicPtr<u8>>,
  dir_len: usize,
  slots_shift: u32,
  max_ids: u32,
  bump_next: u32,
  bump_cap: u32,
  free_head: u32,
  active_meta_granules: u32,
  marker: PhantomData<T>,
}

// SAFETY: Mutations are serialized by `pool.lock`, `directory` lives in the stable `Region`, and
// pooled descriptors contain only region-derived raw pointers and integer/atomic metadata whose
// accesses are synchronized by locks or atomics.
unsafe impl<T> Send for SyncDescriptorPool<T> {}

impl<T> SyncDescriptorPool<T> {
  /// # Safety
  /// The caller exclusively assigns `directory` in `pool` to this descriptor pool and keeps the
  /// underlying region alive for the lifetime of this pool.
  pub(crate) unsafe fn new<const PAGE_SHIFT: u32>(
    pool: &SyncGranuleSpanPool<PAGE_SHIFT>,
    directory: usize,
  ) -> Result<Self, InitError> {
    #[cfg(not(all(loom, test)))]
    const {
      assert!(size_of::<T>() == SLOT_BYTES && align_of::<T>() == SLOT_BYTES);
    }
    let dir_ptr = pool
      .directory_ptr(directory)
      .ok_or(InitError::InvalidOptions)?;
    let slots = metas_per_granule(PAGE_SHIFT);
    let dir_len = pool.layout().dir_len;
    let capacity = dir_len
      .checked_mul(slots)
      .ok_or(InitError::ExceedsMaxGranules)?;
    Ok(Self {
      directory: dir_ptr,
      dir_len,
      slots_shift: slots.trailing_zeros(),
      max_ids: capacity.min(SYNC_MAX_DESC_IDS as usize) as u32,
      bump_next: 0,
      bump_cap: 0,
      free_head: DESC_NONE,
      active_meta_granules: 0,
      marker: PhantomData,
    })
  }

  #[inline]
  pub(crate) fn directory(&self) -> NonNull<AtomicPtr<u8>> {
    self.directory
  }

  #[inline]
  pub(crate) fn active_meta_granules(&self) -> u32 {
    self.active_meta_granules
  }

  /// # Safety
  /// `id` must belong to a provisioned directory entry under `pool.lock`.
  #[inline]
  unsafe fn slot(&self, id: u32) -> NonNull<T> {
    let dir = (id >> self.slots_shift) as usize;
    let index = (id as usize) & ((1usize << self.slots_shift) - 1);
    // SAFETY: Provisioned entries store root-derived aligned granule pointers.
    unsafe {
      let base = (&*self.directory.as_ptr().add(dir)).load(Ordering::Relaxed);
      NonNull::new_unchecked(base.byte_add(index * SLOT_BYTES).cast::<T>())
    }
  }

  pub(crate) fn reserve_id<const PAGE_SHIFT: u32>(
    &mut self,
    pool: &mut SyncGranuleSpanPool<PAGE_SHIFT>,
  ) -> Result<SyncReservation<T>, AllocError> {
    if self.free_head != DESC_NONE {
      let id = self.free_head;
      // SAFETY: Recycled slot is provisioned and begins with an initialized `u32` free link.
      let slot = unsafe { self.slot(id) };
      // SAFETY: Only the initialized first `u32` link word is read from the detached `FreeLink`.
      self.free_head = unsafe { slot.cast::<u32>().as_ptr().read() };
      return Ok(SyncReservation {
        id,
        slot,
        fresh_meta: None,
      });
    }

    let mut fresh_meta = None;
    if self.bump_next == self.bump_cap {
      let dir = (self.bump_cap >> self.slots_shift) as usize;
      if dir >= self.dir_len || self.bump_cap >= self.max_ids {
        return Err(AllocError);
      }
      let meta = pool
        .alloc_untagged_aligned(1, granule_size(PAGE_SHIFT))
        .ok_or(AllocError)?;
      pool.store_page(
        meta.start,
        AtomicPageMapEntry::INTERNAL_META,
        Ordering::Release,
      );
      // SAFETY: `dir < self.dir_len` and `meta.offset` lies in the live region window.
      unsafe {
        (&*self.directory.as_ptr().add(dir))
          .store(pool.ptr_at(meta.offset).as_ptr(), Ordering::Release);
      }
      self.bump_cap += (1usize << self.slots_shift) as u32;
      self.active_meta_granules += 1;
      fresh_meta = Some((dir, meta.start));
    }
    let id = self.bump_next;
    self.bump_next += 1;
    // SAFETY: `id < bump_cap` indexes a provisioned directory entry.
    let slot = unsafe { self.slot(id) };
    Ok(SyncReservation {
      id,
      slot,
      fresh_meta,
    })
  }

  fn restore_link(&mut self, id: u32, slot: NonNull<T>) {
    // SAFETY: Detached or retired slot is exclusively owned under `pool.lock`.
    unsafe { slot.cast::<u32>().as_ptr().write(self.free_head) };
    self.free_head = id;
  }

  /// # Safety
  /// `reservation` is the sole outstanding reservation and any acquired data span has been freed.
  pub(crate) unsafe fn rollback_id<const PAGE_SHIFT: u32>(
    &mut self,
    pool: &mut SyncGranuleSpanPool<PAGE_SHIFT>,
    reservation: SyncReservation<T>,
  ) {
    if let Some((dir, g)) = reservation.fresh_meta {
      // SAFETY: No reader observed any descriptor ID from this uncommitted directory entry.
      unsafe {
        (&*self.directory.as_ptr().add(dir)).store(ptr::null_mut(), Ordering::Relaxed);
      }
      self.bump_next -= 1;
      self.bump_cap -= (1usize << self.slots_shift) as u32;
      self.active_meta_granules -= 1;
      pool.store_page(g, AtomicPageMapEntry::UNASSIGNED, Ordering::Relaxed);
      pool.free_granules(g, 1);
    } else {
      self.restore_link(reservation.id, reservation.slot);
    }
  }

  /// Executes the 5-phase atomic acquisition transaction:
  /// 1. Reserve descriptor ID (no `Live` write yet).
  /// 2. Acquire untagged data span and run pre-commit validation.
  /// 3. Roll back cleanly on any failure (zero `Live` writes).
  /// 4. Perform the single complete `ptr::write` into `Live`, then publish `PageMap` with `Release`.
  pub(crate) fn acquire<const PAGE_SHIFT: u32, V>(
    &mut self,
    pool: &mut SyncGranuleSpanPool<PAGE_SHIFT>,
    count: u32,
    align: usize,
    tag: impl FnOnce(u32) -> SyncTagMode,
    validate: impl FnOnce(Span) -> Result<V, AllocError>,
    construct: impl FnOnce(Span, &V) -> T,
  ) -> Result<(u32, Span, V), AllocError> {
    let reserved = self.reserve_id(pool)?;
    let Some(span) = pool.alloc_untagged_aligned(count, align) else {
      // SAFETY: No data span was acquired.
      unsafe { self.rollback_id(pool, reserved) };
      return Err(AllocError);
    };
    let Ok(value) = validate(span) else {
      pool.free_granules(span.start, span.count);
      // SAFETY: The untagged data span was returned above.
      unsafe { self.rollback_id(pool, reserved) };
      return Err(AllocError);
    };
    let id = reserved.id;
    let desc = construct(span, &value);
    // SAFETY: Exclusive reservation transitions cleanly from `Fresh`/`FreeLink` into `Live`
    // via a single complete write before any `PageMap` entry publishes `id`.
    unsafe { ptr::write(reserved.slot.as_ptr(), desc) };
    pool.publish_span_tag(span, tag(id));
    Ok((id, span, value))
  }

  /// Retires a quiescent descriptor back to the LIFO free list under `pool.lock`.
  ///
  /// # Safety
  /// All `PageMap` entries and shard references to `id` have been cleared, and no concurrent
  /// thread can access this slot again.
  pub(crate) unsafe fn retire_id(&mut self, id: u32) {
    // SAFETY: `id` refers to a quiescent `Live` slot owned exclusively under `pool.lock`.
    let slot = unsafe { self.slot(id) };
    // SAFETY: Quiescence guarantees zero remaining references; dropping retires any tracked
    // internal fields (such as Loom atomic state) before writing the `FreeLink`.
    unsafe { ptr::drop_in_place(slot.as_ptr()) };
    self.restore_link(id, slot);
  }
}
