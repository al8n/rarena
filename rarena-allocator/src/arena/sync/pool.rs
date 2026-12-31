//! Atomic 64-bit `PageMap`, shared `SyncGranulePool`, and atomic descriptor pools.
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
pub use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering, fence};
#[cfg(all(loom, test))]
pub use loom::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering, fence};

#[cfg(rarena_asan_poison)]
use super::super::granule::{invalidate, restore};
use super::super::{
  config::Config,
  error::InitError,
  granule::{
    DESC_NONE, GranuleBin, LINK_NONE, PARTIAL_BIN_SCAN_LIMIT, RunIndex, SLOT_BYTES, Span, SpanLink,
    has_exact_bin, map_granule_insert, map_granule_search,
  },
  math::{
    MAX_GRANULES, bytes_to_granules_ceil, checked_align_up, descriptor_granules,
    granule_range_bytes, granule_size, granules_to_bytes, is_valid_page_shift,
    meta_granules_for_descriptors, metas_per_granule, place_in_run,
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
  #[cfg(test)]
  dir_len: usize,
  dir_bytes_each: usize,
  directories: usize,
  links_off: usize,
  pub(crate) pagemap_off: usize,
  slab_map_off: Option<usize>,
  pub(crate) metadata_bytes: usize,
  num_data_granules: u32,
  /// The data granules that hold the descriptors of each engine.
  descriptor_granules: u32,
}

impl SyncMetadataLayout {
  pub(crate) fn new(
    page_shift: u32,
    usable_len: usize,
    directories: usize,
    slab: bool,
  ) -> Result<Self, InitError> {
    Self::tables(
      page_shift,
      usable_len,
      directories,
      size_of::<AtomicPtr<u8>>(),
      size_of::<AtomicU64>(),
      align_of::<AtomicU64>(),
      slab,
    )
  }

  /// Computes layout using explicit pointer and atomic page-map entry sizes/alignments.
  #[cfg(all(test, not(loom)))]
  pub(crate) fn with_atomics(
    page_shift: u32,
    usable_len: usize,
    directories: usize,
    ptr_size: usize,
    pm_size: usize,
    pm_align: usize,
  ) -> Result<Self, InitError> {
    Self::tables(
      page_shift,
      usable_len,
      directories,
      ptr_size,
      pm_size,
      pm_align,
      false,
    )
  }

  fn tables(
    page_shift: u32,
    usable_len: usize,
    directories: usize,
    ptr_size: usize,
    pm_size: usize,
    pm_align: usize,
    slab: bool,
  ) -> Result<Self, InitError> {
    // Every configuration has a valid shift and one to three engines.
    if !is_valid_page_shift(page_shift) || !(1..=3).contains(&directories) {
      return Err(InitError::CapacityTooSmall);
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
    let (slab_map_off, end) = if slab {
      let off = checked_align_up(end, align_of::<AtomicPtr<u8>>()).ok_or(overflow)?;
      let bytes = total.checked_mul(ptr_size).ok_or(overflow)?;
      (Some(off), off.checked_add(bytes).ok_or(overflow)?)
    } else {
      (None, end)
    };
    let reserved = bytes_to_granules_ceil(end, page_shift).ok_or(overflow)?;
    if reserved as usize >= total {
      return Err(InitError::CapacityTooSmall);
    }
    let num_data_granules = (total as u32) - reserved;
    let descriptor_granules =
      descriptor_granules(num_data_granules, directories as u32, page_shift).ok_or(overflow)?;
    Ok(Self {
      #[cfg(test)]
      dir_len,
      dir_bytes_each,
      directories,
      links_off,
      pagemap_off,
      slab_map_off,
      metadata_bytes: granules_to_bytes(reserved, page_shift).ok_or(overflow)?,
      num_data_granules,
      descriptor_granules,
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

  /// The data granules that are left when every engine has its descriptors.
  #[inline]
  pub(crate) fn num_span_granules(&self) -> u32 {
    self
      .num_data_granules
      .saturating_sub(self.descriptor_granules * self.directories as u32)
  }

  #[cfg(all(test, not(loom)))]
  pub(crate) fn table_offsets(&self) -> (usize, usize, usize, usize, usize) {
    (
      self.dir_len,
      self.dir_bytes_each,
      self.links_off,
      self.pagemap_off,
      self.metadata_bytes,
    )
  }
}

/// Resolves a 64-byte descriptor slot from a descriptor directory without holding `pool.lock`.
///
/// Nothing changes a directory after the constructor of the arena, so it needs no synchronization of
/// its own.
///
/// # Safety
/// `directory` must be the descriptor directory of a live region with `page_shift >= 6`, and `id`
/// must be one of its descriptors.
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
  // SAFETY: Every descriptor lies in a granule that the constructor has written into the directory.
  unsafe {
    let base = (&*directory.as_ptr().add(dir_idx)).load(Ordering::Relaxed);
    NonNull::new_unchecked(base.byte_add(slot_idx * SLOT_BYTES).cast::<T>())
  }
}

/// Shared granule span pool protected by the Level-2 `pool.lock`.
///
/// Every operational `PageMap` entry is accessed strictly through `&AtomicU64` so concurrent
/// lock-free foreign readers can load live ownership tags with `Ordering::Acquire`.
pub(crate) struct SyncGranulePool<C> {
  root: NonNull<u8>,
  layout: SyncMetadataLayout,
  links: NonNull<SpanLink>,
  pages: NonNull<AtomicU64>,
  bins: RunIndex,
  free_count: u32,
  /// The threads that make their last attempt. While there is one, a search looks at all runs of a bin,
  /// and not only at the first ones, and for a larger alignment at every run that could begin in the
  /// right place.
  pub(crate) whole_bins: u32,
  #[cfg(rarena_asan_poison)]
  poison: bool,
  _config: PhantomData<C>,
}

// SAFETY: Access to `SyncGranulePool` is serialized by `SyncLock<PoolState>`, and `root`
// remains valid for the lifetime of the enclosing `SyncCell`.
unsafe impl<C> Send for SyncGranulePool<C> {}

impl<C: Config> SyncGranulePool<C> {
  /// # Safety
  /// `root` must point to a granule-aligned, non-wrapping region matching `layout` and the granules
  /// of `C` whose metadata prefix `[0..metadata_bytes)` was just zeroed.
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
          if let Some(off) = layout.slab_map_off {
            let map = root.byte_add(off).cast::<AtomicPtr<u8>>();
            map.add(g).write(AtomicPtr::new(ptr::null_mut()));
          }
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
      whole_bins: 0,
      #[cfg(rarena_asan_poison)]
      poison,
      _config: PhantomData,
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
        if let Some(map) = self.slab_map_ptr() {
          ptr::drop_in_place(map.as_ptr().add(g));
        }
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

  /// The map of the granules, if the arena has slab pages.
  #[inline]
  pub(crate) fn slab_map_ptr(&self) -> Option<NonNull<AtomicPtr<u8>>> {
    // SAFETY: The offset is that of an aligned table in the prefix.
    self
      .layout
      .slab_map_off
      .map(|off| unsafe { self.root.byte_add(off).cast() })
  }

  #[inline]
  pub(crate) fn directory_ptr(&self, index: usize) -> Option<NonNull<AtomicPtr<u8>>> {
    let off = self.layout.directory_offset(index)?;
    // SAFETY: Checked directory offset lies within the aligned prefix.
    Some(unsafe { self.root.byte_add(off).cast::<AtomicPtr<u8>>() })
  }

  #[inline]
  pub(crate) fn metadata_bytes(&self) -> usize {
    self.layout.metadata_bytes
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
      C::GRANULE_SHIFT,
      self.root_addr().checked_add(self.metadata_bytes())?,
      granules_to_bytes(self.num_data_granules(), C::GRANULE_SHIFT)?,
    )
  }

  #[inline]
  pub(crate) fn span(&self, start: u32, count: u32) -> Option<Span> {
    let (begin, end) = self.data_range(start, count)?;
    Some(Span {
      start,
      count,
      offset: self.metadata_bytes().checked_add(begin)?,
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
  pub(crate) fn store_page_relaxed(&self, g: u32, value: AtomicPageMapEntry) {
    if let Some(slot) = self.page_atomic(g) {
      slot.store(value.0, Ordering::Relaxed);
    }
  }

  #[inline]
  pub(crate) fn store_page_release(&self, g: u32, value: AtomicPageMapEntry) {
    if let Some(slot) = self.page_atomic(g) {
      slot.store(value.0, Ordering::Release);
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
    self.store_page_relaxed(start, entry);
    if len > 1 {
      self.store_page_relaxed(start + len - 1, entry);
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
    self.store_page_relaxed(start, AtomicPageMapEntry::UNASSIGNED);
    if len > 1 {
      self.store_page_relaxed(start + len - 1, AtomicPageMapEntry::UNASSIGNED);
    }
    self.free_count -= len;
  }

  /// Whether a thread makes its last attempt for a block, and a search tries every run.
  #[inline]
  pub(crate) fn tries_every_run(&self) -> bool {
    self.whole_bins != 0
  }

  pub(crate) fn find_span(&self, req: u32) -> Option<(u32, u32)> {
    if !(1..=MAX_GRANULES).contains(&req) {
      return None;
    }
    if has_exact_bin(req) {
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

    let limit = if self.tries_every_run() {
      usize::MAX
    } else {
      PARTIAL_BIN_SCAN_LIMIT
    };
    let mut cur = self.bins.head(map_granule_insert(req));
    for _ in 0..limit {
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

  /// A free run that has `req` granules at this alignment.
  ///
  /// The quick search wants a run that has them wherever it begins. Only a thread that makes its last attempt tries
  /// the shorter ones as well. It finds a run whenever there is one.
  #[inline]
  fn find_aligned_span(&self, req: u32, align: usize) -> Option<(u32, u32)> {
    // The first granule that is aligned well enough can be the last one of so many.
    let candidates = (align >> C::GRANULE_SHIFT).max(1);
    let quick = u32::try_from(candidates)
      .ok()
      .and_then(|candidates| req.checked_add(candidates - 1))
      .and_then(|run| self.find_span(run));
    if quick.is_some() || candidates == 1 || !self.tries_every_run() {
      return quick;
    }
    self.try_every_run(req, align)
  }

  #[cold]
  #[inline(never)]
  fn try_every_run(&self, req: u32, align: usize) -> Option<(u32, u32)> {
    let base = self.root_addr().checked_add(self.metadata_bytes())?;
    self
      .bins
      .heads_from(req)
      .flat_map(|head| self.runs_from(head))
      .find(|&run| place_in_run(run, req, align, C::GRANULE_SHIFT, base).is_some())
  }

  /// Unlinks an aligned run of `req` granules, leaving its `PageMap` entries `Unassigned` until
  /// the caller commits and publishes ownership via `publish_span_tag`.
  pub(crate) fn alloc_untagged_aligned(&mut self, req: u32, align: usize) -> Option<Span> {
    // A full arena comes here for every block that it refuses.
    if req > self.free_count || req == 0 || !align.is_power_of_two() {
      return None;
    }
    granules_to_bytes(req, C::GRANULE_SHIFT)?;
    let (start, found) = self.find_aligned_span(req, align)?;
    let base = self.root_addr().checked_add(self.metadata_bytes())?;
    let aligned = place_in_run((start, found), req, align, C::GRANULE_SHIFT, base)?;
    let span = self.span(aligned, req)?;
    let (prefix, end, found_end) = (aligned - start, aligned + req, start + found);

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
        self.store_page_release(span.start, entry);
      }
      SyncTagMode::TlsfSpan { .. } | SyncTagMode::BumpEpoch { .. } => {
        let end = span.start + span.count;
        for g in span.start..end {
          self.store_page_release(g, entry);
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
      self.store_page_relaxed(start, AtomicPageMapEntry::UNASSIGNED);
    }
    if merged + len != end {
      self.store_page_relaxed(end - 1, AtomicPageMapEntry::UNASSIGNED);
    }
    self.insert_run(merged, len);
  }

  /// Clears all `PageMap` entries across `[start..start+count)` and returns the span to the pool.
  pub(crate) fn release_span(&mut self, start: u32, count: u32) {
    if let Some(end) = start.checked_add(count)
      && end <= self.num_data_granules()
    {
      for g in start..end {
        self.store_page_relaxed(g, AtomicPageMapEntry::UNASSIGNED);
      }
      self.free_granules(start, count);
    }
  }

  /// Allocates a direct `HugeSpan` under `pool.lock` and publishes its boundary entries.
  pub(crate) fn alloc_huge(&mut self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    let req_g = bytes_to_granules_ceil(layout.size(), C::GRANULE_SHIFT).ok_or(AllocError)?;
    let span = self
      .alloc_untagged_aligned(req_g, layout.align())
      .ok_or(AllocError)?;
    self.store_page_release(span.start, AtomicPageMapEntry::huge(req_g));
    if req_g > 1 {
      self.store_page_release(span.start + req_g - 1, AtomicPageMapEntry::HUGE_TAIL);
    }
    // SAFETY: Detached span lies inside the region window and is unpoisoned.
    let ptr = unsafe { self.ptr_at(span.offset) };
    Ok(NonNull::slice_from_raw_parts(ptr, span.bytes))
  }

  /// Releases a `HugeSpan` after the caller has performed any optional `zero_on_free` scrub
  /// outside `pool.lock`.
  pub(crate) fn deallocate_huge_after_scrub(&mut self, start: u32, count: u32) {
    self.store_page_relaxed(start, AtomicPageMapEntry::UNASSIGNED);
    if count > 1 {
      self.store_page_relaxed(start + count - 1, AtomicPageMapEntry::UNASSIGNED);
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
    self.store_page_release(start, AtomicPageMapEntry::huge(new_g));
    if new_g > 1 {
      self.store_page_release(start + new_g - 1, AtomicPageMapEntry::HUGE_TAIL);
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
    let new_g = bytes_to_granules_ceil(new.size(), C::GRANULE_SHIFT)?;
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
    self.store_page_release(start, AtomicPageMapEntry::huge(new_g));
    if succ < end - 1 {
      self.store_page_relaxed(succ, AtomicPageMapEntry::HUGE_INTERIOR);
    }
    self.store_page_release(end - 1, AtomicPageMapEntry::HUGE_TAIL);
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

  pub(crate) fn longest_free_run(&self) -> u32 {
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

/// Descriptor pool protected by `pool.lock` for allocation and retirement, while `directory`
/// resolves a slot without the lock.
pub(crate) struct SyncDescriptorPool<T> {
  directory: NonNull<AtomicPtr<u8>>,
  slots_shift: u32,
  /// The slots, at least one for each granule that can be a span.
  slots: u32,
  /// The next ID that nobody has had yet: every second one first, and then those between them.
  ///
  /// A descriptor fills one cache line, and processors fetch lines in pairs. If two threads had a half of the same
  /// pair, each block of the one would slow the other one down. So nobody shares a pair until half of all IDs are in
  /// use.
  bump_next: u32,
  free_head: u32,
  meta_granules: u32,
  marker: PhantomData<T>,
}

// SAFETY: Mutations are serialized by `pool.lock`, `directory` lives in the stable `Region`, and
// pooled descriptors contain only region-derived raw pointers and integer/atomic metadata whose
// accesses are synchronized by locks or atomics.
unsafe impl<T> Send for SyncDescriptorPool<T> {}

impl<T> SyncDescriptorPool<T> {
  /// Takes the granules for every descriptor that the engine can need. A span never waits for one
  /// later, and none of them ends up between spans that could be one run.
  ///
  /// # Safety
  /// The caller exclusively assigns `directory` in `pool` to this descriptor pool and keeps the
  /// underlying region alive for the lifetime of this pool. No other thread knows `pool` yet.
  pub(crate) unsafe fn new<C: Config>(
    pool: &mut SyncGranulePool<C>,
    directory: usize,
  ) -> Result<Self, InitError> {
    #[cfg(not(all(loom, test)))]
    const {
      assert!(size_of::<T>() == SLOT_BYTES && align_of::<T>() == SLOT_BYTES);
    }
    let directory = pool
      .directory_ptr(directory)
      .ok_or(InitError::CapacityTooSmall)?;
    let meta_granules = pool.layout().descriptor_granules;
    for entry in 0..meta_granules as usize {
      let meta = pool
        .alloc_untagged_aligned(1, granule_size(C::GRANULE_SHIFT))
        .ok_or(InitError::CapacityTooSmall)?;
      pool.store_page_relaxed(meta.start, AtomicPageMapEntry::INTERNAL_META);
      // SAFETY: The directory has an entry for each granule of descriptors, and `meta.offset` lies
      // in the live region window.
      unsafe {
        (&*directory.as_ptr().add(entry))
          .store(pool.ptr_at(meta.offset).as_ptr(), Ordering::Relaxed);
      }
    }
    let per_granule = metas_per_granule(C::GRANULE_SHIFT);
    let slots = (meta_granules as usize)
      .checked_mul(per_granule)
      .ok_or(InitError::ExceedsMaxGranules)?;
    Ok(Self {
      directory,
      slots_shift: per_granule.trailing_zeros(),
      slots: slots.min(SYNC_MAX_DESC_IDS as usize) as u32,
      bump_next: 0,
      free_head: DESC_NONE,
      meta_granules,
      marker: PhantomData,
    })
  }

  #[inline]
  pub(crate) fn directory(&self) -> NonNull<AtomicPtr<u8>> {
    self.directory
  }

  #[inline]
  pub(crate) fn meta_granules(&self) -> u32 {
    self.meta_granules
  }

  /// # Safety
  /// `id` must be below `slots`.
  #[inline]
  unsafe fn slot(&self, id: u32) -> NonNull<T> {
    let dir = (id >> self.slots_shift) as usize;
    let index = (id as usize) & ((1usize << self.slots_shift) - 1);
    // SAFETY: The directory stores a root-derived aligned pointer to each granule of slots.
    unsafe {
      let base = (&*self.directory.as_ptr().add(dir)).load(Ordering::Relaxed);
      NonNull::new_unchecked(base.byte_add(index * SLOT_BYTES).cast::<T>())
    }
  }

  /// The ID that the next span gets. Nobody has it until [`Self::commit`].
  #[inline]
  fn next_id(&self) -> Option<u32> {
    if self.free_head != DESC_NONE {
      return Some(self.free_head);
    }
    (self.bump_next < self.slots).then_some(self.bump_next)
  }

  /// Writes the descriptor of a span that has passed all checks.
  ///
  /// # Safety
  /// `id` came from [`Self::next_id`], and nothing has changed since.
  #[inline]
  unsafe fn commit(&mut self, id: u32, value: T) {
    // SAFETY: The next ID is below `slots`.
    let slot = unsafe { self.slot(id) };
    if self.free_head == id {
      // SAFETY: A free slot begins with an initialized `u32` free link. Nothing else of it is read.
      self.free_head = unsafe { slot.cast::<u32>().as_ptr().read() };
    } else {
      let next = id + 2;
      let evens_are_gone = next.is_multiple_of(2) && next >= self.slots;
      self.bump_next = if evens_are_gone { 1 } else { next };
    }
    // SAFETY: Nobody refers to the detached slot, and no `PageMap` entry names `id` yet.
    unsafe { ptr::write(slot.as_ptr(), value) };
  }

  /// Takes a span of the pool and gives it a descriptor:
  /// 1. Acquire an untagged data span and run pre-commit validation. A failure changes nothing.
  /// 2. Perform the single complete `ptr::write` into `Live`, then publish `PageMap` with `Release`.
  pub(crate) fn acquire<C: Config, V>(
    &mut self,
    pool: &mut SyncGranulePool<C>,
    count: u32,
    align: usize,
    tag: impl FnOnce(u32) -> SyncTagMode,
    validate: impl FnOnce(Span) -> Result<V, AllocError>,
    construct: impl FnOnce(Span, &V) -> T,
  ) -> Result<(u32, Span, V), AllocError> {
    let id = self.next_id().ok_or(AllocError)?;
    let span = pool
      .alloc_untagged_aligned(count, align)
      .ok_or(AllocError)?;
    let Ok(value) = validate(span) else {
      pool.free_granules(span.start, span.count);
      return Err(AllocError);
    };
    // SAFETY: Only the pool has changed since `next_id`.
    unsafe { self.commit(id, construct(span, &value)) };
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
    // internal fields (such as Loom atomic state) before the first word becomes the free link.
    unsafe {
      ptr::drop_in_place(slot.as_ptr());
      slot.cast::<u32>().as_ptr().write(self.free_head);
    }
    self.free_head = id;
  }
}
