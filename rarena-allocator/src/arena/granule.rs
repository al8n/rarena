//! Granule ownership, out-of-band free runs, and transactional descriptor storage.
//!
//! A pool owns no Rust references into the backing. Only its directory, link and
//! page-map tables live in the reserved prefix. The indexes below always count
//! from the first granule *after* the prefix.

use core::{
  alloc::{AllocError, Layout},
  marker::PhantomData,
  mem::{align_of, size_of},
  ptr::{self, NonNull},
};

use super::{
  config::Config,
  error::InitError,
  math::{
    MAX_GRANULES, bytes_to_granules_ceil, checked_align_up, descriptor_granules,
    granule_range_bytes, granule_size, granules_to_bytes, is_valid_page_shift,
    meta_granules_for_descriptors, metas_per_granule, place_in_run,
  },
  scrub::scrub,
};

pub(crate) const DESC_NONE: u32 = u32::MAX;
pub(crate) const LINK_NONE: u32 = u32::MAX;
pub(crate) const PARTIAL_BIN_SCAN_LIMIT: usize = 64;
pub(crate) const SLOT_BYTES: usize = 64;

#[cfg(rarena_asan_poison)]
unsafe extern "C" {
  fn __asan_poison_memory_region(addr: *const u8, size: usize);
  fn __asan_unpoison_memory_region(addr: *const u8, size: usize);
}

/// # Safety
/// The caller transfers exclusive ownership of `[start, start + len)` to the pool.
#[cfg(rarena_asan_poison)]
#[inline]
pub(crate) unsafe fn invalidate(start: NonNull<u8>, len: usize) {
  // SAFETY: The range belongs exclusively to this allocator.
  unsafe { __asan_poison_memory_region(start.as_ptr(), len) };
}

/// # Safety
/// The range remains backed throughout the change in shadow accessibility.
#[cfg(rarena_asan_poison)]
#[inline]
pub(crate) unsafe fn restore(start: NonNull<u8>, len: usize) {
  // SAFETY: The range remains backed throughout the change in accessibility.
  unsafe { __asan_unpoison_memory_region(start.as_ptr(), len) };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct SpanLink {
  pub(crate) prev: u32,
  pub(crate) next: u32,
}

impl SpanLink {
  pub(crate) const EMPTY: Self = Self {
    prev: LINK_NONE,
    next: LINK_NONE,
  };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub(crate) struct PageMapEntry(u32);

impl PageMapEntry {
  const UNASSIGNED: Self = Self(0);
  const INTERNAL_META: Self = Self(0xb000_0000);
  const HUGE_TAIL: Self = Self(0xb000_0001);
  const HUGE_INTERIOR: Self = Self(0xb000_0002);

  #[inline]
  fn free_len(self) -> Option<u32> {
    (self.0 != 0 && self.0 <= MAX_GRANULES).then_some(self.0)
  }

  #[inline(always)]
  pub(crate) fn slab_id(self) -> Option<u32> {
    (self.0 >> 30 == 1).then_some(self.0 & 0x3fff_ffff)
  }

  #[inline]
  fn epoch_id(self) -> Option<u32> {
    (self.0 >> 30 == 3).then_some(self.0 & 0x3fff_ffff)
  }

  #[inline]
  fn tlsf_span_id(self) -> Option<u32> {
    (self.0 >> 29 == 4).then_some(self.0 & 0x1fff_ffff)
  }

  #[inline]
  fn huge_len(self) -> Option<u32> {
    let count = self.0 & MAX_GRANULES;
    (self.0 >> 28 == 10 && count != 0).then_some(count)
  }

  /// Decodes the physical engine owner for this entry at operational granule index `granule`.
  #[inline(always)]
  pub(crate) fn owner(self, granule: u32) -> Option<PageOwner> {
    match self.0 >> 28 {
      4..=7 => Some(PageOwner::SmallSlab(self.0 & 0x3fff_ffff)),
      8..=9 => Some(PageOwner::TlsfSpan(self.0 & 0x1fff_ffff)),
      10 => {
        let count = self.0 & MAX_GRANULES;
        (count != 0).then_some(PageOwner::HugeSpan {
          start: granule,
          count,
        })
      }
      12..=15 => Some(PageOwner::BumpEpoch(self.0 & 0x3fff_ffff)),
      _ => None,
    }
  }
}

const _: () = {
  assert!(size_of::<SpanLink>() == 8 && align_of::<SpanLink>() == 4);
  assert!(size_of::<PageMapEntry>() == 4 && align_of::<PageMapEntry>() == 4);
};

/// Physical owner resolved from a single `PageMap` entry for unified composite dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PageOwner {
  SmallSlab(u32),
  TlsfSpan(u32),
  HugeSpan { start: u32, count: u32 },
  BumpEpoch(u32),
}

/// Tag a span according to its physical owner. Validate the payload before unlinking.
#[derive(Clone, Copy)]
pub(crate) enum TagMode {
  InternalMeta,
  SmallSlab(u32),
  TlsfSpan(u32),
  HugeSpan,
  BumpEpoch(u32),
}

impl TagMode {
  #[inline]
  fn entry(self, len: u32) -> Option<PageMapEntry> {
    match self {
      Self::InternalMeta if len == 1 => Some(PageMapEntry::INTERNAL_META),
      Self::SmallSlab(id) if len == 1 && id < 1 << 30 => Some(PageMapEntry(0x4000_0000 | id)),
      Self::TlsfSpan(id) if id < 1 << 29 => Some(PageMapEntry(0x8000_0000 | id)),
      Self::HugeSpan => Some(PageMapEntry(0xa000_0000 | len)),
      Self::BumpEpoch(id) if id < 1 << 30 => Some(PageMapEntry(0xc000_0000 | id)),
      _ => None,
    }
  }
}

/// For [`MetadataLayout::for_granules`], if there is no slab engine.
#[cfg(any(feature = "std", test))]
pub(crate) const NO_DRAWERS: Option<fn(u32) -> usize> = None;

/// Where the slab engine has its map of the slab pages, and its drawers.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DrawerLayout {
  /// A pointer for each granule.
  pub(crate) map_off: usize,
  /// The pointers of all drawers, one drawer behind the other.
  pub(crate) places_off: usize,
  /// The most blocks that a drawer takes.
  pub(crate) most: u32,
}

impl DrawerLayout {
  const MOST: u32 = 256;

  /// Puts both behind the other tables, which end at `tables`, and returns the new end.
  ///
  /// The drawers cost no granule, or at most a 64th of the region. For that they get shorter, down to
  /// nothing. `places` says how many pointers they are if none takes more blocks than its argument.
  fn behind(
    tables: usize,
    total: usize,
    page_shift: u32,
    usable_len: usize,
    places: impl Fn(u32) -> usize,
  ) -> Option<(Self, usize)> {
    let map_off = checked_align_up(tables, align_of::<NonNull<u8>>())?;
    let places_off = map_off.checked_add(total.checked_mul(size_of::<NonNull<u8>>())?)?;
    let without = bytes_to_granules_ceil(places_off, page_shift)?;
    let mut most = Self::MOST;
    loop {
      let bytes = places(most).checked_mul(size_of::<NonNull<u8>>())?;
      let end = places_off.checked_add(bytes)?;
      if bytes <= usable_len / 64 || bytes_to_granules_ceil(end, page_shift)? == without {
        let layout = Self {
          map_off,
          places_off,
          most,
        };
        return Some((layout, end));
      }
      most /= 2;
    }
  }
}

/// All tables reserve space for *all* granules. This makes the prefix size
/// independent of the number of data granules left after subtracting it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MetadataLayout {
  dir_bytes_each: usize,
  directories: usize,
  links_off: usize,
  pagemap_off: usize,
  /// Only an arena with a slab engine has these.
  pub(crate) drawers: Option<DrawerLayout>,
  pub(crate) metadata_bytes: usize,
  num_data_granules: u32,
  /// The data granules that hold the descriptors of each engine.
  descriptor_granules: u32,
}

impl MetadataLayout {
  /// `places` is that of [`DrawerLayout::behind`], for an arena with a slab engine.
  pub(crate) fn for_granules(
    page_shift: u32,
    usable_len: usize,
    directories: usize,
    places: Option<impl Fn(u32) -> usize>,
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
    let dir_bytes_each = dir_len.checked_mul(size_of::<*mut u8>()).ok_or(overflow)?;
    let dir_end = dir_bytes_each.checked_mul(directories).ok_or(overflow)?;
    let links_off = checked_align_up(dir_end, align_of::<SpanLink>()).ok_or(overflow)?;
    let links_end = links_off
      .checked_add(total.checked_mul(size_of::<SpanLink>()).ok_or(overflow)?)
      .ok_or(overflow)?;
    let pagemap_off = checked_align_up(links_end, align_of::<PageMapEntry>()).ok_or(overflow)?;
    let mut end = pagemap_off
      .checked_add(
        total
          .checked_mul(size_of::<PageMapEntry>())
          .ok_or(overflow)?,
      )
      .ok_or(overflow)?;
    let mut drawers = None;
    if let Some(places) = places {
      let (layout, behind) =
        DrawerLayout::behind(end, total, page_shift, usable_len, places).ok_or(overflow)?;
      drawers = Some(layout);
      end = behind;
    }
    let reserved = bytes_to_granules_ceil(end, page_shift).ok_or(overflow)?;
    if reserved as usize >= total {
      return Err(InitError::CapacityTooSmall);
    }
    let num_data_granules = (total as u32) - reserved;
    let descriptor_granules =
      descriptor_granules(num_data_granules, directories as u32, page_shift).ok_or(overflow)?;
    Ok(Self {
      dir_bytes_each,
      directories,
      links_off,
      pagemap_off,
      drawers,
      metadata_bytes: granules_to_bytes(reserved, page_shift).ok_or(overflow)?,
      num_data_granules,
      descriptor_granules,
    })
  }

  fn directory_offset(&self, index: usize) -> Option<usize> {
    if index >= self.directories {
      return None;
    }
    self.dir_bytes_each.checked_mul(index)
  }

  #[cfg(test)]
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GranuleBin {
  Small(usize),
  Large(usize, usize),
}

/// Whether all runs of the bin for `len` granules have this length. Then a search finds a run
/// whenever there is one, without a look at more than the first.
#[inline]
pub(crate) const fn has_exact_bin(len: u32) -> bool {
  len <= 15
}

/// Whether the quick search for so many granules at this alignment finds a place whenever there is one. Then the
/// search with whole bins has nothing to add.
#[inline]
pub(crate) const fn is_found_at_once(req: u32, align: usize, page_shift: u32) -> bool {
  has_exact_bin(req) && align <= granule_size(page_shift)
}

/// Precondition on every call is a run length in 1..=MAX_GRANULES.
#[inline]
pub(crate) fn map_granule_insert(len: u32) -> GranuleBin {
  if has_exact_bin(len) {
    return GranuleBin::Small((len - 1) as usize);
  }
  let fl_raw = u32::BITS - 1 - len.leading_zeros();
  let sl = (len >> (fl_raw - 3)) & 7;
  GranuleBin::Large((fl_raw - 4) as usize, sl as usize)
}

/// Round up to a guaranteed-fit bin. The last partial bin can overflow the map.
#[inline]
pub(crate) fn map_granule_search(req: u32) -> Option<(usize, usize)> {
  if !(16..=MAX_GRANULES).contains(&req) {
    return None;
  }
  let fl_raw = u32::BITS - 1 - req.leading_zeros();
  let rounded = req.checked_add((1u32 << (fl_raw - 3)) - 1)?;
  if rounded > MAX_GRANULES {
    return None;
  }
  match map_granule_insert(rounded) {
    GranuleBin::Large(fl, sl) => Some((fl, sl)),
    GranuleBin::Small(_) => None,
  }
}

#[repr(C)]
pub(crate) struct RunIndex {
  pub(crate) small_heads: [u32; 15],
  pub(crate) large_heads: [[u32; 8]; 24],
  pub(crate) fl_bitmap: u32,
  pub(crate) sl_bitmap: [u8; 24],
  pub(crate) small_bitmap: u16,
}

const _: () = assert!(size_of::<RunIndex>() == 860);

impl RunIndex {
  pub(crate) const EMPTY: Self = Self {
    small_heads: [LINK_NONE; 15],
    large_heads: [[LINK_NONE; 8]; 24],
    fl_bitmap: 0,
    sl_bitmap: [0; 24],
    small_bitmap: 0,
  };

  #[inline]
  pub(crate) fn head(&self, bin: GranuleBin) -> u32 {
    match bin {
      GranuleBin::Small(i) => self.small_heads.get(i),
      GranuleBin::Large(fl, sl) => self.large_heads.get(fl).and_then(|row| row.get(sl)),
    }
    .copied()
    .unwrap_or(LINK_NONE)
  }

  // This is the sole writer of bucket heads and availability bits. The checked
  // accesses also bound every shift, including on targets without native atomics.
  #[inline]
  pub(crate) fn set_head(&mut self, bin: GranuleBin, head: u32) {
    match bin {
      GranuleBin::Small(i) => {
        if let Some(slot) = self.small_heads.get_mut(i) {
          *slot = head;
          if head == LINK_NONE {
            self.small_bitmap &= !(1 << i);
          } else {
            self.small_bitmap |= 1 << i;
          }
        }
      }
      GranuleBin::Large(fl, sl) => {
        if let Some(slot) = self.large_heads.get_mut(fl).and_then(|row| row.get_mut(sl))
          && let Some(bits) = self.sl_bitmap.get_mut(fl)
        {
          *slot = head;
          if head == LINK_NONE {
            *bits &= !(1 << sl);
            if *bits == 0 {
              self.fl_bitmap &= !(1 << fl);
            }
          } else {
            *bits |= 1 << sl;
            self.fl_bitmap |= 1 << fl;
          }
        }
      }
    }
  }

  #[inline]
  pub(crate) fn first_large(&self, fl: usize, sl: usize) -> Option<u32> {
    let mask = *self.sl_bitmap.get(fl)? & (!0u8 << sl);
    if mask != 0 {
      return Some(self.head(GranuleBin::Large(fl, mask.trailing_zeros() as usize)));
    }
    if fl + 1 >= 24 {
      return None;
    }
    let mask = self.fl_bitmap & (!0u32 << (fl + 1));
    if mask == 0 {
      return None;
    }
    let fl = mask.trailing_zeros() as usize;
    let bits = *self.sl_bitmap.get(fl)?;
    (bits != 0).then(|| self.head(GranuleBin::Large(fl, bits.trailing_zeros() as usize)))
  }

  /// The heads of all bins from that of `len` granules on, whether they have a run or not. Every run of this length
  /// or more is in one of these bins.
  pub(crate) fn heads_from(&self, len: u32) -> impl Iterator<Item = u32> + '_ {
    let (small, large) = match map_granule_insert(len) {
      GranuleBin::Small(i) => (i, 0),
      GranuleBin::Large(fl, sl) => (self.small_heads.len(), fl * 8 + sl),
    };
    let large = self.large_heads.iter().flatten().skip(large);
    self.small_heads.iter().skip(small).chain(large).copied()
  }
}

/// A checked data span with an offset from the usable root (including the prefix).
#[derive(Clone, Copy)]
pub(crate) struct Span {
  pub(crate) start: u32,
  pub(crate) count: u32,
  pub(crate) offset: usize,
  pub(crate) bytes: usize,
}

/// The root keeps the provenance of the entire, exclusively borrowed region.
/// Moving this control structure never moves any of the pointed-to storage.
#[repr(C)]
pub struct GranulePool<C> {
  root: NonNull<u8>,
  layout: MetadataLayout,
  links: NonNull<SpanLink>,
  pages: NonNull<PageMapEntry>,
  bins: RunIndex,
  free_count: u32,
  /// How many runs of a bin a search looks at, if not every run of the bin is long enough.
  scan_limit: usize,
  /// Frees of a pointer that no engine knows.
  pub(crate) ignored_frees: u64,
  #[cfg(rarena_asan_poison)]
  poison: bool,
  _config: PhantomData<C>,
}

impl<C: Config> GranulePool<C> {
  /// # Safety
  /// The region at root must match this layout and the granules of C, be granule-aligned,
  /// nonwrapping and at most isize::MAX bytes long, with the prefix zeroed.
  /// The pool and its associated descriptor pools must have exclusive use of
  /// that region for their entire lifetimes. Manual ASan poisoning requires an owned backing.
  pub(crate) unsafe fn new(
    root: NonNull<u8>,
    layout: MetadataLayout,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Self {
    // SAFETY: Both checked table ranges lie in the aligned zeroed prefix. Write
    // all-ones links only for operational granules. The unused suffix stays zero.
    let (links, pages) = unsafe {
      let links = root.byte_add(layout.links_off).cast::<SpanLink>();
      links
        .as_ptr()
        .write_bytes(0xff, layout.num_data_granules as usize);
      (
        links,
        root.byte_add(layout.pagemap_off).cast::<PageMapEntry>(),
      )
    };
    let mut pool = Self {
      root,
      layout,
      links,
      pages,
      bins: RunIndex::EMPTY,
      free_count: 0,
      scan_limit: PARTIAL_BIN_SCAN_LIMIT,
      ignored_frees: 0,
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

  /// Whether the engines of this pool poison what they do not lend out.
  #[cfg(rarena_asan_poison)]
  #[inline]
  pub(crate) fn poisons(&self) -> bool {
    self.poison
  }

  #[inline]
  pub(crate) fn metadata_bytes(&self) -> usize {
    self.layout.metadata_bytes
  }

  #[inline]
  pub(crate) fn num_data_granules(&self) -> u32 {
    self.layout.num_data_granules
  }

  /// How the region is divided.
  pub(crate) fn layout(&self) -> MetadataLayout {
    self.layout
  }

  /// The data granules that are left when every engine has its descriptors.
  #[inline]
  pub(crate) fn num_span_granules(&self) -> u32 {
    self.layout.num_span_granules()
  }

  #[inline]
  pub(crate) fn free_granule_count(&self) -> u32 {
    self.free_count
  }

  #[inline]
  pub(crate) fn root_addr(&self) -> usize {
    self.root.addr().get()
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
  fn span(&self, start: u32, count: u32) -> Option<Span> {
    let (begin, end) = self.data_range(start, count)?;
    Some(Span {
      start,
      count,
      offset: self.metadata_bytes().checked_add(begin)?,
      bytes: end - begin,
    })
  }

  /// # Safety
  /// The caller has checked that off is in the usable window.
  #[inline]
  pub(crate) unsafe fn ptr_at(&self, off: usize) -> NonNull<u8> {
    // SAFETY: The caller supplied an in-bounds byte offset from this live root.
    unsafe { self.root.byte_add(off) }
  }

  #[cfg(test)]
  #[inline(always)]
  pub(crate) fn slab_id(&self, off: usize) -> Option<u32> {
    let g = off.checked_sub(self.metadata_bytes())? >> C::GRANULE_SHIFT;
    self.page(u32::try_from(g).ok()?).slab_id()
  }

  /// Loads the operational granule index and raw `PageMap` entry directly from an absolute
  /// byte address in a single table load.
  #[inline(always)]
  pub(crate) fn page_entry_for_addr(&self, addr: usize) -> Option<(u32, PageMapEntry)> {
    let data_base = self
      .root
      .addr()
      .get()
      .wrapping_add(self.layout.metadata_bytes);
    let g = addr.checked_sub(data_base)? >> C::GRANULE_SHIFT;
    if g >= self.layout.num_data_granules as usize {
      return None;
    }
    // SAFETY: `g < num_data_granules` lies within the initialized operational PageMap table.
    Some((g as u32, unsafe { self.pages.as_ptr().add(g).read() }))
  }

  /// The descriptor of the slab page in a granule, if it is one.
  #[inline]
  pub(crate) fn slab_id_at(&self, granule: u32) -> Option<u32> {
    self.page(granule).slab_id()
  }

  /// Resolves a `SmallSlab` descriptor ID directly from an absolute byte address.
  #[cfg(test)]
  pub(crate) fn slab_id_for_addr(&self, addr: usize) -> Option<u32> {
    self.page_entry_for_addr(addr)?.1.slab_id()
  }

  /// Counts a free that does nothing, because the page map names no owner.
  #[cold]
  #[inline(never)]
  pub(crate) fn ignore_free(&mut self) {
    self.ignored_frees = self.ignored_frees.saturating_add(1);
  }

  #[inline]
  pub(crate) fn epoch_id(&self, off: usize) -> Option<u32> {
    let g = off.checked_sub(self.metadata_bytes())? >> C::GRANULE_SHIFT;
    self.page(u32::try_from(g).ok()?).epoch_id()
  }

  /// Look up an active or cached TLSF span by its usable-root-relative byte offset.
  #[inline]
  pub(crate) fn tlsf_span_id(&self, off: usize) -> Option<u32> {
    let g = off.checked_sub(self.metadata_bytes())? >> C::GRANULE_SHIFT;
    self.page(u32::try_from(g).ok()?).tlsf_span_id()
  }

  #[inline]
  fn page(&self, g: u32) -> PageMapEntry {
    if g >= self.num_data_granules() {
      return PageMapEntry::UNASSIGNED;
    }
    // SAFETY: This initialized, aligned entry is inside the operational table.
    unsafe { self.pages.as_ptr().add(g as usize).read() }
  }

  #[inline]
  fn set_page(&mut self, g: u32, value: PageMapEntry) {
    if g < self.num_data_granules() {
      // SAFETY: The pool exclusively owns this in-range map entry.
      unsafe { self.pages.as_ptr().add(g as usize).write(value) }
    }
  }

  #[inline]
  fn link(&self, g: u32) -> SpanLink {
    if g >= self.num_data_granules() {
      return SpanLink::EMPTY;
    }
    // SAFETY: Every operational link was initialized during pool construction.
    unsafe { self.links.as_ptr().add(g as usize).read() }
  }

  #[inline]
  fn set_link(&mut self, g: u32, link: SpanLink) {
    if g < self.num_data_granules() {
      // SAFETY: The pool exclusively owns this in-range link entry.
      unsafe { self.links.as_ptr().add(g as usize).write(link) }
    }
  }

  // Only called with checked nonempty maximal runs contained in the data range.
  fn insert_run(&mut self, start: u32, len: u32) {
    self.set_page(start, PageMapEntry(len));
    if len > 1 {
      self.set_page(start + len - 1, PageMapEntry(len));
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
    self.set_page(start, PageMapEntry::UNASSIGNED);
    if len > 1 {
      self.set_page(start + len - 1, PageMapEntry::UNASSIGNED);
    }
    self.free_count -= len;
  }

  /// Whether this is the last attempt for a block, and a search tries every run.
  #[inline]
  pub(crate) fn tries_every_run(&self) -> bool {
    self.scan_limit == usize::MAX
  }

  /// Runs `f` while a search looks at every run that could be long enough, or could begin in the right place.
  pub(crate) fn with_whole_bins<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
    self.scan_limit = usize::MAX;
    let result = f(self);
    self.scan_limit = PARTIAL_BIN_SCAN_LIMIT;
    result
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
      return Some((start, self.page(start).free_len()?));
    }

    if let Some((fl, sl)) = map_granule_search(req)
      && let Some(start) = self.bins.first_large(fl, sl)
    {
      return Some((start, self.page(start).free_len()?));
    }

    // Even a rounding overflow or an empty higher-level mask leaves the
    // request's own partially fitting bin available for a scan.
    let mut cur = self.bins.head(map_granule_insert(req));
    for _ in 0..self.scan_limit {
      if cur == LINK_NONE {
        break;
      }
      let len = self.page(cur).free_len()?;
      if len >= req {
        return Some((cur, len));
      }
      cur = self.link(cur).next;
    }
    None
  }

  /// A free run that has `req` granules at this alignment.
  ///
  /// The quick search wants a run that has them wherever it begins. Only the search with whole bins tries the
  /// shorter ones as well. It finds a run whenever there is one.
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

  /// Carve a fresh range. All arithmetic, containment and tag checks precede
  /// unlinking. A failed request never transiently removes a candidate.
  pub(crate) fn alloc_granules_aligned(
    &mut self,
    req: u32,
    align: usize,
    mode: TagMode,
  ) -> Option<Span> {
    // A full arena comes here for every block that it refuses.
    if req > self.free_count || req == 0 || !align.is_power_of_two() {
      return None;
    }
    let tag = mode.entry(req)?;
    granules_to_bytes(req, C::GRANULE_SHIFT)?;
    let (start, found) = self.find_aligned_span(req, align)?;
    let base = self.root_addr().checked_add(self.metadata_bytes())?;
    let aligned = place_in_run((start, found), req, align, C::GRANULE_SHIFT, base)?;
    let span = self.span(aligned, req)?;
    let (prefix, end, found_end) = (aligned - start, aligned + req, start + found);

    self.unlink_run(start, found);
    match mode {
      TagMode::HugeSpan => {
        self.set_page(aligned, tag);
        if req > 1 {
          self.set_page(end - 1, PageMapEntry::HUGE_TAIL);
        }
      }
      TagMode::SmallSlab(_) | TagMode::InternalMeta => self.set_page(aligned, tag),
      TagMode::TlsfSpan(_) | TagMode::BumpEpoch(_) => {
        for g in aligned..end {
          self.set_page(g, tag);
        }
      }
    }
    if prefix != 0 {
      self.insert_run(start, prefix);
    }
    if end < found_end {
      self.insert_run(end, found_end - end);
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: The carved span `[aligned, end)` is now exclusively owned by the caller.
      unsafe { restore(self.ptr_at(span.offset), span.bytes) };
    }
    Some(span)
  }

  fn free_successor(&self, start: u32) -> Option<(u32, u32)> {
    let len = self.page(start).free_len()?;
    let end = start.checked_add(len)?;
    (end <= self.num_data_granules() && self.page(end - 1).free_len() == Some(len))
      .then_some((len, end))
  }

  /// Return a disjoint, previously allocated range. Absorbed neighbors are
  /// unlinked while both physical boundaries still identify their original bin.
  fn free_granules(&mut self, start: u32, count: u32) {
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
      // SAFETY: The relinquished granules return to the pool's free index.
      unsafe { invalidate(self.ptr_at(span.offset), span.bytes) };
    }
    let mut merged = start;
    let mut len = count;
    if start != 0
      && let Some(prev) = self.page(start - 1).free_len()
      && prev <= start
      && self.page(start - prev).free_len() == Some(prev)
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
      self.set_page(start, PageMapEntry::UNASSIGNED);
    }
    if merged + len != end {
      self.set_page(end - 1, PageMapEntry::UNASSIGNED);
    }
    self.insert_run(merged, len);
  }

  /// Return a span whose descriptor ID was repeated across the map.
  pub(crate) fn release_span(&mut self, start: u32, count: u32) {
    if let Some(end) = start.checked_add(count)
      && end <= self.num_data_granules()
    {
      for g in start..end {
        self.set_page(g, PageMapEntry::UNASSIGNED);
      }
      self.free_granules(start, count);
    }
  }

  fn runs_from(&self, head: u32) -> impl Iterator<Item = (u32, u32)> + '_ {
    let mut cur = head;
    core::iter::from_fn(move || {
      if cur == LINK_NONE {
        return None;
      }
      let start = cur;
      let len = self.page(start).free_len()?;
      cur = self.link(start).next;
      Some((start, len))
    })
  }

  #[cfg(any(feature = "std", test))]
  pub(crate) fn free_runs(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
    self
      .bins
      .small_heads
      .iter()
      .chain(self.bins.large_heads.iter().flatten())
      .flat_map(|&head| self.runs_from(head))
  }

  #[cfg(any(feature = "std", test))]
  #[allow(
    dead_code,
    reason = "The current purge advisor consumes the iterator directly"
  )]
  pub(crate) fn for_each_free_run(&self, mut visit: impl FnMut(u32, u32)) {
    for (start, len) in self.free_runs() {
      visit(start, len);
    }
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

impl<C: Config> GranulePool<C> {
  /// Allocates a direct `HugeSpan` of `ceil(layout.size() / G)` contiguous granules aligned to
  /// `max(G, layout.align())`.
  pub(crate) fn alloc_huge(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let req_g = bytes_to_granules_ceil(layout.size(), C::GRANULE_SHIFT).ok_or(AllocError)?;
    let span = self
      .alloc_granules_aligned(req_g, layout.align(), TagMode::HugeSpan)
      .ok_or(AllocError)?;
    // SAFETY: `alloc_granules_aligned` validated and unpoisoned `[span.offset .. +span.bytes)`.
    let ptr = unsafe { self.ptr_at(span.offset) };
    if zeroed {
      // SAFETY: The newly allocated span belongs exclusively to the caller.
      unsafe { ptr.as_ptr().write_bytes(0, span.bytes) };
    }
    Ok(NonNull::slice_from_raw_parts(ptr, span.bytes))
  }

  /// Releases a live `HugeSpan`, scrubbing its payload first when `zero_on_free` is enabled.
  ///
  /// # Safety
  /// `[start, start + count)` identifies an exclusively owned live `HugeSpan`.
  pub(crate) unsafe fn deallocate_huge(&mut self, start: u32, count: u32, zero_on_free: bool) {
    if zero_on_free && let Some(span) = self.span(start, count) {
      // SAFETY: The caller relinquished all `span.bytes` bytes before returning the run.
      unsafe { scrub(self.ptr_at(span.offset), span.bytes) };
    }
    self.free_granules(start, count);
  }

  /// Attempts in-place resize (same granule count, tail shrink, or validated successor grow).
  ///
  /// Returns `None` when relocation is required, leaving the entire live `HugeSpan` unchanged.
  ///
  /// # Safety
  /// `start` identifies an exclusively owned live `HugeSpan` fitting `old`. The new layout and
  /// zeroing flag satisfy `Allocator`'s resize contract.
  pub(crate) unsafe fn resize_huge_in_place(
    &mut self,
    start: u32,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
    zero_on_free: bool,
  ) -> Option<NonNull<[u8]>> {
    let old_g = self.page(start).huge_len()?;
    let span = self.span(start, old_g)?;
    // SAFETY: `span` checked both ends of the original live range.
    let source = unsafe { self.ptr_at(span.offset) };
    let aligned = source.addr().get() & (new.align() - 1) == 0;
    if !aligned {
      return None;
    }
    let new_g = bytes_to_granules_ceil(new.size(), C::GRANULE_SHIFT)?;
    if new_g == old_g {
      if grow_zeroed {
        // SAFETY: `old` fits the live block and the caller owns `old.size()..span.bytes`.
        unsafe {
          source
            .byte_add(old.size())
            .as_ptr()
            .write_bytes(0, span.bytes - old.size())
        };
      }
      return Some(NonNull::slice_from_raw_parts(source, span.bytes));
    }
    if new_g < old_g {
      let bytes = granules_to_bytes(new_g, C::GRANULE_SHIFT)?;
      if zero_on_free {
        // SAFETY: The discarded tail is still exclusively owned by the source.
        unsafe { scrub(source.byte_add(bytes), span.bytes - bytes) };
      }
      // Publish retained boundaries before releasing the tail so backward coalescing never merges it.
      self.set_page(start, PageMapEntry(0xa000_0000 | new_g));
      if new_g > 1 {
        self.set_page(start + new_g - 1, PageMapEntry::HUGE_TAIL);
      }
      self.free_granules(start + new_g, old_g - new_g);
      return Some(NonNull::slice_from_raw_parts(source, bytes));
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
    self.set_page(start, PageMapEntry(0xa000_0000 | new_g));
    if succ < end - 1 {
      self.set_page(succ, PageMapEntry::HUGE_INTERIOR);
    }
    self.set_page(end - 1, PageMapEntry::HUGE_TAIL);
    if avail > need {
      self.insert_run(end, avail - need);
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: `[span.bytes .. bytes)` is the newly claimed successor run.
      unsafe { restore(source.byte_add(span.bytes), bytes - span.bytes) };
    }
    if grow_zeroed {
      // SAFETY: The validated successor is now exclusively part of the block.
      unsafe {
        source
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, bytes - old.size())
      };
    }
    Some(NonNull::slice_from_raw_parts(source, bytes))
  }

  /// Resize a live huge span, using the calling view to allocate a replacement when in-place
  /// resize is unavailable.
  ///
  /// # Safety
  /// `start` identifies an exclusively owned live `HugeSpan` fitting `old`. The relocation route
  /// must leave the source live and return a disjoint, writable block fitting `new`.
  #[cfg(test)]
  pub(crate) unsafe fn resize_huge(
    &mut self,
    start: u32,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
    zero_on_free: bool,
    relocate: impl FnOnce(&mut Self, Layout) -> Result<NonNull<[u8]>, AllocError>,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Caller upholds all live-span and layout preconditions.
    if let Some(in_place) =
      unsafe { self.resize_huge_in_place(start, old, new, grow_zeroed, zero_on_free) }
    {
      return Ok(in_place);
    }
    let old_g = self.page(start).huge_len().ok_or(AllocError)?;
    let span = self.span(start, old_g).ok_or(AllocError)?;
    // SAFETY: `span` checked both ends of the original live range.
    let source = unsafe { self.ptr_at(span.offset) };

    let dest = relocate(self, new)?;
    let target = dest.cast::<u8>();
    // SAFETY: The callback's contract ensures disjoint live ranges with preserved provenance.
    unsafe {
      ptr::copy_nonoverlapping(source.as_ptr(), target.as_ptr(), old.size().min(new.size()));
      if grow_zeroed {
        target
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, dest.len() - old.size());
      }
      self.deallocate_huge(start, old_g, zero_on_free);
    }
    Ok(dest)
  }

  #[cfg(test)]
  pub(crate) fn huge_span_count(&self) -> usize {
    let mut count = 0usize;
    let mut g = 0u32;
    while g < self.num_data_granules() {
      let tag = self.page(g);
      if let Some(len) = tag.huge_len() {
        count += 1;
        g += len;
      } else {
        g += 1;
      }
    }
    count
  }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FaultPoint {
  Reserved,
  Acquired,
  Validated,
}

/// A segmented directory of 64-byte slots. T is plain, library-owned metadata
/// without destructors or user callbacks. A free slot contains only a u32 link.
pub(crate) struct DescriptorPool<T> {
  directory: NonNull<*mut u8>,
  slots_shift: u32,
  /// The slots, at least one for each granule that can be a span.
  slots: u32,
  bump_next: u32,
  free_head: u32,
  meta_granules: u32,
  marker: PhantomData<T>,
  #[cfg(test)]
  fault: Option<(FaultPoint, usize)>,
  #[cfg(test)]
  pub(crate) live_constructions: usize,
}

impl<T: Copy> DescriptorPool<T> {
  /// Takes the granules for every descriptor that the engine can need. A span never waits for one
  /// later, and none of them ends up between spans that could be one run.
  ///
  /// # Safety
  /// The caller exclusively claims the zeroed directory for this engine and
  /// keeps its pool alive until after the descriptor pool is retired.
  pub(crate) unsafe fn new<C: Config>(
    pool: &mut GranulePool<C>,
    directory: usize,
    tag_max_ids: u32,
  ) -> Result<Self, InitError> {
    const {
      assert!(size_of::<T>() == SLOT_BYTES && align_of::<T>() == SLOT_BYTES);
    }
    debug_assert!(matches!(tag_max_ids, 0x2000_0000 | 0x4000_0000));
    let offset = pool
      .layout
      .directory_offset(directory)
      .ok_or(InitError::CapacityTooSmall)?;
    // SAFETY: The checked pointer-aligned directory range lies in the prefix.
    let directory: NonNull<*mut u8> = unsafe { pool.root.byte_add(offset).cast() };
    let meta_granules = pool.layout.descriptor_granules;
    for entry in 0..meta_granules as usize {
      let meta = pool
        .alloc_granules_aligned(1, granule_size(C::GRANULE_SHIFT), TagMode::InternalMeta)
        .ok_or(InitError::CapacityTooSmall)?;
      // SAFETY: The directory has an entry for each granule of descriptors. The slots of this fresh
      // granule remain untouched.
      unsafe {
        directory
          .as_ptr()
          .add(entry)
          .write(pool.ptr_at(meta.offset).as_ptr())
      };
    }
    let per_granule = metas_per_granule(C::GRANULE_SHIFT);
    let slots = (meta_granules as usize)
      .checked_mul(per_granule)
      .ok_or(InitError::ExceedsMaxGranules)?;
    Ok(Self {
      directory,
      slots_shift: per_granule.trailing_zeros(),
      slots: slots.min(tag_max_ids as usize) as u32,
      bump_next: 0,
      free_head: DESC_NONE,
      meta_granules,
      marker: PhantomData,
      #[cfg(test)]
      fault: None,
      #[cfg(test)]
      live_constructions: 0,
    })
  }

  #[inline]
  pub(crate) fn meta_granules(&self) -> u32 {
    self.meta_granules
  }

  /// # Safety
  /// The ID must be below `slots`. This does not imply that any bytes of the slot itself have been
  /// initialized.
  #[inline]
  unsafe fn slot(&self, id: u32) -> NonNull<T> {
    // Slots per granule is exactly 2^(GRANULE_SHIFT - 6). Use the quotient and
    // remainder directly, without a variable divide on the allocation path.
    let dir = (id >> self.slots_shift) as usize;
    let index = id as usize & ((1usize << self.slots_shift) - 1);
    // SAFETY: The directory stores a root-derived, aligned pointer to each granule
    // of slots. A slot is exactly 64 bytes within its granule.
    unsafe {
      let base = self.directory.as_ptr().add(dir).read();
      NonNull::new_unchecked(base.byte_add(index * SLOT_BYTES).cast())
    }
  }

  /// # Safety
  /// The ID must be below `slots`, and the pool must be one of `C`.
  #[inline(always)]
  pub(crate) unsafe fn slot_ptr_const<C: Config>(&self, id: u32) -> NonNull<u8> {
    const {
      assert!(C::GRANULE_SHIFT >= 6);
    }
    let shift = C::GRANULE_SHIFT - 6;
    let mask = (1usize << shift) - 1;
    let dir = (id >> shift) as usize;
    let index = (id as usize) & mask;
    // SAFETY: The directory stores a root-derived, aligned pointer to each granule
    // of slots. A slot is exactly 64 bytes within its granule.
    unsafe {
      let base = self.directory.as_ptr().add(dir).read();
      NonNull::new_unchecked(base.byte_add(index * SLOT_BYTES))
    }
  }

  /// # Safety
  /// id must be Live in this directory, neither Fresh nor a FreeLink.
  #[inline]
  pub(crate) unsafe fn get(&self, id: u32) -> &T {
    // SAFETY: The live descriptor was completely initialized at commit.
    unsafe { self.slot(id).as_ref() }
  }

  /// # Safety
  /// id must be Live in this directory, neither Fresh nor a FreeLink.
  #[inline]
  pub(crate) unsafe fn get_mut(&mut self, id: u32) -> &mut T {
    // SAFETY: The mutable pool borrow excludes all other slot accesses.
    unsafe { self.slot(id).as_mut() }
  }

  /// # Safety
  /// `id` must be Live in this directory and `C` must be the configuration of the backing pool.
  #[inline(always)]
  pub(crate) unsafe fn get_mut_const<C: Config>(&mut self, id: u32) -> &mut T {
    // SAFETY: The mutable pool borrow excludes all other slot accesses.
    unsafe { self.slot_ptr_const::<C>(id).cast::<T>().as_mut() }
  }

  /// The ID that the next span gets. Nobody has it until [`Self::commit`].
  #[inline]
  fn next_id(&self) -> Option<u32> {
    if self.free_head != DESC_NONE {
      return Some(self.free_head);
    }
    (self.bump_next < self.slots).then_some(self.bump_next)
  }

  /// Write the descriptor of a span that has passed all checks.
  ///
  /// # Safety
  /// `id` came from [`Self::next_id`], and nothing has changed since.
  #[inline]
  unsafe fn commit(&mut self, id: u32, value: T) {
    // SAFETY: The next ID is below `slots`.
    let slot = unsafe { self.slot(id) };
    if self.free_head == id {
      // SAFETY: A free slot starts with one initialized link word. Never read T or the rest of it.
      self.free_head = unsafe { slot.cast::<u32>().as_ptr().read() };
    } else {
      self.bump_next += 1;
    }
    // SAFETY: Nobody refers to the detached slot. This single whole-slot write publishes the first
    // and only Live value.
    unsafe { ptr::write(slot.as_ptr(), value) };
    #[cfg(test)]
    {
      self.live_constructions += 1;
    }
  }

  /// The callbacks are private engine logic. All fit checks belong in validate.
  /// construct is infallible and called exactly once, after everything that can fail.
  #[inline]
  pub(crate) fn acquire<C: Config, V: Copy>(
    &mut self,
    pool: &mut GranulePool<C>,
    count: u32,
    align: usize,
    tag: impl FnOnce(u32) -> TagMode,
    validate: impl FnOnce(Span) -> Result<V, AllocError>,
    construct: impl FnOnce(Span, V) -> T,
  ) -> Result<(u32, V), AllocError> {
    let id = self.next_id().ok_or(AllocError)?;
    #[cfg(test)]
    if self.inject(FaultPoint::Reserved) {
      return Err(AllocError);
    }
    let span = pool
      .alloc_granules_aligned(count, align, tag(id))
      .ok_or(AllocError)?;
    #[cfg(test)]
    if self.inject(FaultPoint::Acquired) {
      pool.release_span(span.start, span.count);
      return Err(AllocError);
    }
    let Ok(value) = validate(span) else {
      pool.release_span(span.start, span.count);
      return Err(AllocError);
    };
    #[cfg(test)]
    if self.inject(FaultPoint::Validated) {
      pool.release_span(span.start, span.count);
      return Err(AllocError);
    }

    // SAFETY: Only the pool has changed since `next_id`. There is no fallible work after this.
    unsafe { self.commit(id, construct(span, value)) };
    Ok((id, value))
  }

  /// # Safety
  /// The engine has finished all accesses to this Live descriptor and removed
  /// every membership that could subsequently observe the retired ID.
  pub(crate) unsafe fn retire_id(&mut self, id: u32) {
    // SAFETY: A Live ID is below `slots`. Its Copy value requires no drop.
    let slot = unsafe { self.slot(id) };
    // SAFETY: Nobody refers to the finalized slot any more. Its first word becomes the link.
    unsafe { slot.cast::<u32>().as_ptr().write(self.free_head) };
    self.free_head = id;
  }

  #[cfg(test)]
  fn inject(&mut self, at: FaultPoint) -> bool {
    if let Some((point, skip)) = self.fault
      && point == at
    {
      if skip == 0 {
        self.fault = None;
        return true;
      }
      self.fault = Some((point, skip - 1));
    }
    false
  }
}

#[cfg(test)]
#[allow(
  dead_code,
  reason = "Test hooks for the C1/C2/C4 transaction falsifiers"
)]
impl<T: Copy> DescriptorPool<T> {
  pub(crate) fn fail_at(&mut self, point: FaultPoint, skip: usize) {
    self.fault = Some((point, skip));
  }

  pub(crate) fn allocation_state(&self) -> (u32, u32, u32, u32) {
    (
      self.bump_next,
      self.slots,
      self.free_head,
      self.meta_granules,
    )
  }
}

#[cfg(test)]
#[allow(
  dead_code,
  reason = "Boundary oracle for width-dependent C2 metadata tests"
)]
impl MetadataLayout {
  pub(crate) fn new<const PAGE_SHIFT: u32>(
    usable_len: usize,
    directories: usize,
  ) -> Result<Self, InitError> {
    Self::for_granules(PAGE_SHIFT, usable_len, directories, NO_DRAWERS)
  }

  pub(crate) fn table_offsets(&self) -> (usize, usize, usize, usize) {
    (
      self.dir_bytes_each / size_of::<*mut u8>(),
      self.dir_bytes_each,
      self.links_off,
      self.pagemap_off,
    )
  }
}

#[cfg(test)]
#[allow(
  dead_code,
  reason = "Physical partition and index oracle for C1 tests and shadow fuzzing"
)]
impl<C: Config> GranulePool<C> {
  /// Walk physical memory independently of the search index. Interior free
  /// granules can contain obsolete non-free huge-span boundary markers.
  pub(crate) fn verify_invariants(&self) {
    use std::collections::{BTreeMap, BTreeSet};
    let mut runs = BTreeMap::new();
    let mut descriptor_spans = BTreeSet::new();
    let mut g = 0;
    let mut free = 0;
    let mut largest = 0;
    let mut previous_free = false;
    while g < self.num_data_granules() {
      let tag = self.page(g);
      let mut end = g + 1;
      if let Some(len) = tag.free_len() {
        assert!(!previous_free, "adjacent free runs at {g}");
        assert!(len <= self.num_data_granules() - g);
        end = g + len;
        assert_eq!(self.page(end - 1), tag);
        assert!(runs.insert(g, len).is_none());
        free += len;
        largest = largest.max(len);
        previous_free = true;
      } else {
        previous_free = false;
        assert_eq!(self.link(g), SpanLink::EMPTY);
        if let Some(len) = tag.huge_len() {
          assert!(len <= self.num_data_granules() - g);
          end = g + len;
          if len > 1 {
            assert_eq!(self.page(end - 1), PageMapEntry::HUGE_TAIL);
          }
        } else if tag.epoch_id().is_some() || tag.tlsf_span_id().is_some() {
          assert!(
            descriptor_spans.insert(tag.0),
            "discontiguous descriptor span"
          );
          while end < self.num_data_granules() && self.page(end) == tag {
            end += 1;
          }
        } else if tag.0 >> 30 == 1 {
          assert!(descriptor_spans.insert(tag.0), "duplicate slab descriptor");
        } else {
          assert_eq!(tag, PageMapEntry::INTERNAL_META, "orphan granule {g}");
        }
      }
      for i in g + 1..end {
        assert_eq!(self.link(i), SpanLink::EMPTY);
        if i < end - 1 && (previous_free || tag.huge_len().is_some()) {
          assert!(matches!(
            self.page(i),
            PageMapEntry::UNASSIGNED | PageMapEntry::HUGE_TAIL | PageMapEntry::HUGE_INTERIOR
          ));
        }
      }
      g = end;
    }
    assert_eq!(g, self.num_data_granules());
    assert_eq!(self.free_count, free);

    let mut verify_bin = |bin, mut node| {
      let mut prev = LINK_NONE;
      while node != LINK_NONE {
        assert!(node < self.num_data_granules());
        let Some(len) = runs.remove(&node) else {
          panic!("duplicate or phantom free run at {node}")
        };
        assert_eq!(map_granule_insert(len), bin);
        let link = self.link(node);
        assert_eq!(link.prev, prev);
        if link.next != LINK_NONE {
          assert!(link.next < self.num_data_granules());
          assert_eq!(self.link(link.next).prev, node);
        }
        prev = node;
        node = link.next;
      }
    };
    let mut small = 0u16;
    for (i, &head) in self.bins.small_heads.iter().enumerate() {
      verify_bin(GranuleBin::Small(i), head);
      if head != LINK_NONE {
        small |= 1 << i;
      }
    }
    assert_eq!(self.bins.small_bitmap, small);
    let mut fl_bits = 0u32;
    for (fl, row) in self.bins.large_heads.iter().enumerate() {
      let mut sl_bits = 0u8;
      for (sl, &head) in row.iter().enumerate() {
        verify_bin(GranuleBin::Large(fl, sl), head);
        if head != LINK_NONE {
          sl_bits |= 1 << sl;
        }
      }
      assert_eq!(self.bins.sl_bitmap.get(fl), Some(&sl_bits));
      if sl_bits != 0 {
        fl_bits |= 1 << fl;
      }
    }
    assert_eq!(self.bins.fl_bitmap, fl_bits);
    assert!(runs.is_empty(), "unindexed physical runs");
    assert_eq!(self.longest_free_run(), largest);
  }
}
