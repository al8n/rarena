//! Two-level segregated fit over one or more disjoint spans of a single region.
//!
//! Each physical block starts with one word. Its size includes that word and
//! excludes the next header. Only free blocks have links and a self-offset
//! footer. A successor's PREV_FREE_BIT grants permission to read that footer.
//! Every span ends with a permanently allocated, zero-size sentinel.

use core::{
  alloc::{AllocError, Layout},
  ptr::NonNull,
};

use super::{
  config::{
    FullTlsf, TLSF_NONE_OFF as NONE, TLSF_WORD_SIZE as W, TlsfProfile, tlsf_fl_shift,
    tlsf_max_block_size, tlsf_min_block_size,
  },
  error::InitError,
  local::Resize,
  math::abs_align_pad,
  scrub::scrub,
  stats::TlsfStats,
};

const FREE_BIT: usize = 0b001;
const PREV_FREE_BIT: usize = 0b010;
const SPAN_FIRST_BIT: usize = 0b100;
const SIZE_MASK: usize = !0b111;
const INHERITED: usize = SPAN_FIRST_BIT | PREV_FREE_BIT;
const PARTIAL_BIN_SCAN_LIMIT: usize = 64;

type Bin = (usize, usize);

#[cfg(rarena_asan_poison)]
unsafe extern "C" {
  fn __asan_poison_memory_region(addr: *const u8, size: usize);
  fn __asan_unpoison_memory_region(addr: *const u8, size: usize);
  #[cfg(target_pointer_width = "32")]
  fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
}

/// # Safety
/// The caller transfers this live range to the allocator. No user may access it.
#[cfg(rarena_asan_poison)]
#[inline]
unsafe fn invalidate(start: NonNull<u8>, len: usize) {
  // SAFETY: The range belongs exclusively to this allocator.
  unsafe { __asan_poison_memory_region(start.as_ptr(), len) };
}

/// # Safety
/// The caller owns the range and is making it accessible to its next owner.
#[cfg(rarena_asan_poison)]
#[inline]
pub(crate) unsafe fn restore(start: NonNull<u8>, len: usize) {
  // SAFETY: The range remains backed throughout the change in accessibility.
  unsafe { __asan_unpoison_memory_region(start.as_ptr(), len) };
}

impl<P: TlsfProfile> TlsfCore<P> {
  // Metadata lives in the backing, disjoint from the head tables. Copy the
  // access policy so a checked head slot can stay borrowed across a read.
  #[inline(always)]
  fn words(&self, root: NonNull<u8>) -> BlockWords {
    BlockWords {
      root,
      #[cfg(rarena_asan_poison)]
      poison: self.poison,
    }
  }

  /// # Safety
  /// off names an initialized metadata word under the arena's admission guard.
  #[inline(always)]
  unsafe fn read_word(&self, root: NonNull<u8>, off: usize) -> usize {
    // SAFETY: The caller identifies an aligned, initialized metadata word.
    unsafe { self.words(root).read(off) }
  }

  /// # Safety
  /// off names an exclusively owned metadata word, possibly uninitialized.
  #[inline(always)]
  unsafe fn write_word(&self, root: NonNull<u8>, off: usize, value: usize) {
    // SAFETY: No access to the previous contents takes place.
    unsafe { self.words(root).write(off, value) }
  }

  /// # Safety
  /// The caller relinquishes this accessible payload or suffix before any
  /// free-block metadata is installed in it.
  #[inline]
  unsafe fn release_payload(&self, root: NonNull<u8>, off: usize, len: usize, zero_on_free: bool) {
    // SAFETY: Scrubbing precedes both poisoning and reuse for metadata.
    unsafe {
      if zero_on_free {
        scrub(root.byte_add(off), len);
      }
      #[cfg(rarena_asan_poison)]
      if self.poison {
        invalidate(root.byte_add(off), len);
      }
    }
  }
}

#[derive(Clone, Copy)]
struct BlockWords {
  root: NonNull<u8>,
  #[cfg(rarena_asan_poison)]
  poison: bool,
}

impl BlockWords {
  /// # Safety
  /// The word at off is aligned, in bounds, and currently reserved for metadata.
  /// Only read and write supply the single raw access.
  #[inline(always)]
  unsafe fn access_word<T>(self, off: usize, access: impl FnOnce(*mut usize) -> T) -> T {
    // SAFETY: All offsets count from the same live, aligned region root.
    let word = unsafe { self.root.byte_add(off) };
    #[cfg(rarena_asan_poison)]
    if !self.poison {
      return access(word.cast::<usize>().as_ptr());
    }
    #[cfg(rarena_asan_poison)]
    // SAFETY: The root and span endpoints are at least eight-byte aligned.
    // On 32-bit, restoring the upper word also exposes the lower word of
    // the same ASan shadow granule. Remember if it belonged to a free block
    // so a header access cannot accidentally expose its predecessor's footer.
    let hide_from = unsafe {
      #[cfg(target_pointer_width = "32")]
      let start = {
        let lower = self.root.byte_add(off & !7);
        if __asan_address_is_poisoned(lower.as_ptr()) != 0 {
          lower
        } else {
          word
        }
      };
      #[cfg(target_pointer_width = "64")]
      let start = word;
      restore(word, W);
      start
    };
    let result = access(word.cast::<usize>().as_ptr());
    #[cfg(rarena_asan_poison)]
    // SAFETY: Only metadata occupies the inaccessible suffix of this granule.
    unsafe {
      invalidate(hide_from, 8 - (hide_from.addr().get() & 7))
    };
    result
  }

  /// # Safety
  /// off names an initialized metadata word under the arena's admission guard.
  #[inline(always)]
  unsafe fn read(self, off: usize) -> usize {
    // SAFETY: The caller identifies an aligned, initialized metadata word.
    unsafe { self.access_word(off, |word| word.read()) }
  }

  /// # Safety
  /// off names an exclusively owned metadata word, possibly uninitialized.
  #[inline(always)]
  unsafe fn write(self, off: usize, value: usize) {
    // SAFETY: No access to the previous contents takes place.
    unsafe { self.access_word(off, |word| word.write(value)) }
  }
}

/// All three values are checked before either the first metadata store or
/// the construction of a composite span descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SpanBounds {
  pub(crate) first_header: usize,
  pub(crate) end_sentinel: usize,
  pub(crate) initial_size: usize,
}

impl SpanBounds {
  pub(crate) fn new<P: TlsfProfile>(
    root: NonNull<u8>,
    usable_len: usize,
    start: usize,
    end: usize,
  ) -> Result<Self, InitError> {
    let small = InitError::CapacityTooSmall;
    if start >= end || end > usable_len || end > isize::MAX as usize {
      return Err(small);
    }
    let addr = root.addr().get();
    let pad = abs_align_pad(addr, start.checked_add(W).ok_or(small)?, P::MIN_ALIGN).ok_or(small)?;
    let first_header = start.checked_add(pad).ok_or(small)?;
    let trim = addr.checked_add(end).ok_or(small)? & (P::MIN_ALIGN - 1);
    let end_sentinel = end
      .checked_sub(trim)
      .and_then(|aligned| aligned.checked_sub(W))
      .ok_or(small)?;
    let initial_size = end_sentinel.checked_sub(first_header).ok_or(small)?;
    if initial_size < tlsf_min_block_size::<P>() {
      return Err(small);
    }
    if initial_size > tlsf_max_block_size::<P>() {
      return Err(InitError::ExceedsProfileLimit);
    }
    Ok(Self {
      first_header,
      end_sentinel,
      initial_size,
    })
  }
}

#[inline(always)]
fn req_block_size<P: TlsfProfile>(size: usize) -> Option<usize> {
  // The aligned maximum is at most isize::MAX, so adding the rounding
  // bias cannot overflow and the rounded size still fits the profile.
  if size > tlsf_max_block_size::<P>() - W {
    return None;
  }
  let bytes = (W + size + (P::MIN_ALIGN - 1)) & !(P::MIN_ALIGN - 1);
  Some(bytes.max(tlsf_min_block_size::<P>()))
}

#[inline]
fn search_size<P: TlsfProfile>(required: usize, align: usize) -> Option<usize> {
  if align <= P::MIN_ALIGN {
    return Some(required);
  }
  // The extra alignment interval lets us skip an otherwise unsplittable prefix.
  required.checked_add(align.checked_sub(P::MIN_ALIGN)?.checked_add(align)?)
}

/// Physical block sizes lie between the profile's minimum and maximum.
#[inline(always)]
pub(crate) fn mapping_insert<P: TlsfProfile>(size: usize) -> Bin {
  bin_from_raw::<P>(size, (usize::BITS - 1 - size.leading_zeros()) as usize)
}

#[inline(always)]
fn bin_from_raw<P: TlsfProfile>(size: usize, raw: usize) -> Bin {
  let fl = raw - tlsf_fl_shift::<P>();
  let sl = if P::SL_BITS > tlsf_fl_shift::<P>() && raw < P::SL_BITS {
    // The smallest class on 32-bit SL5 has fewer than 32 representable sizes.
    (size - tlsf_min_block_size::<P>()) / P::MIN_ALIGN
  } else {
    (size >> (raw - P::SL_BITS)) & (P::SL_LEN - 1)
  };
  (fl, sl)
}

/// Compare the full size prefix, including the leading one that selects the row.
#[inline(always)]
fn in_bin<P: TlsfProfile>(size: usize, (fl, sl): Bin) -> bool {
  let raw = fl + tlsf_fl_shift::<P>();
  if P::SL_BITS > tlsf_fl_shift::<P>() && raw < P::SL_BITS {
    return size >= tlsf_min_block_size::<P>()
      && size < (1usize << P::SL_BITS)
      && (size - tlsf_min_block_size::<P>()) / P::MIN_ALIGN == sl;
  }
  (size >> (raw - P::SL_BITS)) == ((1usize << P::SL_BITS) | sl)
}

/// The aligned block grew strictly and raw is the original size's exponent.
#[inline(always)]
fn same_bin_from_raw<P: TlsfProfile>(base: usize, enlarged: usize, raw: usize) -> bool {
  if P::SL_BITS > tlsf_fl_shift::<P>() && raw < P::SL_BITS {
    // Each sub-bin of the smallest 32-bit SL5 row holds one aligned size.
    return false;
  }
  ((base ^ enlarged) >> (raw - P::SL_BITS)) == 0
}

/// Round a representable search key up to the first guaranteed-fit bucket.
#[inline(always)]
fn mapping_search<P: TlsfProfile>(size: usize) -> Option<Bin> {
  let max_step = if P::FL_MAX >= P::SL_BITS {
    (1usize << (P::FL_MAX - P::SL_BITS)) - 1
  } else {
    0
  };
  if size > tlsf_max_block_size::<P>() - max_step {
    return None;
  }
  let raw = (usize::BITS - 1 - size.leading_zeros()) as usize;
  if P::SL_BITS > tlsf_fl_shift::<P>() && raw < P::SL_BITS {
    return Some((0, (size - tlsf_min_block_size::<P>()) / P::MIN_ALIGN));
  }
  // Round up within the row, carrying a full row into the next exponent.
  // SL_BITS <= raw <= FL_MAX < usize::BITS for these classes.
  let shift = raw - P::SL_BITS;
  let step = (1usize << shift) - 1;
  let sl_plus = ((size + step) >> shift) - P::SL_LEN;
  let fl = (raw - tlsf_fl_shift::<P>()) + (sl_plus >> P::SL_BITS);
  let sl = sl_plus & (P::SL_LEN - 1);
  Some((fl, sl))
}

/// A prevalidated allocation plan. The caller keeps the free block linked,
/// or the fresh span unpublished, until all fallible work is complete.
#[derive(Clone, Copy)]
pub(crate) struct Carve {
  pub(crate) hdr: usize,
  end: usize,
  flags: usize,
  aligned_hdr: usize,
  required: usize,
  // Only the bitmap search guarantees that the candidate is a list head.
  head_bin: Option<Bin>,
}

impl Carve {
  #[inline]
  fn check_fit<P: TlsfProfile>(
    root: NonNull<u8>,
    hdr: usize,
    header: usize,
    required: usize,
    align: usize,
  ) -> Option<Self> {
    let end = hdr.checked_add(header & SIZE_MASK)?;
    let aligned_hdr = if align <= P::MIN_ALIGN {
      // Every physical header already has a MIN_ALIGN-aligned payload.
      hdr
    } else {
      let payload = hdr.checked_add(W)?;
      let min = tlsf_min_block_size::<P>();
      let addr = root.addr().get();
      let pad = abs_align_pad(addr, payload, align)?;
      let prefix = if pad == 0 || pad >= min {
        pad
      } else {
        min.checked_add(abs_align_pad(addr, payload.checked_add(min)?, align)?)?
      };
      payload.checked_add(prefix)?.checked_sub(W)?
    };
    if aligned_hdr.checked_add(required)? > end {
      return None;
    }
    Some(Self {
      hdr,
      end,
      flags: header & INHERITED,
      aligned_hdr,
      required,
      head_bin: None,
    })
  }

  pub(crate) fn fresh<P: TlsfProfile>(
    root: NonNull<u8>,
    bounds: SpanBounds,
    layout: Layout,
  ) -> Option<Self> {
    Self::check_fit::<P>(
      root,
      bounds.first_header,
      bounds.initial_size | SPAN_FIRST_BIT,
      req_block_size::<P>(layout.size())?,
      layout.align(),
    )
  }
}

/// The free run detached by coalescing. An empty composite span can retire
/// directly, without transiently publishing a block in the free index.
pub(crate) struct Merged {
  pub(crate) hdr: usize,
  pub(crate) end: usize,
  flags: usize,
  pub(crate) prev_phys: usize,
  // Absorbing a free successor leaves the final PREV_FREE_BIT set already.
  successor: Option<usize>,
}

/// One checked head slot and the occupancy maps that describe it. The
/// sealed tables have at most 64 rows of at most 32 slots, so a successful
/// slot lookup also bounds both bitmap shifts.
struct HeadSlot<'a> {
  bin: Bin,
  head: &'a mut usize,
  sl_row: &'a mut u32,
  fl_bitmap: &'a mut u64,
}

impl HeadSlot<'_> {
  #[inline(always)]
  fn insert(self, hdr: usize) -> usize {
    let (fl, sl) = self.bin;
    let head = *self.head;
    *self.head = hdr;
    *self.sl_row |= 1u32 << sl;
    *self.fl_bitmap |= 1u64 << fl;
    head
  }

  #[inline(always)]
  fn remove(self, next: usize) {
    if next == NONE {
      let (fl, sl) = self.bin;
      *self.sl_row &= !(1u32 << sl);
      if *self.sl_row == 0 {
        *self.fl_bitmap &= !(1u64 << fl);
      }
    }
    *self.head = next;
  }

  /// # Safety
  /// hdr is the first node of this nonempty bin in the same region.
  #[inline(always)]
  unsafe fn pop_head(self, words: BlockWords, hdr: usize) {
    // SAFETY: The head has no predecessor and its next link is initialized.
    unsafe {
      let next = words.read(hdr + W);
      self.remove(next);
      if next != NONE {
        words.write(next + 2 * W, NONE);
      }
    }
  }
}

/// The size-class index stores only region-relative offsets. The backing and
/// its lifetime belong to the enclosing arena, which supplies its root on use.
#[repr(C)]
pub(crate) struct TlsfCore<P: TlsfProfile = FullTlsf> {
  fl_bitmap: u64,
  sl_bitmap: P::SlBitmap,
  blocks: P::BlockRows,
  /// How many blocks of a bin a search looks at, if not every block of the bin is long enough.
  scan_limit: usize,
  // A borrowed arena can be forgotten without ever running its destructor.
  // Only an owned backing may have its shadow state changed by the allocator.
  #[cfg(rarena_asan_poison)]
  poison: bool,
}

#[cfg(target_pointer_width = "64")]
const _: () = {
  use super::config::CompactTlsf;
  let extra = if cfg!(rarena_asan_poison) { 8 } else { 0 };
  assert!(size_of::<TlsfCore<CompactTlsf>>() == 3_184 + extra);
  assert!(size_of::<TlsfCore<FullTlsf>>() == 7_296 + extra);
};

impl<P: TlsfProfile> TlsfCore<P> {
  pub(crate) fn new(#[cfg(rarena_asan_poison)] poison: bool) -> Self {
    Self {
      fl_bitmap: 0,
      sl_bitmap: P::zero_sl_bitmap(),
      blocks: P::empty_blocks(),
      scan_limit: PARTIAL_BIN_SCAN_LIMIT,
      #[cfg(rarena_asan_poison)]
      poison,
    }
  }

  #[cfg(rarena_asan_poison)]
  #[inline]
  pub(crate) fn is_poisoned(&self) -> bool {
    self.poison
  }

  /// # Safety
  /// root is the aligned base of the live, exclusive region validated by
  /// SpanBounds::new for P. Every later call must supply that same root.
  /// Manual poisoning requires an owned backing.
  pub(crate) unsafe fn standalone(
    root: NonNull<u8>,
    bounds: SpanBounds,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Self {
    let mut core = Self::new(
      #[cfg(rarena_asan_poison)]
      poison,
    );
    // SAFETY: The validated span holds a full free block and one sentinel
    // word. Initialize each before any read, including on borrowed storage.
    unsafe {
      #[cfg(rarena_asan_poison)]
      if core.poison {
        invalidate(root.byte_add(bounds.first_header), bounds.initial_size + W);
      }
      core.write_word(root, bounds.end_sentinel, PREV_FREE_BIT);
      core.insert(
        root,
        bounds.first_header,
        bounds.initial_size,
        SPAN_FIRST_BIT,
      );
    }
    core
  }

  #[inline(always)]
  fn row_bits(&self, fl: usize) -> u32 {
    self.sl_bitmap.as_ref().get(fl).copied().unwrap_or(0)
  }

  #[inline(always)]
  fn head(&self, (fl, sl): Bin) -> usize {
    self
      .blocks
      .as_ref()
      .get(fl)
      .and_then(|row| row.as_ref().get(sl))
      .copied()
      .unwrap_or(NONE)
  }

  #[inline(always)]
  fn head_slot(&mut self, (fl, sl): Bin) -> Option<HeadSlot<'_>> {
    let head = self.blocks.as_mut().get_mut(fl)?.as_mut().get_mut(sl)?;
    let sl_row = self.sl_bitmap.as_mut().get_mut(fl)?;
    Some(HeadSlot {
      bin: (fl, sl),
      head,
      sl_row,
      fl_bitmap: &mut self.fl_bitmap,
    })
  }

  // Direct replacement is only for lists whose occupancy stays unchanged.
  #[inline(always)]
  fn head_mut(&mut self, (fl, sl): Bin) -> Option<&mut usize> {
    self.blocks.as_mut().get_mut(fl)?.as_mut().get_mut(sl)
  }

  /// # Safety
  /// The caller owns the detached block `[hdr, hdr + size)`, size >= M.
  /// Its successor must have PREV_FREE_BIT set before the next operation.
  /// A private carve may initialize the successor just after linking a prefix.
  #[inline]
  unsafe fn insert(&mut self, root: NonNull<u8>, hdr: usize, size: usize, flags: usize) {
    // SAFETY: The detached physical block has a representable size.
    unsafe { self.insert_in_bin(root, hdr, size, flags, mapping_insert::<P>(size)) };
  }

  /// # Safety
  /// The caller owns the free extent `[hdr, hdr + size)` of at least M
  /// bytes. The flags and both links belong to this block.
  #[inline(always)]
  unsafe fn write_free(
    &self,
    root: NonNull<u8>,
    hdr: usize,
    size: usize,
    flags: usize,
    next: usize,
    prev: usize,
  ) {
    // SAFETY: Even a minimum block holds four disjoint metadata words.
    unsafe {
      self.write_word(root, hdr, size | flags | FREE_BIT);
      self.write_word(root, hdr + W, next);
      self.write_word(root, hdr + 2 * W, prev);
      self.write_word(root, hdr + size - W, hdr);
    }
  }

  /// # Safety
  /// The block meets insert's requirements, and bin is its mapped size class.
  #[inline]
  unsafe fn insert_in_bin(
    &mut self,
    root: NonNull<u8>,
    hdr: usize,
    size: usize,
    flags: usize,
    bin: Bin,
  ) {
    let Some(slot) = self.head_slot(bin) else {
      return;
    };
    let head = slot.insert(hdr);
    // SAFETY: The block is detached. Any old head is a distinct free block.
    unsafe {
      self.write_free(root, hdr, size, flags, head, NONE);
      if head != NONE {
        self.write_word(root, head + 2 * W, hdr);
      }
    }
  }

  /// # Safety
  /// hdr is a currently linked free block of this size in this region.
  #[inline]
  pub(crate) unsafe fn unlink(&mut self, root: NonNull<u8>, hdr: usize, size: usize) {
    // SAFETY: The linked block belongs to the bin for its physical size.
    unsafe { self.unlink_in_bin(root, hdr, mapping_insert::<P>(size)) };
  }

  /// # Safety
  /// hdr is a currently linked free node of bin in this region.
  #[inline]
  unsafe fn unlink_in_bin(&mut self, root: NonNull<u8>, hdr: usize, bin: Bin) {
    // SAFETY: Only free blocks have initialized links. A nonempty link
    // identifies the corresponding neighbor in the same bucket.
    unsafe {
      let next = self.read_word(root, hdr + W);
      let prev = self.read_word(root, hdr + 2 * W);
      if prev == NONE {
        let Some(slot) = self.head_slot(bin) else {
          return;
        };
        slot.remove(next);
      } else {
        self.write_word(root, prev + W, next);
      }
      if next != NONE {
        self.write_word(root, next + 2 * W, prev);
      }
    }
  }

  /// Move an interior node to the front so the bounded partial-bin scan can
  /// find the enlarged block. Return the link to install in its new header.
  ///
  /// # Safety
  /// old is linked in bin with predecessor old_prev != NONE. On success the
  /// caller must install the enlarged free block at hdr in the same bin.
  #[cold]
  #[inline(never)]
  unsafe fn promote_interior(
    &mut self,
    root: NonNull<u8>,
    old: usize,
    old_prev: usize,
    hdr: usize,
    bin: Bin,
  ) -> Option<usize> {
    let slot = self.head_mut(bin)?;
    let head = *slot;
    if head == NONE {
      return None;
    }
    *slot = hdr;
    // SAFETY: The predecessor and any successor remain linked. The original
    // head is distinct from old and stays outside the enlarged extent.
    unsafe {
      let old_next = self.read_word(root, old + W);
      self.write_word(root, old_prev + W, old_next);
      if old_next != NONE {
        self.write_word(root, old_next + 2 * W, old_prev);
      }
      self.write_word(root, head + 2 * W, hdr);
    }
    Some(head)
  }

  /// Redirect the bin to an enlarged block without touching its new storage.
  /// A failed lookup leaves both the index and the live payload unchanged.
  ///
  /// # Safety
  /// old is linked in bin. On success the caller must install the enlarged
  /// free block at hdr with the returned next link before any further search.
  #[inline(always)]
  unsafe fn move_to_front(
    &mut self,
    root: NonNull<u8>,
    old: usize,
    hdr: usize,
    bin: Bin,
  ) -> Option<usize> {
    // SAFETY: All links belong to the existing free nodes. No link is
    // installed in the discarded payload before its release.
    unsafe {
      let prev = self.read_word(root, old + 2 * W);
      if prev != NONE {
        return self.promote_interior(root, old, prev, hdr, bin);
      }
      let next = self.read_word(root, old + W);
      *self.head_mut(bin)? = hdr;
      if next != NONE {
        self.write_word(root, next + 2 * W, hdr);
      }
      Some(next)
    }
  }

  /// Whether there is no free block at all. Then the last attempt has nothing to look at.
  #[inline]
  pub(crate) fn is_full(&self) -> bool {
    self.fl_bitmap == 0
  }

  /// Makes a search look at every block that could be long enough, or only at the first ones.
  #[inline]
  pub(crate) fn look_at_every_block(&mut self, every: bool) {
    self.scan_limit = if every {
      usize::MAX
    } else {
      PARTIAL_BIN_SCAN_LIMIT
    };
  }

  #[inline(always)]
  fn guaranteed_candidate(&self, search: usize) -> Option<Bin> {
    self.occupied_bin(mapping_search::<P>(search)?)
  }

  #[inline(always)]
  fn occupied_bin(&self, (fl, sl): Bin) -> Option<Bin> {
    let row = *self.sl_bitmap.as_ref().get(fl)?;
    let mask = row & (u32::MAX << sl);
    if mask != 0 {
      return Some((fl, mask.trailing_zeros() as usize));
    }
    if fl + 1 >= P::FL_COUNT {
      return None;
    }
    let higher = self.fl_bitmap & (u64::MAX << ((fl + 1) as u32));
    if higher == 0 {
      return None;
    }
    let fl = higher.trailing_zeros() as usize;
    let row = *self.sl_bitmap.as_ref().get(fl)?;
    (row != 0).then(|| (fl, row.trailing_zeros() as usize))
  }

  #[inline(always)]
  fn guaranteed_slot(&mut self, search: usize) -> Option<(HeadSlot<'_>, usize)> {
    let (fl, sl) = self.occupied_bin(mapping_search::<P>(search)?)?;
    let head = self.blocks.as_mut().get_mut(fl)?.as_mut().get_mut(sl)?;
    let hdr = *head;
    if hdr == NONE {
      return None;
    }
    let sl_row = self.sl_bitmap.as_mut().get_mut(fl)?;
    let slot = HeadSlot {
      bin: (fl, sl),
      head,
      sl_row,
      fl_bitmap: &mut self.fl_bitmap,
    };
    Some((slot, hdr))
  }

  /// # Safety
  /// root backs every free node of this index. The index stays unchanged
  /// through the search and until commit or abandonment of its result.
  #[inline]
  pub(crate) unsafe fn find_candidate(&self, root: NonNull<u8>, layout: Layout) -> Option<Carve> {
    let required = req_block_size::<P>(layout.size())?;
    let align = layout.align();
    let search = search_size::<P>(required, align).filter(|&s| s <= tlsf_max_block_size::<P>());
    // Step A. A set bitmap bit identifies a linked, initialized free header.
    if let Some(size) = search
      && let Some(bin) = self.guaranteed_candidate(size)
    {
      let hdr = self.head(bin);
      if hdr == NONE {
        return None;
      }
      // SAFETY: The selected nonempty bucket owns a free block at hdr.
      let header = unsafe { self.read_word(root, hdr) };
      if let Some(mut plan) = Carve::check_fit::<P>(root, hdr, header, required, align) {
        plan.head_bin = Some(bin);
        return Some(plan);
      }
    }

    // SAFETY: The index is unchanged on every miss, including rounding
    // overflow and an empty higher mask.
    unsafe { self.find_partial(root, required, align, search) }
  }

  /// Step B looks at the buckets whose blocks need not fit. The quick search
  /// inspects two of them, and only the first blocks of each, so it can miss
  /// a fit. The last one inspects every block that could be long enough.
  ///
  /// # Safety
  /// The root and index meet find_candidate's requirements. Both sizes
  /// are representable, or search is absent for an oversized search key.
  #[cold]
  #[inline(never)]
  unsafe fn find_partial(
    &self,
    root: NonNull<u8>,
    required: usize,
    align: usize,
    search: Option<usize>,
  ) -> Option<Carve> {
    let bin = mapping_insert::<P>(required);
    // SAFETY: Both scans follow only the initialized links of free blocks.
    unsafe {
      if let Some(plan) = self.scan_bin(root, bin, required, align) {
        return Some(plan);
      }
      if self.scan_limit == usize::MAX {
        return self.scan_bins_above(root, bin, required, align);
      }
      let other = mapping_insert::<P>(search?);
      if other == bin {
        return None;
      }
      self.scan_bin(root, other, required, align)
    }
  }

  /// # Safety
  /// root and the index meet find_candidate's requirements.
  /// bin was mapped from a representable physical size.
  #[cold]
  #[inline(never)]
  unsafe fn scan_bins_above(
    &self,
    root: NonNull<u8>,
    mut bin: Bin,
    required: usize,
    align: usize,
  ) -> Option<Carve> {
    loop {
      let next = if bin.1 + 1 < P::SL_LEN {
        (bin.0, bin.1 + 1)
      } else {
        (bin.0 + 1, 0)
      };
      bin = self.occupied_bin(next)?;
      // SAFETY: An occupied bin is one of the index.
      if let Some(plan) = unsafe { self.scan_bin(root, bin, required, align) } {
        return Some(plan);
      }
    }
  }

  /// # Safety
  /// root and the index meet find_candidate's requirements.
  /// bin was mapped from a representable physical or search size.
  #[cold]
  #[inline(never)]
  unsafe fn scan_bin(
    &self,
    root: NonNull<u8>,
    bin: Bin,
    required: usize,
    align: usize,
  ) -> Option<Carve> {
    let mut hdr = self.head(bin);
    for _ in 0..self.scan_limit {
      if hdr == NONE {
        break;
      }
      // SAFETY: Each node in the chain owns a header and next link.
      let header = unsafe { self.read_word(root, hdr) };
      if let Some(plan) = Carve::check_fit::<P>(root, hdr, header, required, align) {
        return Some(plan);
      }
      // SAFETY: This non-sentinel node is still linked.
      hdr = unsafe { self.read_word(root, hdr + W) };
    }
    None
  }

  /// # Safety
  /// The detached extent can hold both the allocation and a full free block.
  /// The initialized successor at end already has PREV_FREE_BIT set.
  #[inline(always)]
  unsafe fn split(
    &mut self,
    root: NonNull<u8>,
    hdr: usize,
    end: usize,
    flags: usize,
    required: usize,
  ) -> usize {
    let tail = hdr + required;
    // SAFETY: Both blocks have disjoint metadata and the suffix immediately
    // follows an allocated block, so it inherits no flags.
    unsafe {
      self.write_word(root, hdr, required | flags);
      self.insert(root, tail, end - tail, 0);
    }
    required - W
  }

  /// Install an allocated block and optional maximal suffix. Return the
  /// actual usable byte count, including any absorbed remainder.
  ///
  /// # Safety
  /// `[hdr, end)` is a detached extent of at least required bytes in one
  /// span, end is an initialized successor with PREV_FREE_BIT set, and
  /// flags belong to hdr.
  #[inline(always)]
  unsafe fn finish(
    &mut self,
    root: NonNull<u8>,
    hdr: usize,
    end: usize,
    flags: usize,
    required: usize,
    split_threshold: usize,
  ) -> usize {
    let size = end - hdr;
    if size - required >= split_threshold.max(tlsf_min_block_size::<P>()) {
      // SAFETY: The remainder holds a free block. Its successor still
      // follows free storage and needs no metadata change.
      unsafe { self.split(root, hdr, end, flags, required) }
    } else {
      // SAFETY: Absorbing the remainder changes only the initialized
      // successor's previous-free bit, including at the sentinel.
      unsafe {
        let successor = self.read_word(root, end);
        self.write_word(root, hdr, size | flags);
        self.write_word(root, end, successor & !PREV_FREE_BIT);
        size - W
      }
    }
  }

  /// # Safety
  /// The new allocation owns exactly usable bytes following its header.
  #[inline(always)]
  unsafe fn payload(
    &self,
    root: NonNull<u8>,
    hdr: usize,
    usable: usize,
    zeroed: bool,
  ) -> NonNull<[u8]> {
    // SAFETY: Restore and optionally zero the entire returned range,
    // including padding and absorbed slack, up to the next header.
    unsafe {
      let payload = root.byte_add(hdr + W);
      #[cfg(rarena_asan_poison)]
      if self.poison {
        restore(payload, usable);
      }
      if zeroed {
        payload.as_ptr().write_bytes(0, usable);
      }
      NonNull::slice_from_raw_parts(payload, usable)
    }
  }

  /// # Safety
  /// The caller owns the detached prefix and will initialize the following
  /// allocation at aligned_hdr. Any nonempty prefix is at least M bytes.
  #[inline(always)]
  unsafe fn install_prefix(
    &mut self,
    root: NonNull<u8>,
    hdr: usize,
    aligned_hdr: usize,
    flags: usize,
  ) -> usize {
    if hdr == aligned_hdr {
      flags
    } else {
      // SAFETY: The prefix inherits the original block's physical flags.
      // The allocation follows that free prefix and cannot be span-first.
      unsafe { self.insert(root, hdr, aligned_hdr - hdr, flags) };
      PREV_FREE_BIT
    }
  }

  /// # Safety
  /// plan describes an exclusively owned, detached extent. The word at
  /// plan.end has PREV_FREE_BIT set, even for a newly acquired span.
  #[inline]
  unsafe fn carve(
    &mut self,
    root: NonNull<u8>,
    plan: Carve,
    split_threshold: usize,
    zeroed: bool,
  ) -> NonNull<[u8]> {
    let hdr = plan.aligned_hdr;
    // SAFETY: check_fit validated the prefix before detaching the extent.
    let flags = unsafe { self.install_prefix(root, plan.hdr, hdr, plan.flags) };
    // SAFETY: check_fit proved hdr + required <= end before any mutation.
    let usable = unsafe { self.finish(root, hdr, plan.end, flags, plan.required, split_threshold) };
    // SAFETY: The allocation owns exactly these bytes up to the next header.
    unsafe { self.payload(root, hdr, usable, zeroed) }
  }

  /// # Safety
  /// plan is an unchanged find_candidate or scan_bin result from this
  /// index and root.
  #[inline]
  pub(crate) unsafe fn allocate_from_block(
    &mut self,
    root: NonNull<u8>,
    plan: Carve,
    split_threshold: usize,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: The plan covers exactly the linked candidate and excludes
    // its initialized successor. Nothing after unlink can fail.
    unsafe {
      if let Some(bin) = plan.head_bin {
        let words = self.words(root);
        let slot = self.head_slot(bin).ok_or(AllocError)?;
        slot.pop_head(words, plan.hdr);
      } else {
        self.unlink(root, plan.hdr, plan.end - plan.hdr);
      }
      Ok(self.carve(root, plan, split_threshold, zeroed))
    }
  }

  /// # Safety
  /// plan is a validated fresh span in this region whose descriptor has
  /// just committed. None of the span is currently indexed or user-owned.
  pub(crate) unsafe fn allocate_fresh(
    &mut self,
    root: NonNull<u8>,
    plan: Carve,
    split_threshold: usize,
    zeroed: bool,
  ) -> NonNull<[u8]> {
    // SAFETY: The validated span includes the sentinel word. Only fragments
    // of this first allocation will be indexed, never the initial extent.
    unsafe {
      #[cfg(rarena_asan_poison)]
      if self.poison {
        invalidate(root.byte_add(plan.hdr), plan.end - plan.hdr + W);
      }
      self.write_word(root, plan.end, PREV_FREE_BIT);
      self.carve(root, plan, split_threshold, zeroed)
    }
  }

  /// # Safety
  /// search is the representable result of search_size(required, align).
  /// The index and root are paired, and align is a power of two.
  #[inline(always)]
  unsafe fn try_allocate_guaranteed(
    &mut self,
    root: NonNull<u8>,
    search: usize,
    required: usize,
    align: usize,
    split_threshold: usize,
    zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    let words = self.words(root);
    let (slot, hdr) = self.guaranteed_slot(search)?;
    // SAFETY: The selected bin has a linked head with an initialized header.
    let header = unsafe { words.read(hdr) };
    let size = header & SIZE_MASK;
    let end = hdr + size;
    debug_assert!(size >= required);
    let min = tlsf_min_block_size::<P>();
    let aligned_hdr = if align <= P::MIN_ALIGN {
      hdr
    } else {
      // Only the low address bits matter. Since M <= 2 * MIN_ALIGN,
      // one extra alignment interval always makes a short prefix usable.
      // The payload is MIN_ALIGN-aligned, so search_size covers both pads.
      let payload = hdr + W;
      let pad = root.addr().get().wrapping_add(payload).wrapping_neg() & (align - 1);
      let prefix = if pad == 0 || pad >= min {
        pad
      } else {
        pad + align
      };
      let aligned_hdr = hdr + prefix;
      debug_assert!(align >= min && aligned_hdr + required <= end);
      aligned_hdr
    };
    let tail = aligned_hdr + required;
    let rem = end - tail;
    let min_split = split_threshold.max(min);
    let inherited = header & INHERITED;
    let usable = if rem >= min_split {
      // SAFETY: The suffix and any prefix each hold a full free block.
      // Detach the head before a prefix can overwrite its links. The
      // successor still follows free storage, even at the sentinel.
      unsafe {
        if in_bin::<P>(rem, slot.bin) {
          // The suffix takes the old head's place without changing occupancy.
          let next = words.read(hdr + W);
          *slot.head = tail;
          self.write_free(root, tail, rem, 0, next, NONE);
          if next != NONE {
            self.write_word(root, next + 2 * W, tail);
          }
          let flags = self.install_prefix(root, hdr, aligned_hdr, inherited);
          self.write_word(root, aligned_hdr, required | flags);
        } else {
          let new_bin = mapping_insert::<P>(rem);
          slot.pop_head(words, hdr);
          let flags = self.install_prefix(root, hdr, aligned_hdr, inherited);
          self.write_word(root, aligned_hdr, required | flags);
          self.insert_in_bin(root, tail, rem, 0, new_bin);
        }
      }
      required - W
    } else {
      let allocated = end - aligned_hdr;
      // SAFETY: The allocation absorbs the remainder. The initialized
      // successor can no longer use the old footer.
      unsafe {
        slot.pop_head(words, hdr);
        let flags = self.install_prefix(root, hdr, aligned_hdr, inherited);
        self.write_word(root, aligned_hdr, allocated | flags);
        let successor = self.read_word(root, end);
        self.write_word(root, end, successor & !PREV_FREE_BIT);
      }
      allocated - W
    };
    // SAFETY: The allocation excludes the prefix and any free suffix.
    Some(unsafe { self.payload(root, aligned_hdr, usable, zeroed) })
  }

  /// # Safety
  /// The standalone index missed the guaranteed-fit search. The root
  /// and sizes meet find_partial's requirements.
  #[cold]
  #[inline(never)]
  unsafe fn allocate_partial(
    &mut self,
    root: NonNull<u8>,
    required: usize,
    align: usize,
    search: Option<usize>,
    split_threshold: usize,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Both partial bins remain linked until a fit is proven.
    let plan = unsafe { self.find_partial(root, required, align, search) }.ok_or(AllocError)?;
    // SAFETY: The index and root stayed paired and unchanged through search.
    unsafe { self.allocate_from_block(root, plan, split_threshold, zeroed) }
  }

  /// # Safety
  /// root belongs to this standalone index. The layout is nonempty.
  #[inline(always)]
  unsafe fn allocate_inner(
    &mut self,
    root: NonNull<u8>,
    layout: Layout,
    split_threshold: usize,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let required = req_block_size::<P>(layout.size()).ok_or(AllocError)?;
    let align = layout.align();
    let search = if align <= P::MIN_ALIGN {
      // SAFETY: Every payload already meets MIN_ALIGN, so required suffices.
      if let Some(block) = unsafe {
        self.try_allocate_guaranteed(
          root,
          required,
          required,
          P::MIN_ALIGN,
          split_threshold,
          zeroed,
        )
      } {
        return Ok(block);
      }
      Some(required)
    } else {
      let search = search_size::<P>(required, align).filter(|&s| s <= tlsf_max_block_size::<P>());
      // SAFETY: The search key covers even the longest alignment prefix.
      if let Some(size) = search
        && let Some(block) = unsafe {
          self.try_allocate_guaranteed(root, size, required, align, split_threshold, zeroed)
        }
      {
        return Ok(block);
      }
      search
    };
    // SAFETY: No mutation occurred, even for an unrepresentable search key.
    unsafe { self.allocate_partial(root, required, align, search, split_threshold, zeroed) }
  }

  /// # Safety
  /// root belongs to this standalone index. The layout is nonempty.
  #[inline(always)]
  pub(crate) unsafe fn allocate(
    &mut self,
    root: NonNull<u8>,
    layout: Layout,
    split_threshold: usize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: The caller supplies the paired backing and a nonempty layout.
    unsafe { self.allocate_inner(root, layout, split_threshold, false) }
  }

  /// # Safety
  /// The same standalone region and layout requirements as allocate apply.
  #[inline(always)]
  pub(crate) unsafe fn allocate_zeroed(
    &mut self,
    root: NonNull<u8>,
    layout: Layout,
    split_threshold: usize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: The caller supplies the paired backing and a nonempty layout.
    unsafe { self.allocate_inner(root, layout, split_threshold, true) }
  }

  /// Detach adjacent free blocks. The caller must either publish the result
  /// or retire the entire span before the next operation.
  ///
  /// # Safety
  /// addr identifies a live nonempty allocation in this region. The caller
  /// relinquishes the complete physical payload, including any unused tail.
  #[inline]
  pub(crate) unsafe fn coalesce(
    &mut self,
    root: NonNull<u8>,
    addr: usize,
    zero_on_free: bool,
  ) -> Option<Merged> {
    let payload = addr.checked_sub(root.addr().get())?;
    let hdr = payload.checked_sub(W)?;
    // SAFETY: A live block has one initialized header immediately before it.
    let header = unsafe { self.read_word(root, hdr) };
    let size = header & SIZE_MASK;
    let mut merged = Merged {
      hdr,
      end: hdr.checked_add(size)?,
      flags: header & INHERITED,
      prev_phys: size.checked_sub(W)?,
      successor: None,
    };
    // SAFETY: The caller relinquishes the complete live payload.
    unsafe { self.release_payload(root, payload, merged.prev_phys, zero_on_free) };
    if merged.flags & PREV_FREE_BIT != 0 && merged.flags & SPAN_FIRST_BIT == 0 {
      // SAFETY: Only PREV_FREE in a non-first block permits the footer read.
      // Its value names the linked block ending exactly at hdr.
      unsafe {
        let prev = self.read_word(root, hdr - W);
        let word = self.read_word(root, prev);
        self.unlink(root, prev, word & SIZE_MASK);
        merged.hdr = prev;
        merged.flags = word & INHERITED;
      }
    }
    // SAFETY: Every block ends at an initialized header. The sentinel's
    // FREE_BIT is always clear, so this cannot cross into the next span.
    unsafe {
      let next = self.read_word(root, merged.end);
      if next & FREE_BIT != 0 {
        let next_size = next & SIZE_MASK;
        self.unlink(root, merged.end, next_size);
        merged.end += next_size;
      } else {
        merged.successor = Some(next);
      }
    }
    Some(merged)
  }

  /// # Safety
  /// merged is the unpublished result of coalesce in this same region.
  #[inline]
  pub(crate) unsafe fn publish(&mut self, root: NonNull<u8>, merged: Merged) {
    // SAFETY: A live successor or sentinel is unchanged since coalescing.
    // After absorbing a right neighbor its successor already follows free storage.
    unsafe {
      if let Some(successor) = merged.successor {
        self.write_word(root, merged.end, successor | PREV_FREE_BIT);
      }
      self.insert(root, merged.hdr, merged.end - merged.hdr, merged.flags);
    }
  }

  /// Return the full payload length, including any absorbed remainder.
  ///
  /// # Safety
  /// root backs this index and addr is the start of a live, exclusively
  /// owned allocation in it. Its header must remain stable during the read.
  #[inline(always)]
  pub(crate) unsafe fn usable_len(&self, root: NonNull<u8>, addr: usize) -> usize {
    let hdr = addr - root.addr().get() - W;
    // SAFETY: The initialized header immediately precedes the live payload.
    let header = unsafe { self.read_word(root, hdr) };
    (header & SIZE_MASK) - W
  }

  /// # Safety
  /// root backs this standalone arena. The caller relinquishes the entire
  /// live, exclusively owned allocation starting at addr.
  #[inline]
  pub(crate) unsafe fn deallocate(&mut self, root: NonNull<u8>, addr: usize, zero_on_free: bool) {
    let payload = addr - root.addr().get();
    let hdr = payload - W;
    // SAFETY: Every live payload follows its initialized physical header.
    let header = unsafe { self.read_word(root, hdr) };
    let size = header & SIZE_MASK;
    let end = hdr + size;
    // SAFETY: The caller surrenders the full payload before any reuse. Its
    // end is an initialized successor, possibly the permanent sentinel.
    let next = unsafe {
      self.release_payload(root, payload, size - W, zero_on_free);
      self.read_word(root, end)
    };

    let (start, total, flags) = if header & INHERITED == PREV_FREE_BIT {
      // SAFETY: PREV_FREE in a non-first block grants a footer read. Its
      // value names the linked free block ending exactly at this header.
      unsafe {
        let prev = self.read_word(root, hdr - W);
        let prev_word = self.read_word(root, prev);
        let prev_size = prev_word & SIZE_MASK;
        let raw = (usize::BITS - 1 - prev_size.leading_zeros()) as usize;
        let combined = prev_size + size;
        let flags = prev_word & INHERITED;
        if next & FREE_BIT == 0 && same_bin_from_raw::<P>(prev_size, combined, raw) {
          let prev_back = self.read_word(root, prev + 2 * W);
          if prev_back == NONE {
            // A stationary head retains both links.
            self.write_word(root, prev, combined | flags | FREE_BIT);
            self.write_word(root, end - W, prev);
          } else {
            let prev_bin = bin_from_raw::<P>(prev_size, raw);
            let Some(link) = self.promote_interior(root, prev, prev_back, prev, prev_bin) else {
              return;
            };
            self.write_free(root, prev, combined, flags, link, NONE);
          }
          self.write_word(root, end, next | PREV_FREE_BIT);
          return;
        }
        self.unlink_in_bin(root, prev, bin_from_raw::<P>(prev_size, raw));
        (prev, combined, flags)
      }
    } else {
      (hdr, size, header & INHERITED)
    };

    // SAFETY: The sentinel cannot be free. A free successor is linked and
    // its own successor already has PREV_FREE_BIT set. Otherwise the header
    // we read above must now grant access to the new footer.
    unsafe {
      if next & FREE_BIT != 0 {
        let next_size = next & SIZE_MASK;
        let raw = (usize::BITS - 1 - next_size.leading_zeros()) as usize;
        let next_bin = bin_from_raw::<P>(next_size, raw);
        let merged_total = total + next_size;
        if same_bin_from_raw::<P>(next_size, merged_total, raw) {
          let Some(link) = self.move_to_front(root, end, start, next_bin) else {
            return;
          };
          self.write_free(root, start, merged_total, flags, link, NONE);
        } else {
          let merged_bin = mapping_insert::<P>(merged_total);
          self.unlink_in_bin(root, end, next_bin);
          self.insert_in_bin(root, start, merged_total, flags, merged_bin);
        }
      } else {
        self.write_word(root, end, next | PREV_FREE_BIT);
        self.insert(root, start, total, flags);
      }
    }
  }

  /// A miss leaves every byte of the old allocation intact for relocation.
  ///
  /// # Safety
  /// addr identifies an exclusively owned block in this region fitting old.
  /// Both layouts are nonempty, with the size relation required by kind.
  #[allow(
    clippy::too_many_arguments,
    reason = "The backend stores the three hot options inline"
  )]
  #[inline(always)]
  pub(crate) unsafe fn resize_in_place(
    &mut self,
    root: NonNull<u8>,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
    split_threshold: usize,
    in_place_grow: bool,
    zero_on_free: bool,
  ) -> Option<NonNull<[u8]>> {
    if addr & (new.align() - 1) != 0 {
      return None;
    }
    let payload = addr.checked_sub(root.addr().get())?;
    let hdr = payload.checked_sub(W)?;
    // SAFETY: The live allocation has an initialized header at hdr.
    let header = unsafe { self.read_word(root, hdr) };
    let size = header & SIZE_MASK;
    let mut usable = size.checked_sub(W)?;

    if kind == Resize::Shrink {
      let required = req_block_size::<P>(new.size())?;
      let rem = size.checked_sub(required)?;
      if rem >= split_threshold.max(tlsf_min_block_size::<P>()) {
        let tail = hdr.checked_add(required)?;
        let next = hdr.checked_add(size)?;
        // SAFETY: next can be the span's sentinel, which is never free.
        let successor = unsafe { self.read_word(root, next) };
        let next_size = successor & SIZE_MASK;
        let free = successor & FREE_BIT != 0;
        let end = if free {
          next.checked_add(next_size)?
        } else {
          next
        };
        let new_size = end - tail;
        // SAFETY: The existing free links are outside the live payload. Resolve
        // the final fallible lookup before releasing any bytes of that payload.
        // A free successor's own successor already follows free storage.
        unsafe {
          let replacement = if free {
            let raw = (usize::BITS - 1 - next_size.leading_zeros()) as usize;
            let next_bin = bin_from_raw::<P>(next_size, raw);
            if same_bin_from_raw::<P>(next_size, new_size, raw) {
              Some(self.move_to_front(root, next, tail, next_bin)?)
            } else {
              self.unlink_in_bin(root, next, next_bin);
              None
            }
          } else {
            self.write_word(root, next, successor | PREV_FREE_BIT);
            None
          };
          // The retained range ends at tail. Scrub only the discarded bytes
          // while they are accessible and before installing the new metadata.
          self.release_payload(root, tail, rem, zero_on_free);
          self.write_word(root, hdr, required | (header & INHERITED));
          if let Some(link) = replacement {
            self.write_free(root, tail, new_size, 0, link, NONE);
          } else {
            self.insert(root, tail, new_size, 0);
          }
          usable = required - W;
        }
      }
    } else if new.size() > usable {
      // Growing within the existing payload skips this entire successor path.
      if !in_place_grow {
        return None;
      }
      let required = req_block_size::<P>(new.size())?;
      let next = hdr.checked_add(size)?;
      // SAFETY: The next word is an initialized header or the end sentinel.
      let successor = unsafe { self.read_word(root, next) };
      if successor & FREE_BIT == 0 {
        return None;
      }
      let next_size = successor & SIZE_MASK;
      let total = size.checked_add(next_size)?;
      if total < required {
        return None;
      }
      let end = hdr.checked_add(total)?;
      // SAFETY: Both blocks together fit the new request and end at a
      // valid successor. No further fallible work remains after unlink.
      unsafe {
        self.unlink(root, next, next_size);
        usable = self.finish(
          root,
          hdr,
          end,
          header & INHERITED,
          required,
          split_threshold,
        );
        #[cfg(rarena_asan_poison)]
        if self.poison {
          restore(root.byte_add(payload), usable);
        }
      }
    }

    // SAFETY: This exact payload is now owned by the resized allocation.
    // grow_zeroed starts at the caller's fitting size, even on a same-block
    // hit where some or all of the tail was previously accessible.
    let block = unsafe {
      let ptr = root.byte_add(payload);
      if kind == Resize::GrowZeroed {
        ptr
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, usable - old.size());
      }
      NonNull::slice_from_raw_parts(ptr, usable)
    };
    Some(block)
  }

  /// Count free blocks only on demand. Each set bit names a nonempty list,
  /// and every maximal free block belongs to exactly one such list.
  ///
  /// # Safety
  /// root is the live backing of this index, held stable throughout the walk.
  pub(crate) unsafe fn stats(
    &self,
    root: NonNull<u8>,
    active_spans: usize,
    empty_cached_spans: usize,
    empty_span_cache_limit: usize,
  ) -> TlsfStats {
    let mut stats = TlsfStats {
      active_spans,
      empty_cached_spans,
      empty_span_cache_limit,
      ..TlsfStats::default()
    };
    let mut rows = self.fl_bitmap;
    while rows != 0 {
      let fl = rows.trailing_zeros() as usize;
      rows &= rows - 1;
      let mut bits = self.row_bits(fl);
      while bits != 0 {
        let sl = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        let mut hdr = self.head((fl, sl));
        while hdr != NONE {
          // SAFETY: Each free node owns both its header and initialized next
          // link. The sum of their disjoint sizes is bounded by the region.
          unsafe {
            let size = self.read_word(root, hdr) & SIZE_MASK;
            stats.free_blocks += 1;
            stats.free_bytes += size;
            stats.largest_free_block_bytes = stats.largest_free_block_bytes.max(size);
            hdr = self.read_word(root, hdr + W);
          }
        }
      }
    }
    stats
  }
}

// Composite spans share one free index. A cached span is still a single
// indexed free block. Its descriptor also links it into the eviction list.
use core::marker::PhantomData;

use super::{
  config::Config,
  granule::{DESC_NONE, DescriptorPool, GranulePool, Span, TagMode},
  math::{bytes_to_granules_ceil, granule_size, granules_to_bytes},
  options::TlsfOptions,
};

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SpanState {
  Active,
  EmptyCached,
  Retired,
}

#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub(crate) struct TlsfSpanMeta {
  pub(crate) span: Span,
  pub(crate) first_hdr_off: usize,
  pub(crate) sentinel_off: usize,
  pub(crate) live_allocs: usize,
  pub(crate) prev: u32,
  pub(crate) next: u32,
  pub(crate) cache_state: SpanState,
}

const _: () = {
  assert!(size_of::<TlsfSpanMeta>() == 64);
  assert!(align_of::<TlsfSpanMeta>() == 64);
};

/// Where the spans of a composite lie.
#[derive(Clone, Copy)]
pub(crate) struct SpanWindow {
  pub(crate) root: NonNull<u8>,
  pub(crate) usable_len: usize,
  /// The offset of the first granule that can belong to a span.
  pub(crate) first: usize,
  pub(crate) page_shift: u32,
}

impl SpanWindow {
  /// Whether a span of `count` granules holds a block of `layout`, wherever the span begins.
  fn always_holds<P: TlsfProfile>(self, count: u32, layout: Layout) -> bool {
    // Every granule is as good as the first one for an alignment up to that of a granule.
    layout.align() <= granule_size(self.page_shift)
      && granules_to_bytes(count, self.page_shift)
        .and_then(|bytes| self.first.checked_add(bytes))
        .and_then(|end| SpanBounds::new::<P>(self.root, self.usable_len, self.first, end).ok())
        .and_then(|bounds| Carve::fresh::<P>(self.root, bounds, layout))
        .is_some()
  }

  /// The length of the next span for `layout`, in granules, where `full` is the configured one and
  /// `free` granules are free.
  ///
  /// If the pool has no run of that length, a span is as short as a huge span for this block alone
  /// would be, and small blocks can use what is left of it. `None` if the block does not fit into such
  /// a span, or not even into one of full length: then it is better off alone.
  pub(crate) fn next_len<P: TlsfProfile>(
    self,
    full: u32,
    layout: Layout,
    free: u32,
    has_run: impl FnOnce(u32) -> bool,
  ) -> Option<u32> {
    let alone = bytes_to_granules_ceil(layout.size(), self.page_shift)?;
    // A full arena comes here for each block that it refuses.
    if alone > free {
      return None;
    }
    // Where a span begins decides about a stricter alignment. The transaction finds out.
    let overaligned = layout.align() > granule_size(self.page_shift);
    if !overaligned && !self.always_holds::<P>(full, layout) {
      return None;
    }
    if has_run(full) {
      return Some(full);
    }
    (alone < full && self.always_holds::<P>(alone, layout)).then_some(alone)
  }
}

/// TLSF over spans of a granule pool.
pub struct SpanTlsf<P: TlsfProfile, C> {
  core: TlsfCore<P>,
  descriptors: DescriptorPool<TlsfSpanMeta>,
  root: NonNull<u8>,
  usable_len: usize,
  span_granules: u32,
  live_allocs: usize,
  active_spans: usize,
  /// The active spans that are shorter than `span_granules`.
  short_spans: usize,
  empty_span_list: u32,
  empty_spans_cached: usize,
  options: TlsfOptions,
  zero_on_free: bool,
  _config: PhantomData<C>,
}

impl<P: TlsfProfile, C: Config> SpanTlsf<P, C> {
  /// # Safety
  /// The caller assigns the fresh, zeroed directory exclusively to this
  /// engine and keeps the pool and backing alive for its entire lifetime.
  /// All subsequent calls must pair this engine with that same pool.
  /// Manual poisoning requires an owned backing.
  pub(crate) unsafe fn new(
    pool: &mut GranulePool<C>,
    directory: usize,
    options: TlsfOptions,
    zero_on_free: bool,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Result<Self, InitError> {
    let span_granules = options.span_granules::<P>(C::GRANULE_SHIFT)?;
    // The composite owner also budgets for the other engines sharing the pool.
    if span_granules > pool.num_span_granules() {
      return Err(InitError::CapacityTooSmall);
    }
    let usable_len = granules_to_bytes(pool.num_data_granules(), C::GRANULE_SHIFT)
      .and_then(|bytes| bytes.checked_add(pool.metadata_bytes()))
      .ok_or(InitError::ExceedsMaxGranules)?;
    Ok(Self {
      core: TlsfCore::new(
        #[cfg(rarena_asan_poison)]
        poison,
      ),
      // SAFETY: The caller exclusively assigned this directory. PageMap
      // entries reserve 29 ID bits for TLSF spans.
      descriptors: unsafe { DescriptorPool::new(pool, directory, 1 << 29)? },
      // SAFETY: The nonempty prefix begins at the region's usable root.
      root: unsafe { pool.ptr_at(0) },
      usable_len,
      span_granules,
      live_allocs: 0,
      active_spans: 0,
      short_spans: 0,
      empty_span_list: DESC_NONE,
      empty_spans_cached: 0,
      options,
      zero_on_free,
      _config: PhantomData,
    })
  }

  #[inline]
  pub(crate) fn live_allocs(&self) -> usize {
    self.live_allocs
  }

  #[inline]
  pub(crate) fn descriptor_bytes(&self) -> usize {
    granules_to_bytes(self.descriptors.meta_granules(), C::GRANULE_SHIFT).unwrap_or(0)
  }

  /// Allocates from an existing span if any candidate fits, without acquiring a fresh span.
  #[inline(always)]
  fn allocate_existing(
    &mut self,
    pool: &GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Option<Result<NonNull<[u8]>, AllocError>> {
    // SAFETY: Every bucket points into a retained span of this region.
    let plan = unsafe { self.core.find_candidate(self.root, layout) }?;
    let Some(id) = pool.tlsf_span_id(plan.hdr) else {
      return Some(Err(AllocError));
    };
    // SAFETY: The plan is unchanged since the search. Resolve the checked
    // head slot before changing the descriptor or the cache links.
    let block = match unsafe {
      self
        .core
        .allocate_from_block(self.root, plan, self.options.split_threshold(), zeroed)
    } {
      Ok(block) => block,
      Err(err) => return Some(Err(err)),
    };
    // SAFETY: A linked free block belongs to a Live descriptor. The full
    // fit was checked while that block was still linked.
    let cached_links = {
      let meta = unsafe { self.descriptors.get_mut_const::<C>(id) };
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
        // SAFETY: Each present link names another Live cache member.
        unsafe { self.descriptors.get_mut_const::<C>(prev) }.next = next;
      }
      if next != DESC_NONE {
        // SAFETY: The successor is still linked and Live.
        unsafe { self.descriptors.get_mut_const::<C>(next) }.prev = prev;
      }
      self.empty_spans_cached -= 1;
      self.active_spans += 1;
    }
    self.live_allocs += 1;
    Some(Ok(block))
  }

  /// The outer allocator handles empty layouts and admission.
  #[inline]
  pub(crate) fn allocate(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    match self.allocate_existing(pool, layout, zeroed) {
      Some(result) => result,
      None => self.acquire_fresh(pool, layout, zeroed),
    }
  }

  /// `allocate` with a look at every free block of the spans that could hold this one.
  #[cold]
  #[inline(never)]
  pub(crate) fn allocate_anywhere(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if self.core.is_full() {
      return Err(AllocError);
    }
    self.core.look_at_every_block(true);
    let block = self
      .allocate_existing(pool, layout, zeroed)
      .unwrap_or(Err(AllocError));
    self.core.look_at_every_block(false);
    block
  }

  /// Whether no span has a free block.
  #[inline]
  pub(crate) fn is_full(&self) -> bool {
    self.core.is_full()
  }

  #[cold]
  fn acquire_fresh(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let root = self.root;
    let window = SpanWindow {
      root,
      usable_len: self.usable_len,
      first: pool.metadata_bytes(),
      page_shift: C::GRANULE_SHIFT,
    };
    let count = window
      .next_len::<P>(
        self.span_granules,
        layout,
        pool.free_granule_count(),
        |count| pool.find_span(count).is_some(),
      )
      .ok_or(AllocError)?;
    let (_, (_, plan)) = self.descriptors.acquire(
      pool,
      count,
      granule_size(C::GRANULE_SHIFT),
      TagMode::TlsfSpan,
      |span| {
        let end = span.offset.checked_add(span.bytes).ok_or(AllocError)?;
        let bounds =
          SpanBounds::new::<P>(root, self.usable_len, span.offset, end).map_err(|_| AllocError)?;
        let plan = Carve::fresh::<P>(root, bounds, layout).ok_or(AllocError)?;
        Ok((bounds, plan))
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
    )?;
    self.active_spans += 1;
    self.short_spans += usize::from(count < self.span_granules);
    self.live_allocs += 1;
    // SAFETY: This span was acquired exclusively and its complete carve
    // plan validated before the transaction's single descriptor write.
    Ok(unsafe {
      self
        .core
        .allocate_fresh(root, plan, self.options.split_threshold(), zeroed)
    })
  }

  /// # Safety
  /// addr is the start of a live, exclusively owned TLSF block in this region.
  pub(crate) unsafe fn usable_len(&self, addr: usize) -> usize {
    // SAFETY: The live block keeps its span backed by this engine's root.
    unsafe { self.core.usable_len(self.root, addr) }
  }

  /// # Safety
  /// addr identifies an exclusively owned TLSF block in this region.
  /// The nonempty layouts satisfy the allocator contract for kind.
  #[inline]
  pub(crate) unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Physical ownership stays in the same span on success. A miss
    // leaves the block untouched for relocation by the calling view.
    unsafe {
      self.core.resize_in_place(
        self.root,
        addr,
        old,
        new,
        kind,
        self.options.split_threshold(),
        self.options.in_place_grow(),
        self.zero_on_free,
      )
    }
  }

  /// # Safety
  /// `id` came from `PageMapEntry::TlsfSpan(id)` for the complete, live TLSF allocation at `addr`.
  #[inline]
  pub(crate) unsafe fn deallocate_with_id(
    &mut self,
    pool: &mut GranulePool<C>,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: The live payload is ours again. Detach any free neighbors
    // before deciding whether to return the entire span to the pool.
    let Some(merged) = (unsafe { self.core.coalesce(self.root, addr, self.zero_on_free) }) else {
      return 0;
    };
    let previous = merged.prev_phys;
    self.live_allocs -= 1;
    // SAFETY: The page map names the Active owner of the relinquished block.
    let meta = unsafe { self.descriptors.get_mut_const::<C>(id) };
    meta.live_allocs -= 1;
    if meta.live_allocs != 0 {
      // SAFETY: Other allocations still keep this span in the index.
      unsafe { self.core.publish(self.root, merged) };
      return previous;
    }

    #[cfg(test)]
    {
      assert_eq!(merged.hdr, meta.first_hdr_off);
      assert_eq!(merged.end, meta.sentinel_off);
    }
    self.active_spans -= 1;
    // A short span goes back at once: next to its neighbours, it can become a run of full length.
    if meta.span.count == self.span_granules
      && self.empty_spans_cached < self.options.empty_span_cache_limit()
    {
      // SAFETY: Coalescing the final allocation detached the entire span.
      unsafe { self.core.publish(self.root, merged) };
      meta.cache_state = SpanState::EmptyCached;
      meta.next = self.empty_span_list;
      if self.empty_span_list != DESC_NONE {
        // SAFETY: The previous head is a distinct Live cached descriptor.
        unsafe { self.descriptors.get_mut_const::<C>(self.empty_span_list) }.prev = id;
      }
      self.empty_span_list = id;
      self.empty_spans_cached += 1;
    } else {
      // No free block from this span is linked, even transiently.
      self.retire(pool, id);
    }
    previous
  }

  /// # Safety
  /// The caller relinquishes the complete, live TLSF allocation at addr.
  #[cfg(test)]
  pub(crate) unsafe fn deallocate(&mut self, pool: &mut GranulePool<C>, addr: usize) -> usize {
    let Some(id) = pool.tlsf_span_id(addr.wrapping_sub(pool.root_addr())) else {
      return 0;
    };
    // SAFETY: `id` came from `PageMapEntry::TlsfSpan(id)` for this live allocation.
    unsafe { self.deallocate_with_id(pool, id, addr) }
  }

  // Only cached, Live descriptors are passed here. Search can choose any
  // cached span, so reactivation must unlink in constant time even off-head.
  fn unlink_cached(&mut self, id: u32) {
    // SAFETY: The descriptor is Live until it has left both indexes.
    let meta = unsafe { self.descriptors.get_mut(id) };
    let (prev, next) = (meta.prev, meta.next);
    meta.prev = DESC_NONE;
    meta.next = DESC_NONE;
    if prev == DESC_NONE {
      self.empty_span_list = next;
    } else {
      // SAFETY: Each present link names another Live cache member.
      unsafe { self.descriptors.get_mut(prev) }.next = next;
    }
    if next != DESC_NONE {
      // SAFETY: The successor is still linked and Live.
      unsafe { self.descriptors.get_mut(next) }.prev = prev;
    }
    self.empty_spans_cached -= 1;
  }

  // Neither the free index nor the cache may refer to the span at this point.
  fn retire(&mut self, pool: &mut GranulePool<C>, id: u32) -> usize {
    // SAFETY: This is the final typed access to the detached, Live descriptor.
    let meta = unsafe { self.descriptors.get_mut(id) };
    meta.cache_state = SpanState::Retired;
    let span = meta.span;
    self.short_spans -= usize::from(span.count < self.span_granules);
    #[cfg(rarena_asan_poison)]
    if self.core.poison {
      // SAFETY: Every byte of this empty span goes back to the underlying pool.
      unsafe { restore(self.root.byte_add(span.offset), span.bytes) };
    }
    pool.release_span(span.start, span.count);
    // SAFETY: The map, cache and TLSF buckets can no longer reach this ID.
    unsafe { self.descriptors.retire_id(id) };
    span.bytes
  }

  fn drain_to(&mut self, pool: &mut GranulePool<C>, limit: usize) -> usize {
    let mut bytes = 0;
    while self.empty_spans_cached > limit {
      let id = self.empty_span_list;
      self.unlink_cached(id);
      // SAFETY: This detached cache member stays Live through removal of
      // its single, maximal free block from the shared TLSF index.
      unsafe {
        let meta = self.descriptors.get(id);
        #[cfg(test)]
        {
          assert_eq!(meta.cache_state, SpanState::EmptyCached);
          assert_eq!(meta.live_allocs, 0);
        }
        self.core.unlink(
          self.root,
          meta.first_hdr_off,
          meta.sentinel_off - meta.first_hdr_off,
        );
      }
      bytes += self.retire(pool, id);
    }
    bytes
  }

  pub(crate) fn set_empty_span_cache_limit(
    &mut self,
    pool: &mut GranulePool<C>,
    limit: usize,
  ) -> usize {
    let old = self.options.empty_span_cache_limit();
    self.options.set_empty_span_cache_limit(limit);
    self.drain_to(pool, limit);
    old
  }

  /// Whether a purge would give a span back.
  #[inline]
  pub(crate) fn has_empty_spans(&self) -> bool {
    self.empty_spans_cached != 0
  }

  pub(crate) fn purge_to_pool(&mut self, pool: &mut GranulePool<C>) -> usize {
    self.drain_to(pool, 0)
  }

  pub(crate) fn stats(&self) -> TlsfStats {
    // SAFETY: Every linked node remains backed by a retained span.
    let stats = unsafe {
      self.core.stats(
        self.root,
        self.active_spans,
        self.empty_spans_cached,
        self.options.empty_span_cache_limit(),
      )
    };
    TlsfStats {
      short_spans: self.short_spans,
      ..stats
    }
  }

  #[cfg(test)]
  pub(crate) fn descriptors_mut(&mut self) -> &mut DescriptorPool<TlsfSpanMeta> {
    &mut self.descriptors
  }
}

/// Measure one allocate/free cycle in a scratch span of 4 KiB granules.
///
/// The first count measures free-list insertions and removals by observing
/// bucket heads after each mutation. Each list in this isolated index has
/// at most one node, so a changed head records every such operation. Search
/// cost is excluded. The second count measures TLSF ownership tag transitions
/// in the actual page map, excluding stores to free-run boundaries.
/// Returns two zeros if the scratch span cannot be built or exercised.
#[cfg(feature = "std")]
#[doc(hidden)]
pub fn measure_tlsf_vs_pagemap_ops(granules: u32) -> (usize, usize) {
  use super::{
    engine::Tlsf,
    granule::{MetadataLayout, NO_DRAWERS},
    options::{BackingKind, MemoryOptions, NoMetrics},
    region::Region,
  };

  const SHIFT: u32 = 12;

  struct Measured;
  impl Config for Measured {
    type Engines = Tlsf;
    type Metrics = NoMetrics;
    const GRANULE_SHIFT: u32 = SHIFT;
  }

  fn observe_heads<T>(
    index: &mut TlsfCore<FullTlsf>,
    steps: &mut usize,
    operation: impl FnOnce(&mut TlsfCore<FullTlsf>) -> T,
  ) -> T {
    let heads = index.blocks;
    let result = operation(index);
    for (&before, &after) in heads.iter().flatten().zip(index.blocks.iter().flatten()) {
      if before != after {
        // A suffix can replace its parent in the same bin. Count both
        // the removal of the old block and the insertion of the new one.
        *steps += usize::from(before != NONE) + usize::from(after != NONE);
      }
    }
    result
  }

  fn sample(granules: u32) -> Option<(usize, usize)> {
    type Pool = GranulePool<Measured>;
    let bytes = granules_to_bytes(granules, SHIFT)?;
    if bytes.checked_sub(FullTlsf::MIN_ALIGN)? > tlsf_max_block_size::<FullTlsf>() {
      return None;
    }
    // Reserve spare space for the prefix and a free suffix. A single engine
    // directory plus links and map take less than 16 bytes per granule.
    let total = granules
      .checked_add(granules.div_ceil(256))?
      .checked_add(1)?;
    let opts = MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(granules_to_bytes(total, SHIFT)?);
    let mut region = Region::try_new(opts, granule_size(SHIFT)).ok()?;
    let prefix = MetadataLayout::for_granules(SHIFT, region.usable_len, 1, NO_DRAWERS).ok()?;
    region.initialize(prefix.metadata_bytes, opts).ok()?;
    let root = region.usable_base;
    // SAFETY: The scratch region is private to this call, aligned, checked
    // against this layout and initialized before installing the pool.
    let mut pool = unsafe {
      Pool::new(
        root,
        prefix,
        #[cfg(rarena_asan_poison)]
        false,
      )
    };
    let span = pool.alloc_granules_aligned(granules, granule_size(SHIFT), TagMode::TlsfSpan(0))?;
    let end = span.offset.checked_add(span.bytes)?;
    let bounds = SpanBounds::new::<FullTlsf>(root, region.usable_len, span.offset, end).ok()?;
    let observed = |pool: &Pool, tag| {
      (span.offset..end)
        .step_by(granule_size(SHIFT))
        .filter(|&off| pool.tlsf_span_id(off) == tag)
        .count()
    };
    let installed = observed(&pool, Some(0));

    // Isolate the TLSF index from the granule work. No production primitive
    // carries counters. The scratch span is the only extent in this index.
    // SAFETY: The checked span is exclusively owned and remains valid for
    // every operation below, including all its metadata and the sentinel.
    let mut index = unsafe {
      TlsfCore::<FullTlsf>::standalone(
        root,
        bounds,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    let mut steps = 0;
    let measured = (|| {
      // SAFETY: The search examines the freshly initialized free block.
      let plan = unsafe { index.find_candidate(root, Layout::new::<u8>()) }?;
      // SAFETY: No mutation occurred between search and carve.
      let block = observe_heads(&mut index, &mut steps, |index| unsafe {
        index.allocate_from_block(root, plan, 0, false)
      })
      .ok()?;
      let addr = block.cast::<u8>().addr().get();
      // SAFETY: The sole allocation is relinquished in its entirety.
      let merged = observe_heads(&mut index, &mut steps, |index| unsafe {
        index.coalesce(root, addr, false)
      })?;
      if merged.hdr != bounds.first_header || merged.end != bounds.end_sentinel {
        return None;
      }
      // SAFETY: The detached run covers the complete original block.
      observe_heads(&mut index, &mut steps, |index| unsafe {
        index.publish(root, merged)
      });
      // SAFETY: The preceding publication indexed that same block exactly once.
      observe_heads(&mut index, &mut steps, |index| unsafe {
        index.unlink(root, bounds.first_header, bounds.initial_size)
      });
      Some(steps)
    })();
    #[cfg(rarena_asan_poison)]
    if index.poison {
      // SAFETY: The index will no longer be used, including on an early miss.
      unsafe { restore(root.byte_add(span.offset), span.bytes) };
    }
    pool.release_span(span.start, span.count);
    let cleared = observed(&pool, None);
    Some((measured?, installed + cleared))
  }

  sample(granules).unwrap_or_default()
}

#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) use tests::{verify_composite_invariants, verify_standalone_invariants};
