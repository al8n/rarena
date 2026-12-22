//! Compile-time profile configurations for `mem` allocator engines.

use core::{
  marker::PhantomData,
  mem::{align_of, size_of},
};

use super::{
  math::{checked_align_up, granule_size, is_valid_page_shift},
  sealed,
};

/// Maximum number of size classes supported by a [`SizeClassTable`].
pub const MAX_SLAB_CLASSES: usize = 64;

/// Minimum guaranteed payload alignment in bytes for slab allocations (`align_of::<usize>()`).
pub const MIN_GUARANTEED_ALIGN: usize = align_of::<usize>();

/// Sentinel stored in `LUT_SMALL` when a request size has no fitting class in the table.
pub(crate) const LUT_NONE: u8 = u8::MAX;

/// Minimum supported `SMALL_MAX_SHIFT` (`16` B maximum small slot).
pub(crate) const MIN_SMALL_MAX_SHIFT: u32 = 4;

/// Returns `true` if `small_max_shift` lies in `4..page_shift` with a valid `page_shift`.
#[inline]
pub(crate) const fn is_valid_small_max_shift(small_max_shift: u32, page_shift: u32) -> bool {
  is_valid_page_shift(page_shift)
    && small_max_shift >= MIN_SMALL_MAX_SHIFT
    && small_max_shift < page_shift
}

/// Declarative size-class table for [`LocalSlabArena`](super::LocalSlabArena).
///
/// This is the only user-implementable slab configuration trait. It exposes only a compile-time
/// slice of slot sizes — zero methods and zero runtime callbacks — and is validated at compile
/// time against `PAGE_SHIFT`, `SMALL_MAX_SHIFT`, and the selected [`FreeTracker`].
///
/// Invalid tables fail to compile during monomorphization:
///
/// ```compile_fail
/// use core::mem::MaybeUninit;
/// use rarena_allocator::mem::{IntrusiveFreelist, LocalSlabArena, Options, SizeClassTable};
///
/// struct BadClasses;
/// impl SizeClassTable for BadClasses {
///   const SLOTS: &'static [usize] = &[64, 1024];
/// }
///
/// let mut buf = [MaybeUninit::<u8>::uninit(); 16 * 1024];
/// let _ = LocalSlabArena::<BadClasses, IntrusiveFreelist, 12, 11>::try_from_slice(
///   &mut buf,
///   Options::new(),
/// );
/// ```
pub trait SizeClassTable: 'static {
  /// Strictly increasing slot sizes in bytes (`1..=64` classes), each `>= size_of::<usize>()`,
  /// a multiple of [`MIN_GUARANTEED_ALIGN`], with `SLOTS[last] == (1 << SMALL_MAX_SHIFT)`.
  const SLOTS: &'static [usize];
}

/// Sealed compile-time slot-tracking strategy for [`LocalSlabArena`](super::LocalSlabArena).
pub trait FreeTracker: sealed::Sealed + 'static {
  /// Whether this tracker uses the hierarchical 1/2/3-level bitmap layout (`true`)
  /// or the intrusive page-relative freelist (`false`).
  #[doc(hidden)]
  const IS_BITMAP: bool;
}

/// Zero-overhead intrusive freelist tracker with lazy bump allocation and LIFO slot reuse.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct IntrusiveFreelist;

impl sealed::Sealed for IntrusiveFreelist {}

impl FreeTracker for IntrusiveFreelist {
  const IS_BITMAP: bool = false;
}

/// Hierarchical 1/2/3-level bitmap tracker keeping cold slots untouched during allocation and
/// deallocation.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct BitmapTracker;

impl sealed::Sealed for BitmapTracker {}

impl FreeTracker for BitmapTracker {
  const IS_BITMAP: bool = true;
}

/// Standard 36-class geometric size-class table (`8 B` to `8,192 B`, `SMALL_MAX_SHIFT = 13`).
///
/// Domain-scoped internal waste bounds (size-only):
/// - `1..=8 B`: at most `700%` over request (`87.5%` over slot) at `1 -> 8`.
/// - `9..=64 B`: at most `77.78%` over request (`43.75%` over slot) at `9 -> 16`.
/// - `65..=8,192 B`: at most `24.97%` over request (`19.98%` over slot) at `4,097 -> 5,120`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct GeometricClasses;

impl SizeClassTable for GeometricClasses {
  const SLOTS: &'static [usize] = &[
    8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448, 512, 640,
    768, 896, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096, 5120, 6144, 7168, 8192,
  ];
}

/// 32-bit 40-class geometric size-class table (`4 B` to `8,192 B`, `SMALL_MAX_SHIFT = 13`).
///
/// Extends [`GeometricClasses`] with `4`-byte granularity classes below `32 B` on 32-bit targets
/// while preserving the `24.97%` maximum waste bound across `65..=8,192 B`.
#[cfg(target_pointer_width = "32")]
#[cfg_attr(docsrs, doc(cfg(target_pointer_width = "32")))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct GeometricClasses32;

#[cfg(target_pointer_width = "32")]
impl SizeClassTable for GeometricClasses32 {
  const SLOTS: &'static [usize] = &[
    4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384,
    448, 512, 640, 768, 896, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096, 5120, 6144,
    7168, 8192,
  ];
}

/// Platform-selected default [`SizeClassTable`] (`GeometricClasses` on 64-bit targets,
/// `GeometricClasses32` on 32-bit targets).
#[cfg(target_pointer_width = "64")]
pub type DefaultSlabClasses = GeometricClasses;

/// Platform-selected default [`SizeClassTable`] (`GeometricClasses` on 64-bit targets,
/// `GeometricClasses32` on 32-bit targets).
#[cfg(target_pointer_width = "32")]
pub type DefaultSlabClasses = GeometricClasses32;

/// Hierarchical bitmap tier selected at compile time from a class's slot capacity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum BitmapTier {
  /// `1..=64` slots: inline `l2: u64` in `SlabMeta`, `data_origin = 0`.
  TierA = 0,
  /// `65..=4,096` slots: inline `l1: u64` in `SlabMeta`, page-start `l2: [u64; W]`.
  TierB = 1,
  /// `4,097..=262,144` slots: inline `l0: u64`, page-start `l1: [u64; S]` + `l2: [u64; W]`.
  TierC = 2,
}

/// Guaranteed alignment of every slot in a page-aligned slab of `slot_size`-byte slots.
#[inline]
pub(crate) const fn slot_align(slot_size: usize, page_size: usize) -> usize {
  let low_bit = slot_size.isolate_lowest_one();
  if low_bit < page_size {
    low_bit
  } else {
    page_size
  }
}

/// Number of 64-bit leaf words `W(c) = ceil(c / 64)`.
#[inline]
pub(crate) const fn bitmap_words(cap: usize) -> usize {
  cap.div_ceil(64)
}

/// Number of 64-bit level-1 summary words `S(c) = ceil(W(c) / 64)`.
#[inline]
pub(crate) const fn bitmap_l1_words(cap: usize) -> usize {
  bitmap_words(cap).div_ceil(64)
}

/// Selects the exact hierarchical bitmap tier for `cap` (`1..=262,144`).
#[inline]
pub(crate) const fn bitmap_tier(cap: usize) -> BitmapTier {
  if cap <= 64 {
    BitmapTier::TierA
  } else if cap <= 4_096 {
    BitmapTier::TierB
  } else {
    BitmapTier::TierC
  }
}

/// Computes the aligned page-relative data origin for a `BitmapTracker` page holding `cap` slots.
#[inline]
pub(crate) const fn bitmap_data_origin(cap: usize, align: usize) -> Option<usize> {
  if cap <= 64 {
    return Some(0);
  }
  let w = bitmap_words(cap);
  let words = if cap <= 4_096 {
    w
  } else {
    bitmap_l1_words(cap) + w
  };
  let raw_bytes = match words.checked_mul(8) {
    Some(b) => b,
    None => return None,
  };
  checked_align_up(raw_bytes, align)
}

/// Computes the maximum number of `slot_size`-byte slots (aligned to `align`) that fit inside a
/// `page_size`-byte page together with the hierarchical bitmap header.
pub(crate) const fn max_bitmap_slots(page_size: usize, slot_size: usize, align: usize) -> usize {
  if slot_size == 0 || align == 0 || !align.is_power_of_two() || align > page_size {
    return 0;
  }
  let max_by_div = page_size / slot_size;
  let mut lo = 0usize;
  let mut hi = if max_by_div < 262_144 {
    max_by_div
  } else {
    262_144
  };
  while lo < hi {
    let mid = lo + (hi - lo).div_ceil(2);
    let fits = match bitmap_data_origin(mid, align) {
      Some(origin) => match mid.checked_mul(slot_size) {
        Some(payload) => match origin.checked_add(payload) {
          Some(total) => total <= page_size,
          None => false,
        },
        None => false,
      },
      None => false,
    };
    if fits {
      lo = mid;
    } else {
      hi = mid - 1;
    }
  }
  lo
}

/// Computes the 40-bit fixed-point reciprocal multiplier `ceil(2^40 / slot_size)` used by
/// `BitmapTracker` deallocation to convert a page-relative slot offset to its slot index.
#[inline]
pub(crate) const fn slot_magic_mul(slot_size: usize) -> u64 {
  let s = slot_size as u64;
  (1u64 << 40).div_ceil(s)
}

/// Builds the 257-entry compile-time fast-path lookup table for any [`SizeClassTable`].
///
/// `LUT_SMALL[0]` is always `u8::MAX`. For `k` in `1..=256`, `LUT_SMALL[k]` is the smallest class
/// index `c` with `T::SLOTS[c] >= k * MIN_GUARANTEED_ALIGN`, or `u8::MAX` if none fits.
pub(crate) const fn build_lut_small<T: SizeClassTable>() -> [u8; 257] {
  let mut lut = [LUT_NONE; 257];
  let slots = T::SLOTS;
  let mut k = 1usize;
  while k <= 256 {
    let req = k * MIN_GUARANTEED_ALIGN;
    let mut c = 0usize;
    while c < slots.len() {
      if slots[c] >= req {
        lut[k] = c as u8;
        break;
      }
      c += 1;
    }
    k += 1;
  }
  lut
}

/// Builds a 33-entry compile-time lower-bound lookup table for requests up to `8192` bytes.
///
/// For `k` in `0..=32`, `LUT_MID_FLOOR[k]` is the smallest class index `c` with
/// `T::SLOTS[c] >= k * 256`, or `T::SLOTS.len() as u8` if none fits.
pub(crate) const fn build_lut_mid_floor<T: SizeClassTable>() -> [u8; 33] {
  let slots = T::SLOTS;
  let len = slots.len();
  let mut lut = [len as u8; 33];
  let mut k = 0usize;
  while k <= 32 {
    let floor_req = k * 256;
    let mut c = 0usize;
    while c < len {
      if slots[c] >= floor_req {
        lut[k] = c as u8;
        break;
      }
      c += 1;
    }
    k += 1;
  }
  lut
}

/// Failure reason reported by compile-time slab configuration validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SlabConfigError {
  InvalidPageShift,
  InvalidSmallMaxShift,
  InvalidClassCount,
  SlotBelowWordSize,
  SlotNotAlignedMultiple,
  SlotsNotStrictlyIncreasing,
  LastSlotMismatch,
  SlotCapBelowTwo,
  DataOriginOverflow,
}

/// Validates a `(SizeClassTable, FreeTracker, PAGE_SHIFT, SMALL_MAX_SHIFT)` combination at compile
/// time.
pub(crate) const fn validate_slab_config<
  C: SizeClassTable,
  T: FreeTracker,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
>() -> Result<(), SlabConfigError> {
  if !is_valid_page_shift(PAGE_SHIFT) {
    return Err(SlabConfigError::InvalidPageShift);
  }
  if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
    return Err(SlabConfigError::InvalidSmallMaxShift);
  }
  let slots = C::SLOTS;
  if slots.is_empty() || slots.len() > MAX_SLAB_CLASSES {
    return Err(SlabConfigError::InvalidClassCount);
  }
  let page_size = granule_size(PAGE_SHIFT);
  let max_small = 1usize << SMALL_MAX_SHIFT;
  let mut i = 0usize;
  while i < slots.len() {
    let s = slots[i];
    if s < size_of::<usize>() {
      return Err(SlabConfigError::SlotBelowWordSize);
    }
    if s & (MIN_GUARANTEED_ALIGN - 1) != 0 {
      return Err(SlabConfigError::SlotNotAlignedMultiple);
    }
    if i > 0 && s <= slots[i - 1] {
      return Err(SlabConfigError::SlotsNotStrictlyIncreasing);
    }
    let align = slot_align(s, page_size);
    let cap = if T::IS_BITMAP {
      max_bitmap_slots(page_size, s, align)
    } else {
      page_size / s
    };
    if cap < 2 {
      return Err(SlabConfigError::SlotCapBelowTwo);
    }
    if T::IS_BITMAP && bitmap_data_origin(cap, align).is_none() {
      return Err(SlabConfigError::DataOriginOverflow);
    }
    i += 1;
  }
  if slots[slots.len() - 1] != max_small {
    return Err(SlabConfigError::LastSlotMismatch);
  }
  Ok(())
}

/// Compile-time assertion enforcing all slab configuration invariants.
pub(crate) const fn assert_slab_config<
  C: SizeClassTable,
  T: FreeTracker,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
>() {
  match validate_slab_config::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>() {
    Ok(()) => {}
    Err(SlabConfigError::InvalidPageShift) => panic!("slab PAGE_SHIFT must be in 12..=20"),
    Err(SlabConfigError::InvalidSmallMaxShift) => {
      panic!("slab SMALL_MAX_SHIFT must be in 4..PAGE_SHIFT")
    }
    Err(SlabConfigError::InvalidClassCount) => {
      panic!("SizeClassTable::SLOTS length must be in 1..=64")
    }
    Err(SlabConfigError::SlotBelowWordSize) => {
      panic!("SizeClassTable::SLOTS entries must be >= size_of::<usize>()")
    }
    Err(SlabConfigError::SlotNotAlignedMultiple) => {
      panic!("SizeClassTable::SLOTS entries must be multiples of MIN_GUARANTEED_ALIGN")
    }
    Err(SlabConfigError::SlotsNotStrictlyIncreasing) => {
      panic!("SizeClassTable::SLOTS entries must be strictly increasing")
    }
    Err(SlabConfigError::LastSlotMismatch) => {
      panic!("SizeClassTable::SLOTS last entry must equal 1 << SMALL_MAX_SHIFT")
    }
    Err(SlabConfigError::SlotCapBelowTwo) => {
      panic!("every slab size class must fit at least 2 slots per page")
    }
    Err(SlabConfigError::DataOriginOverflow) => {
      panic!("bitmap data origin overflowed usize")
    }
  }
}

/// Precomputed per-class slab page geometry stored in `.rodata`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ClassGeom {
  pub(crate) slot_size: u32,
  pub(crate) slot_align: u32,
  pub(crate) slot_cap: u32,
  pub(crate) data_origin: u32,
  pub(crate) magic_mul: u64,
  pub(crate) lut_start: u16,
  pub(crate) lut_end: u16,
  pub(crate) l1_words: u8,
  pub(crate) tier: BitmapTier,
}

impl ClassGeom {
  const EMPTY: Self = Self {
    slot_size: 0,
    slot_align: 0,
    slot_cap: 0,
    data_origin: 0,
    magic_mul: 0,
    lut_start: 0,
    lut_end: 0,
    l1_words: 0,
    tier: BitmapTier::TierA,
  };
}

/// Builds the compile-time per-class geometry array for a validated slab configuration.
pub(crate) const fn build_class_geom<
  C: SizeClassTable,
  T: FreeTracker,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
>() -> [ClassGeom; MAX_SLAB_CLASSES] {
  assert_slab_config::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>();
  let lut = build_lut_small::<C>();
  let mut table = [ClassGeom::EMPTY; MAX_SLAB_CLASSES];
  let page_size = granule_size(PAGE_SHIFT);
  let slots = C::SLOTS;
  let mut i = 0usize;
  while i < slots.len() {
    let s = slots[i];
    let align = slot_align(s, page_size);
    let (cap, data_origin, tier, l1_words) = if T::IS_BITMAP {
      let cap = max_bitmap_slots(page_size, s, align);
      let origin = match bitmap_data_origin(cap, align) {
        Some(v) => v,
        None => panic!("validated bitmap data origin must not overflow"),
      };
      let tier = bitmap_tier(cap);
      let l1 = match tier {
        BitmapTier::TierC => bitmap_l1_words(cap) as u8,
        BitmapTier::TierA | BitmapTier::TierB => 0,
      };
      (cap, origin, tier, l1)
    } else {
      (page_size / s, 0, BitmapTier::TierA, 0)
    };
    let mut lut_start = 0u16;
    let mut lut_end = 0u16;
    let mut k = 1usize;
    while k <= 256 {
      if lut[k] == i as u8 {
        if lut_start == 0 {
          lut_start = k as u16;
        }
        lut_end = (k + 1) as u16;
      }
      k += 1;
    }
    table[i] = ClassGeom {
      slot_size: s as u32,
      slot_align: align as u32,
      slot_cap: cap as u32,
      data_origin: data_origin as u32,
      magic_mul: slot_magic_mul(s),
      lut_start,
      lut_end,
      l1_words,
      tier,
    };
    i += 1;
  }
  table
}

/// Compile-time lookup tables and class selection for a concrete slab parameterization.
pub(crate) struct SlabTable<C, T, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32>(
  PhantomData<(C, T)>,
);

impl<C: SizeClassTable, T: FreeTracker, const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32>
  SlabTable<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>
{
  pub(crate) const LUT_SMALL: [u8; 257] = {
    assert_slab_config::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>();
    build_lut_small::<C>()
  };

  pub(crate) const LUT_MID_FLOOR: [u8; 33] = build_lut_mid_floor::<C>();

  pub(crate) const CLASS_GEOM: [ClassGeom; MAX_SLAB_CLASSES] =
    build_class_geom::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>();

  /// Selects the smallest class index in `0..C::SLOTS.len()` satisfying both `size` and `align`.
  #[cfg(test)]
  #[inline(always)]
  pub(crate) fn class_for(size: usize, align: usize) -> Option<usize> {
    let lut = &Self::LUT_SMALL;
    if size <= 256 * MIN_GUARANTEED_ALIGN && align <= MIN_GUARANTEED_ALIGN {
      let idx = (size + (MIN_GUARANTEED_ALIGN - 1)) >> MIN_GUARANTEED_ALIGN.trailing_zeros();
      let cls = lut.get(idx).copied()?;
      return (cls != LUT_NONE).then_some(cls as usize);
    }
    Self::class_for_general(size, align)
  }

  /// Selects the smallest class index satisfying `(size, align)` outside the default-align LUT.
  #[inline(always)]
  pub(crate) fn class_for_general(size: usize, align: usize) -> Option<usize> {
    let req = size.max(align);
    if size == 0 || req > (1usize << SMALL_MAX_SHIFT) {
      return None;
    }
    let len = C::SLOTS.len();
    let geom = &Self::CLASS_GEOM;
    if req <= 256 * MIN_GUARANTEED_ALIGN {
      let idx = (req + (MIN_GUARANTEED_ALIGN - 1)) >> MIN_GUARANTEED_ALIGN.trailing_zeros();
      let cls = Self::LUT_SMALL.get(idx).copied()?;
      if cls == LUT_NONE {
        return None;
      }
      let start = cls as usize;
      if geom.get(start)?.slot_align as usize >= align {
        return Some(start);
      }
      for c in (start + 1)..len {
        if geom.get(c)?.slot_align as usize >= align {
          return Some(c);
        }
      }
      return None;
    }
    if req <= 8192 {
      let start = Self::LUT_MID_FLOOR.get(req >> 8).copied()? as usize;
      if let Some(g) = geom.get(start)
        && g.slot_size as usize >= req
        && g.slot_align as usize >= align
      {
        return Some(start);
      }
      for c in (start + 1)..len {
        let g = geom.get(c)?;
        if g.slot_size as usize >= req && g.slot_align as usize >= align {
          return Some(c);
        }
      }
      return None;
    }
    Self::class_for_large(req, align)
  }

  #[cold]
  #[inline(never)]
  fn class_for_large(req: usize, align: usize) -> Option<usize> {
    let slots = C::SLOTS;
    let len = slots.len();
    let mut lo = 0usize;
    let mut hi = len;
    while lo < hi {
      let mid = lo + ((hi - lo) >> 1);
      let s = slots.get(mid).copied()?;
      if s < req {
        lo = mid + 1;
      } else {
        hi = mid;
      }
    }
    if lo >= len {
      return None;
    }
    let geom = &Self::CLASS_GEOM;
    for c in lo..len {
      if geom.get(c)?.slot_align as usize >= align {
        return Some(c);
      }
    }
    None
  }
}

const _: () = {
  assert_slab_config::<GeometricClasses, IntrusiveFreelist, 14, 13>();
  assert_slab_config::<GeometricClasses, BitmapTracker, 14, 13>();
  assert_slab_config::<GeometricClasses, IntrusiveFreelist, 16, 13>();
  assert_slab_config::<GeometricClasses, BitmapTracker, 16, 13>();
  assert_slab_config::<GeometricClasses, IntrusiveFreelist, 20, 13>();
  assert_slab_config::<GeometricClasses, BitmapTracker, 20, 13>();
};

#[cfg(target_pointer_width = "32")]
const _: () = {
  assert_slab_config::<GeometricClasses32, IntrusiveFreelist, 14, 13>();
  assert_slab_config::<GeometricClasses32, BitmapTracker, 14, 13>();
  assert_slab_config::<GeometricClasses32, IntrusiveFreelist, 16, 13>();
  assert_slab_config::<GeometricClasses32, BitmapTracker, 16, 13>();
  assert_slab_config::<GeometricClasses32, IntrusiveFreelist, 20, 13>();
  assert_slab_config::<GeometricClasses32, BitmapTracker, 20, 13>();
};

/// Sentinel offset indicating an empty TLSF free list or absent neighbor link.
pub(crate) const TLSF_NONE_OFF: usize = usize::MAX;

/// Word size in bytes (`size_of::<usize>()`).
pub(crate) const TLSF_WORD_SIZE: usize = size_of::<usize>();

/// Sealed compile-time profile parameterizing `TlsfCore` and `LocalTlsfArena` geometry on stable
/// Rust 1.100.0 without unstable generic constant expressions.
pub trait TlsfProfile: sealed::Sealed + 'static {
  /// Number of second-level subdivision bits (`4` or `5`).
  const SL_BITS: usize;
  /// Number of second-level bins per first-level class (`1 << SL_BITS`).
  const SL_LEN: usize;
  /// Minimum guaranteed payload alignment in bytes (power of two, `>= max(8, 2 * size_of::<usize>())`).
  const MIN_ALIGN: usize;
  /// Maximum first-level power-of-two exponent (`FL_SHIFT <= FL_MAX <= usize::BITS - 2`).
  const FL_MAX: usize;
  /// Number of first-level classes (`FL_MAX - FL_SHIFT + 1 <= 64`).
  const FL_COUNT: usize;

  /// Fixed-size array of per-first-level second-level occupancy bitmaps.
  #[doc(hidden)]
  type SlBitmap: AsRef<[u32]> + AsMut<[u32]>;
  /// Fixed-size array of second-level freelist head offsets within one first-level class.
  #[doc(hidden)]
  type BlockRow: AsRef<[usize]> + AsMut<[usize]>;
  /// Fixed-size 2D table of segregated freelist head offsets.
  #[doc(hidden)]
  type BlockRows: AsRef<[Self::BlockRow]> + AsMut<[Self::BlockRow]>;

  /// Constructs an all-zero second-level occupancy bitmap array.
  #[doc(hidden)]
  fn zero_sl_bitmap() -> Self::SlBitmap;

  /// Constructs a freelist head table filled with `usize::MAX`.
  #[doc(hidden)]
  fn empty_blocks() -> Self::BlockRows;
}

/// Returns the minimum physical TLSF block size `M = max(P::MIN_ALIGN, 4 * W)`.
#[inline]
pub(crate) const fn tlsf_min_block_size<P: TlsfProfile>() -> usize {
  let four_w = 4 * TLSF_WORD_SIZE;
  if P::MIN_ALIGN > four_w {
    P::MIN_ALIGN
  } else {
    four_w
  }
}

/// Returns `FL_SHIFT = M.trailing_zeros()`.
#[inline]
pub(crate) const fn tlsf_fl_shift<P: TlsfProfile>() -> usize {
  tlsf_min_block_size::<P>().trailing_zeros() as usize
}

/// Returns the maximum physical TLSF block size `(1 << (FL_MAX + 1)) - A`.
#[inline]
pub(crate) const fn tlsf_max_block_size<P: TlsfProfile>() -> usize {
  (1usize << (P::FL_MAX + 1)) - P::MIN_ALIGN
}

/// Returns the maximum span window length `1 << (FL_MAX + 1)` whose aligned initial block fits
/// within `tlsf_max_block_size::<P>()`.
#[inline]
pub(crate) const fn tlsf_max_span_bytes<P: TlsfProfile>() -> usize {
  1usize << (P::FL_MAX + 1)
}

/// Compile-time invariant check executed for every sealed concrete [`TlsfProfile`].
const fn assert_tlsf_profile<P: TlsfProfile>() {
  let w = TLSF_WORD_SIZE;
  let a = P::MIN_ALIGN;
  let min_a = if 2 * w > 8 { 2 * w } else { 8 };
  assert!(a.is_power_of_two() && a >= min_a);
  let m = tlsf_min_block_size::<P>();
  assert!(m.is_power_of_two());
  let fl_shift = tlsf_fl_shift::<P>();
  assert!(P::SL_BITS == 4 || P::SL_BITS == 5);
  assert!(P::SL_LEN == (1usize << P::SL_BITS));
  assert!(P::FL_MAX >= fl_shift && P::FL_MAX <= (usize::BITS as usize - 2));
  assert!(P::FL_COUNT == P::FL_MAX - fl_shift + 1);
  assert!(P::FL_COUNT <= 64);
  let max_blk = tlsf_max_block_size::<P>();
  assert!(max_blk >= m && max_blk <= isize::MAX as usize);
  assert!(max_blk & (a - 1) == 0);
  assert!(size_of::<P::SlBitmap>() == P::FL_COUNT * size_of::<u32>());
  assert!(size_of::<P::BlockRow>() == P::SL_LEN * size_of::<usize>());
  assert!(size_of::<P::BlockRows>() == P::FL_COUNT * size_of::<P::BlockRow>());
}

/// 64-bit compact TLSF profile (`SL_BITS = 4`, `MIN_ALIGN = 16`, `FL_MAX = 28`, up to ~512 MiB
/// blocks, `3,176`-byte `TlsfCore` control table).
#[cfg(target_pointer_width = "64")]
#[cfg_attr(docsrs, doc(cfg(target_pointer_width = "64")))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct TlsfSl4Align16Fl28;

#[cfg(target_pointer_width = "64")]
impl sealed::Sealed for TlsfSl4Align16Fl28 {}

#[cfg(target_pointer_width = "64")]
impl TlsfProfile for TlsfSl4Align16Fl28 {
  const SL_BITS: usize = 4;
  const SL_LEN: usize = 16;
  const MIN_ALIGN: usize = 16;
  const FL_MAX: usize = 28;
  const FL_COUNT: usize = 24;

  type SlBitmap = [u32; 24];
  type BlockRow = [usize; 16];
  type BlockRows = [[usize; 16]; 24];

  #[inline]
  fn zero_sl_bitmap() -> Self::SlBitmap {
    [0; 24]
  }

  #[inline]
  fn empty_blocks() -> Self::BlockRows {
    [[TLSF_NONE_OFF; 16]; 24]
  }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert_tlsf_profile::<TlsfSl4Align16Fl28>();

/// 64-bit default TLSF profile (`SL_BITS = 5`, `MIN_ALIGN = 16`, `FL_MAX = 32`, up to ~8 GiB
/// blocks, `7,288`-byte `TlsfCore` control table).
#[cfg(target_pointer_width = "64")]
#[cfg_attr(docsrs, doc(cfg(target_pointer_width = "64")))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct TlsfSl5Align16Fl32;

#[cfg(target_pointer_width = "64")]
impl sealed::Sealed for TlsfSl5Align16Fl32 {}

#[cfg(target_pointer_width = "64")]
impl TlsfProfile for TlsfSl5Align16Fl32 {
  const SL_BITS: usize = 5;
  const SL_LEN: usize = 32;
  const MIN_ALIGN: usize = 16;
  const FL_MAX: usize = 32;
  const FL_COUNT: usize = 28;

  type SlBitmap = [u32; 28];
  type BlockRow = [usize; 32];
  type BlockRows = [[usize; 32]; 28];

  #[inline]
  fn zero_sl_bitmap() -> Self::SlBitmap {
    [0; 28]
  }

  #[inline]
  fn empty_blocks() -> Self::BlockRows {
    [[TLSF_NONE_OFF; 32]; 28]
  }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert_tlsf_profile::<TlsfSl5Align16Fl32>();

/// 32-bit compact TLSF profile (`SL_BITS = 4`, `MIN_ALIGN = 8`, `FL_MAX = 28`, up to ~512 MiB
/// blocks).
#[cfg(target_pointer_width = "32")]
#[cfg_attr(docsrs, doc(cfg(target_pointer_width = "32")))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct TlsfSl4Align8Fl28;

#[cfg(target_pointer_width = "32")]
impl sealed::Sealed for TlsfSl4Align8Fl28 {}

#[cfg(target_pointer_width = "32")]
impl TlsfProfile for TlsfSl4Align8Fl28 {
  const SL_BITS: usize = 4;
  const SL_LEN: usize = 16;
  const MIN_ALIGN: usize = 8;
  const FL_MAX: usize = 28;
  const FL_COUNT: usize = 25;

  type SlBitmap = [u32; 25];
  type BlockRow = [usize; 16];
  type BlockRows = [[usize; 16]; 25];

  #[inline]
  fn zero_sl_bitmap() -> Self::SlBitmap {
    [0; 25]
  }

  #[inline]
  fn empty_blocks() -> Self::BlockRows {
    [[TLSF_NONE_OFF; 16]; 25]
  }
}

#[cfg(target_pointer_width = "32")]
const _: () = assert_tlsf_profile::<TlsfSl4Align8Fl28>();

/// 32-bit default TLSF profile (`SL_BITS = 5`, `MIN_ALIGN = 8`, `FL_MAX = 28`, up to ~512 MiB
/// blocks).
#[cfg(target_pointer_width = "32")]
#[cfg_attr(docsrs, doc(cfg(target_pointer_width = "32")))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct TlsfSl5Align8Fl28;

#[cfg(target_pointer_width = "32")]
impl sealed::Sealed for TlsfSl5Align8Fl28 {}

#[cfg(target_pointer_width = "32")]
impl TlsfProfile for TlsfSl5Align8Fl28 {
  const SL_BITS: usize = 5;
  const SL_LEN: usize = 32;
  const MIN_ALIGN: usize = 8;
  const FL_MAX: usize = 28;
  const FL_COUNT: usize = 25;

  type SlBitmap = [u32; 25];
  type BlockRow = [usize; 32];
  type BlockRows = [[usize; 32]; 25];

  #[inline]
  fn zero_sl_bitmap() -> Self::SlBitmap {
    [0; 25]
  }

  #[inline]
  fn empty_blocks() -> Self::BlockRows {
    [[TLSF_NONE_OFF; 32]; 25]
  }
}

#[cfg(target_pointer_width = "32")]
const _: () = assert_tlsf_profile::<TlsfSl5Align8Fl28>();

/// Platform-selected default [`TlsfProfile`] (`TlsfSl5Align16Fl32` on 64-bit targets,
/// `TlsfSl5Align8Fl28` on 32-bit targets).
#[cfg(target_pointer_width = "64")]
pub type DefaultTlsfProfile = TlsfSl5Align16Fl32;

/// Platform-selected default [`TlsfProfile`] (`TlsfSl5Align16Fl32` on 64-bit targets,
/// `TlsfSl5Align8Fl28` on 32-bit targets).
#[cfg(target_pointer_width = "32")]
pub type DefaultTlsfProfile = TlsfSl5Align8Fl28;

/// Crate-internal test profile (`FL_MAX = 14`, `MAX_BLOCK_SIZE = 32,752` B) used to falsify
/// post-rounding composite span validation across 32-bit and 64-bit targets.
#[cfg(test)]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TestTlsfFl14;

#[cfg(test)]
impl sealed::Sealed for TestTlsfFl14 {}

#[cfg(all(test, target_pointer_width = "64"))]
impl TlsfProfile for TestTlsfFl14 {
  const SL_BITS: usize = 4;
  const SL_LEN: usize = 16;
  const MIN_ALIGN: usize = 16;
  const FL_MAX: usize = 14;
  const FL_COUNT: usize = 10;

  type SlBitmap = [u32; 10];
  type BlockRow = [usize; 16];
  type BlockRows = [[usize; 16]; 10];

  #[inline]
  fn zero_sl_bitmap() -> Self::SlBitmap {
    [0; 10]
  }

  #[inline]
  fn empty_blocks() -> Self::BlockRows {
    [[TLSF_NONE_OFF; 16]; 10]
  }
}

#[cfg(all(test, target_pointer_width = "32"))]
impl TlsfProfile for TestTlsfFl14 {
  const SL_BITS: usize = 4;
  const SL_LEN: usize = 16;
  const MIN_ALIGN: usize = 16;
  const FL_MAX: usize = 14;
  const FL_COUNT: usize = 11;

  type SlBitmap = [u32; 11];
  type BlockRow = [usize; 16];
  type BlockRows = [[usize; 16]; 11];

  #[inline]
  fn zero_sl_bitmap() -> Self::SlBitmap {
    [0; 11]
  }

  #[inline]
  fn empty_blocks() -> Self::BlockRows {
    [[TLSF_NONE_OFF; 16]; 11]
  }
}

#[cfg(test)]
const _: () = assert_tlsf_profile::<TestTlsfFl14>();
