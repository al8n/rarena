//! What is fixed about an arena at compile time.

use core::{
  marker::PhantomData,
  mem::{align_of, size_of},
};

use super::{
  engine::{Engine, Engines, SlabOf},
  math::{checked_align_up, granule_size, is_valid_page_shift},
  options::Metrics,
  sealed,
};

/// What an arena does with a request that its region cannot serve.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum OnExhausted {
  /// It returns `AllocError` and never asks the global allocator.
  ReturnError,
  /// It asks the global allocator.
  #[cfg(any(feature = "std", feature = "alloc"))]
  FallbackGlobal,
}

impl OnExhausted {
  /// Whether the global allocator is asked.
  pub(crate) const fn falls_back(self) -> bool {
    match self {
      Self::ReturnError => false,
      #[cfg(any(feature = "std", feature = "alloc"))]
      Self::FallbackGlobal => true,
    }
  }
}

/// How a slab page knows which of its slots are free.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum SlotTracker {
  /// A list through the free slots themselves.
  Freelist,
  /// Bits in the descriptor and at the start of the page. Free slots stay untouched.
  Bitmap,
}

impl SlotTracker {
  const fn is_bitmap(self) -> bool {
    matches!(self, Self::Bitmap)
  }
}

/// Everything about an arena that is fixed at compile time.
///
/// Each of the seven combinations of engines is a configuration of its own, with the default of every
/// constant and without metrics: [`Slab`](super::Slab), [`Tlsf`](super::Tlsf),
/// [`Epoch`](super::Epoch), [`SlabTlsf`](super::SlabTlsf), [`TlsfEpoch`](super::TlsfEpoch),
/// [`SlabEpoch`](super::SlabEpoch) and [`Hybrid`](super::Hybrid). A type of yours changes what it
/// needs:
///
/// ```
/// # use rarena_allocator::mem::InitError;
/// # #[cfg(any(feature = "std", feature = "alloc"))] {
/// use rarena_allocator::mem::{Config, LocalArena, NoMetrics, Options, SlabTlsf};
///
/// /// Records of a few sizes, and now and then something larger.
/// struct Records;
///
/// impl Config for Records {
///   type Engines = SlabTlsf;
///   type Metrics = NoMetrics;
///   const SIZE_CLASSES: &'static [usize] = &[48, 112, 256, 1024, 4096];
/// }
///
/// // An error in the configuration appears here, and not only where an arena is made.
/// const _: () = rarena_allocator::mem::assert_config::<Records>();
///
/// let arena = LocalArena::<Records>::try_new(Options::new())?;
/// # let _ = arena;
/// # }
/// # Ok::<(), InitError>(())
/// ```
///
/// The engines and the metrics are types, because the layout of an arena depends on them. The rest
/// are constants, and all of them have a default.
#[diagnostic::on_unimplemented(
  message = "`{Self}` is not an arena configuration",
  label = "expected `Slab`, `Tlsf`, `Epoch`, `SlabTlsf`, `TlsfEpoch`, `SlabEpoch`, `Hybrid`, or a type of yours that implements `Config`"
)]
pub trait Config: Sized + 'static {
  /// The engines of the arena.
  type Engines: Engines;
  /// What the arena counts.
  type Metrics: Metrics;
  /// What happens to a request that the region cannot serve.
  const ON_EXHAUSTED: OnExhausted = OnExhausted::ReturnError;
  /// The size of a granule as a power of two, from 12 to 20.
  ///
  /// The arena hands its memory to its engines in granules: a page of slots is one, and a TLSF span or
  /// an epoch chunk is a run of them. Each engine of an arena takes 64 bytes for each granule when the
  /// arena is made. With granules of 64 KiB, that is 0.1% of the capacity, and with granules of 4 KiB
  /// 1.6%. The local arena with a TLSF engine alone has no granules.
  const GRANULE_SHIFT: u32 = 16;
  /// The sizes of the slots of the slab engine, each larger than the one before.
  ///
  /// There can be 1 to 64 of them, each a multiple of `size_of::<usize>()`. The last one is a power of
  /// two, and at least two of each size fit into a granule. A larger block is one for the TLSF engine,
  /// if the arena has one.
  const SIZE_CLASSES: &'static [usize] = DEFAULT_SIZE_CLASSES;
  /// How a slab page knows which of its slots are free.
  const SLOT_TRACKER: SlotTracker = SlotTracker::Freelist;
  /// Whether the epoch engine takes back the memory of a block that is freed at the end of the
  /// active chunk.
  const EPOCH_TAIL_REUSE: bool = true;
  /// Whether the epoch engine uses a chunk again as soon as its last block is freed.
  const EPOCH_AUTO_RESET: bool = true;
  /// A spike: how many freed blocks of each class a local arena keeps in front of its slab engine.
  #[doc(hidden)]
  const SPIKE_FRONT: usize = 0;
  /// A spike: what becomes of a page whose used slots all lie in front. Nothing for 0, it begins anew for 1,
  /// and it is empty for 2. For 3 there is no such rule, but a full stack gives its oldest block to the engine and
  /// not the one that comes. For 4 and 5 the engine gets the whole stack back when a free beside it is in a page
  /// with at most as many used slots as the stack has blocks (4), or with just as many (5). The stack is closed
  /// then until the next allocation of the class.
  #[doc(hidden)]
  const SPIKE_RULE: u8 = 1;
  /// A spike, for the rules 4 and 5: how many times as many frees as a stack has blocks go by it before it closes.
  #[doc(hidden)]
  const SPIKE_LATE: u32 = 0;
  /// A spike: whether a page takes a slot at the end of the ones that it has handed out back without its list.
  #[doc(hidden)]
  const SPIKE_REWIND: bool = false;
  /// A spike: whether a stack may have as many blocks as a page has slots, and not half of them.
  #[doc(hidden)]
  const SPIKE_PAGE: bool = false;
}

/// The sizes of the slots of an arena that does not choose its own: from 8 bytes to 8 KiB in 36 steps.
///
/// A slot has the size of the smallest class that is large enough. From 65 bytes on, at most 20% of it
/// stay unused; below, the classes are multiples of 8 bytes up to 64.
#[cfg(target_pointer_width = "64")]
pub const DEFAULT_SIZE_CLASSES: &[usize] = &[
  8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448, 512, 640,
  768, 896, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096, 5120, 6144, 7168, 8192,
];

/// The sizes of the slots of an arena that does not choose its own: from 4 bytes to 8 KiB in 40 steps.
///
/// A slot has the size of the smallest class that is large enough. From 65 bytes on, at most 20% of it
/// stay unused; below, the classes are multiples of 4 bytes up to 32, and of 8 bytes up to 64.
#[cfg(target_pointer_width = "32")]
pub const DEFAULT_SIZE_CLASSES: &[usize] = &[
  4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384,
  448, 512, 640, 768, 896, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096, 5120, 6144, 7168,
  8192,
];

/// The largest number of size classes.
pub(crate) const MAX_SLAB_CLASSES: usize = 64;

/// The class of a granule that is no page of the slab engine, in the map of the classes.
pub(crate) const NO_CLASS: usize = MAX_SLAB_CLASSES;

/// The alignment that every slot has at least.
pub(crate) const MIN_GUARANTEED_ALIGN: usize = align_of::<usize>();

/// Sentinel stored in `LUT_SMALL` when a request size has no fitting class in the table.
pub(crate) const LUT_NONE: u8 = u8::MAX;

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

/// Computes the aligned page-relative data origin for a page with a bitmap for `cap` slots.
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
/// a free in a page with a bitmap to convert a page-relative slot offset to its slot index.
#[inline]
pub(crate) const fn slot_magic_mul(slot_size: usize) -> u64 {
  let s = slot_size as u64;
  (1u64 << 40).div_ceil(s)
}

/// Builds the 257-entry compile-time fast-path lookup table for the classes `slots`.
///
/// `LUT_SMALL[0]` is always `u8::MAX`. For `k` in `1..=256`, `LUT_SMALL[k]` is the smallest class
/// index `c` with `slots[c] >= k * MIN_GUARANTEED_ALIGN`, or `u8::MAX` if none fits.
const fn lut_small(slots: &[usize]) -> [u8; 257] {
  let mut lut = [LUT_NONE; 257];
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
/// `slots[c] >= k * 256`, or `slots.len() as u8` if none fits.
const fn lut_mid_floor(slots: &[usize]) -> [u8; 33] {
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

/// What is wrong with a configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConfigError {
  GranuleShift,
  ClassCount,
  ClassBelowWord,
  ClassNotAligned,
  ClassesNotIncreasing,
  LastClassNotPowerOfTwo,
  ClassAboveHalfGranule,
}

impl ConfigError {
  const fn message(self) -> &'static str {
    match self {
      Self::GranuleShift => "Config::GRANULE_SHIFT must be in 12..=20",
      Self::ClassCount => "Config::SIZE_CLASSES must have 1 to 64 entries",
      Self::ClassBelowWord => "Config::SIZE_CLASSES must not be smaller than a usize",
      Self::ClassNotAligned => "Config::SIZE_CLASSES must be multiples of the size of a usize",
      Self::ClassesNotIncreasing => "Config::SIZE_CLASSES must increase strictly",
      Self::LastClassNotPowerOfTwo => "the last of Config::SIZE_CLASSES must be a power of two",
      Self::ClassAboveHalfGranule => {
        "two slots of each of Config::SIZE_CLASSES must fit into a granule"
      }
    }
  }
}

/// What the arenas need from a configuration. The size classes matter only to a slab engine.
pub(crate) const fn check_config<C: Config>() -> Result<(), ConfigError> {
  if !is_valid_page_shift(C::GRANULE_SHIFT) {
    return Err(ConfigError::GranuleShift);
  }
  if !<SlabOf<C> as Engine<C>>::PRESENT {
    return Ok(());
  }
  let bitmap = C::SLOT_TRACKER.is_bitmap();
  let slots = C::SIZE_CLASSES;
  if slots.is_empty() || slots.len() > MAX_SLAB_CLASSES {
    return Err(ConfigError::ClassCount);
  }
  let page_size = granule_size(C::GRANULE_SHIFT);
  let mut i = 0usize;
  while i < slots.len() {
    let s = slots[i];
    if s < size_of::<usize>() {
      return Err(ConfigError::ClassBelowWord);
    }
    if s & (MIN_GUARANTEED_ALIGN - 1) != 0 {
      return Err(ConfigError::ClassNotAligned);
    }
    if i > 0 && s <= slots[i - 1] {
      return Err(ConfigError::ClassesNotIncreasing);
    }
    let align = slot_align(s, page_size);
    let cap = if bitmap {
      max_bitmap_slots(page_size, s, align)
    } else {
      page_size / s
    };
    if cap < 2 {
      return Err(ConfigError::ClassAboveHalfGranule);
    }
    i += 1;
  }
  if !slots[slots.len() - 1].is_power_of_two() {
    return Err(ConfigError::LastClassNotPowerOfTwo);
  }
  Ok(())
}

/// Checks a configuration at compile time.
///
/// The constructors of an arena check its configuration too, so this program does not compile. But the
/// error stands at the constructor. With `const _: () = assert_config::<Unsorted>();` it stands beside
/// the configuration, and `cargo check` finds it as well.
///
/// ```compile_fail
/// use rarena_allocator::mem::{Config, LocalArena, NoMetrics, Options, Slab};
///
/// struct Unsorted;
/// impl Config for Unsorted {
///   type Engines = Slab;
///   type Metrics = NoMetrics;
///   const SIZE_CLASSES: &'static [usize] = &[64, 32, 128];
/// }
///
/// let _ = LocalArena::<Unsorted>::try_new(Options::new());
/// ```
pub const fn assert_config<C: Config>() {
  if let Err(err) = check_config::<C>() {
    panic!("{}", err.message());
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
const fn build_class_geom<C: Config>() -> [ClassGeom; MAX_SLAB_CLASSES] {
  assert_config::<C>();
  let bitmap = C::SLOT_TRACKER.is_bitmap();
  let slots = C::SIZE_CLASSES;
  let lut = lut_small(slots);
  let mut table = [ClassGeom::EMPTY; MAX_SLAB_CLASSES];
  let page_size = granule_size(C::GRANULE_SHIFT);
  let mut i = 0usize;
  while i < slots.len() {
    let s = slots[i];
    let align = slot_align(s, page_size);
    let (cap, data_origin, tier, l1_words) = if bitmap {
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

/// The compile-time lookup tables and the class selection of a configuration.
pub(crate) struct ClassTable<C>(PhantomData<C>);

impl<C: Config> ClassTable<C> {
  /// Whether free slots are tracked by bits instead of a list.
  pub(crate) const BITMAP: bool = C::SLOT_TRACKER.is_bitmap();

  /// The size of the largest slot, a power of two.
  pub(crate) const LARGEST: usize = {
    assert_config::<C>();
    match C::SIZE_CLASSES.last() {
      Some(&largest) => largest,
      None => 0,
    }
  };

  pub(crate) const LUT_SMALL: [u8; 257] = {
    assert_config::<C>();
    lut_small(C::SIZE_CLASSES)
  };

  pub(crate) const LUT_MID_FLOOR: [u8; 33] = lut_mid_floor(C::SIZE_CLASSES);

  pub(crate) const CLASS_GEOM: [ClassGeom; MAX_SLAB_CLASSES] = build_class_geom::<C>();

  /// Selects the smallest class index in `0..C::SIZE_CLASSES.len()` satisfying both `size` and
  /// `align`.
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
    if size == 0 || req > Self::LARGEST {
      return None;
    }
    let len = C::SIZE_CLASSES.len();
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
    let slots = C::SIZE_CLASSES;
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

/// Sentinel offset indicating an empty TLSF free list or absent neighbor link.
pub(crate) const TLSF_NONE_OFF: usize = usize::MAX;

/// Word size in bytes (`size_of::<usize>()`).
pub(crate) const TLSF_WORD_SIZE: usize = size_of::<usize>();

/// How finely a TLSF engine sorts its free blocks, and how large a block can be: [`FullTlsf`] or
/// [`CompactTlsf`].
///
/// The profile is a type and not a constant, because the size of the engine depends on it.
#[diagnostic::on_unimplemented(
  message = "`{Self}` is not a TLSF profile",
  label = "expected `FullTlsf` or `CompactTlsf`"
)]
pub trait TlsfProfile: sealed::Sealed + 'static {
  /// The second-level classes of each power of two, as a power of two themselves.
  #[doc(hidden)]
  const SL_BITS: usize;
  #[doc(hidden)]
  const SL_LEN: usize;
  /// The alignment that every block has at least.
  #[doc(hidden)]
  const MIN_ALIGN: usize;
  /// The largest first-level class, as a power of two.
  #[doc(hidden)]
  const FL_MAX: usize;
  #[doc(hidden)]
  const FL_COUNT: usize;

  #[doc(hidden)]
  type SlBitmap: AsRef<[u32]> + AsMut<[u32]>;
  #[doc(hidden)]
  type BlockRow: AsRef<[usize]> + AsMut<[usize]>;
  #[doc(hidden)]
  type BlockRows: AsRef<[Self::BlockRow]> + AsMut<[Self::BlockRow]>;

  #[doc(hidden)]
  fn zero_sl_bitmap() -> Self::SlBitmap;
  /// The heads of the free lists, all empty.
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

/// What the engine relies on in a profile.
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

macro_rules! tlsf_profile {
  ($(#[$attr:meta])* $vis:vis $name:ident: $sl_bits:literal, $sl_len:literal, $min_align:literal, $fl_max:literal, $fl_count:literal;) => {
    $(#[$attr])*
    #[derive(Debug, Clone, Copy)]
    $vis struct $name;

    impl sealed::Sealed for $name {}
    impl TlsfProfile for $name {
      const SL_BITS: usize = $sl_bits;
      const SL_LEN: usize = $sl_len;
      const MIN_ALIGN: usize = $min_align;
      const FL_MAX: usize = $fl_max;
      const FL_COUNT: usize = $fl_count;

      type SlBitmap = [u32; $fl_count];
      type BlockRow = [usize; $sl_len];
      type BlockRows = [[usize; $sl_len]; $fl_count];

      #[inline]
      fn zero_sl_bitmap() -> Self::SlBitmap {
        [0; $fl_count]
      }

      #[inline]
      fn empty_blocks() -> Self::BlockRows {
        [[TLSF_NONE_OFF; $sl_len]; $fl_count]
      }
    }

    const _: () = assert_tlsf_profile::<$name>();
  };
}

#[cfg(target_pointer_width = "64")]
tlsf_profile! {
  /// Blocks of almost 8 GiB, 32 classes for each power of two, and 7,288 bytes for the engine. The
  /// alignment of a block is at least 16 bytes.
  pub FullTlsf: 5, 32, 16, 32, 28;
}

#[cfg(target_pointer_width = "32")]
tlsf_profile! {
  /// Blocks of almost 512 MiB, 32 classes for each power of two. The alignment of a block is at least
  /// 8 bytes.
  pub FullTlsf: 5, 32, 8, 28, 25;
}

#[cfg(target_pointer_width = "64")]
tlsf_profile! {
  /// Blocks of almost 512 MiB, 16 classes for each power of two, and 3,176 bytes for the engine. The
  /// alignment of a block is at least 16 bytes.
  pub CompactTlsf: 4, 16, 16, 28, 24;
}

#[cfg(target_pointer_width = "32")]
tlsf_profile! {
  /// Blocks of almost 512 MiB, 16 classes for each power of two. The alignment of a block is at least
  /// 8 bytes.
  pub CompactTlsf: 4, 16, 8, 28, 25;
}

#[cfg(all(test, target_pointer_width = "64"))]
tlsf_profile! {
  /// Blocks of at most 32,752 bytes, to reach the limit of a profile with a small arena.
  pub(crate) TestTlsfFl14: 4, 16, 16, 14, 10;
}

#[cfg(all(test, target_pointer_width = "32"))]
tlsf_profile! {
  /// Blocks of at most 32,752 bytes, to reach the limit of a profile with a small arena.
  pub(crate) TestTlsfFl14: 4, 16, 16, 14, 11;
}
