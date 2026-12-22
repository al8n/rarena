//! Compile-time profile configurations for `mem` allocator engines.

use core::mem::size_of;

use super::sealed;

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
