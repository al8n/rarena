//! What an arena asks of the system for its pages. `mem` and `offset` take the same types.

/// Which pages of an arena are brought into RAM when it is created.
///
/// Every other page is brought in by its first use, which waits for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PreFault {
  /// Do not prefault data pages at initialization.
  None,
  /// Prefault up to the specified number of bytes past the metadata prefix.
  Bytes(usize),
  /// Prefault the entire usable window.
  All,
}

/// Computes the overflow-proof exclusive end offset for prefaulting and locking `[meta .. end)`.
#[inline]
pub(crate) const fn bounded_prefault_end(
  meta: usize,
  policy: PreFault,
  usable_len: usize,
) -> usize {
  match policy {
    PreFault::None => 0,
    PreFault::All => usable_len,
    PreFault::Bytes(n) => {
      let sum = meta.saturating_add(n);
      if sum < usable_len { sum } else { usable_len }
    }
  }
}

/// OS huge-page / large-page policy of an arena in an anonymous memory map.
///
/// The processor keeps the addresses of a few thousand pages at hand. With pages of 2 MiB instead
/// of 4 KiB, these cover a large arena, and random reads and writes in it get faster.
///
/// [`Transparent`](Self::Transparent) is the choice for most arenas: nobody has to set pages aside,
/// and the system takes ordinary pages where it has no huge one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum HugePagePolicy {
  /// Regular OS pages.
  None,
  /// Transparent huge pages (`MADV_HUGEPAGE` on Linux; ignored on platforms without THP).
  Transparent,
  /// Explicit 2 MiB huge pages (`MAP_HUGETLB | MAP_HUGE_2MB` on Linux, `MEM_LARGE_PAGES` on Windows).
  Explicit2MiB,
  /// Explicit 1 GiB huge pages (`MAP_HUGETLB | MAP_HUGE_1GB` on Linux).
  Explicit1GiB,
  /// Explicit OS huge pages of size `1usize << shift` bytes (`MAP_HUGETLB | (shift << 26)` on
  /// Linux; matches `GetLargePageMinimum()` on Windows).
  ///
  /// Valid shifts satisfy `12 <= shift`, `(shift as u32) < usize::BITS - 1`, and `shift <= 63`.
  /// The system has only the sizes that the processor knows: 2 MiB (21) and mostly 1 GiB (30) on
  /// x86-64; 64 KiB (16), 2 MiB (21), 32 MiB (25) and 1 GiB (30) on AArch64 with pages of 4 KiB.
  /// On Linux, `/sys/kernel/mm/hugepages/` lists them.
  ExplicitShift(u8),
}

#[inline]
pub(crate) const fn is_valid_explicit_shift(shift: u8) -> bool {
  shift >= 12 && (shift as u32) < usize::BITS - 1 && shift <= 63
}

impl HugePagePolicy {
  /// Constructs an explicit huge-page policy for a power-of-two size in bytes.
  ///
  /// Returns `None` if `bytes` is not a power of two, is smaller than `4096`, or exceeds
  /// `isize::MAX`.
  #[inline]
  pub const fn explicit_bytes(bytes: usize) -> Option<Self> {
    if bytes.is_power_of_two() && bytes >= 4096 && bytes <= (isize::MAX as usize) {
      let shift = bytes.trailing_zeros() as u8;
      if is_valid_explicit_shift(shift) {
        return Some(Self::ExplicitShift(shift));
      }
    }
    None
  }

  /// The exponent of the page size, if the policy names one.
  #[cfg(all(
    feature = "offset",
    feature = "memmap",
    feature = "std",
    not(target_family = "wasm")
  ))]
  pub(crate) const fn explicit_shift(self) -> Option<u8> {
    match self {
      Self::None | Self::Transparent => None,
      Self::Explicit2MiB => Some(21),
      Self::Explicit1GiB => Some(30),
      Self::ExplicitShift(shift) => Some(shift),
    }
  }
}

/// Fallback behavior when explicit huge pages / large pages cannot be reserved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum HugePageFallback {
  /// Fall back to regular OS pages. The arena can be asked whether that has happened.
  Regular,
  /// Fail to create the arena.
  Error,
}
