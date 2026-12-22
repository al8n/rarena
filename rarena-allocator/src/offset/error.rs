pub use varing::{
  ConstDecodeError, ConstEncodeError, DecodeError, EncodeError, InsufficientData, InsufficientSpace,
};

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[derive(Debug)]
pub(crate) struct MagicVersionMismatch {
  expected_version: u16,
  found_version: u16,
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
impl MagicVersionMismatch {
  #[inline]
  pub(crate) const fn new(expected_version: u16, found_version: u16) -> Self {
    Self {
      expected_version,
      found_version,
    }
  }
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
impl core::fmt::Display for MagicVersionMismatch {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    write!(
      f,
      "arena magic version mismatch: expected version {}, found version {}",
      self.expected_version, self.found_version
    )
  }
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
impl core::error::Error for MagicVersionMismatch {}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[derive(Debug)]
pub(crate) struct VersionMismatch {
  expected_version: u16,
  found_version: u16,
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
impl VersionMismatch {
  #[inline]
  pub(crate) const fn new(expected_version: u16, found_version: u16) -> Self {
    Self {
      expected_version,
      found_version,
    }
  }
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
impl core::fmt::Display for VersionMismatch {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    write!(
      f,
      "arena format version mismatch: expected version {}, found version {}",
      self.expected_version, self.found_version
    )
  }
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
impl core::error::Error for VersionMismatch {}

/// Errors produced when building or accessing a [`ContiguousLayout`](super::ContiguousLayout)
/// or validating runtime alignment parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum LayoutError {
  /// Alignment was zero or not a power of two.
  InvalidAlignment,
  /// Layout exceeded [`MAX_CONTIGUOUS_PARTS`](super::MAX_CONTIGUOUS_PARTS).
  TooManyParts,
  /// Computed size, alignment, or offset overflowed `u32`.
  SizeOverflow,
  /// A slice part requested a zero-sized element type.
  ZeroSizedElement,
  /// Requested part index was out of range for the layout.
  PartOutOfBounds {
    /// Requested part index.
    index: usize,
    /// Number of parts in the layout.
    count: usize,
  },
  /// Typed accessor did not match the part's recorded size or alignment.
  TypeMismatch {
    /// Size recorded in the layout part.
    expected_size: u32,
    /// Size of the requested Rust type `T`.
    actual_size: usize,
    /// Alignment recorded in the layout part.
    expected_align: u32,
    /// Alignment of the requested Rust type `T`.
    actual_align: usize,
  },
  /// Trim length exceeded the last part's reserved capacity.
  TrimExceedsPart {
    /// Requested trimmed byte length.
    requested_len: u32,
    /// Reserved capacity of the last part.
    part_capacity: u32,
  },
}

impl core::fmt::Display for LayoutError {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    match self {
      Self::InvalidAlignment => write!(f, "invalid alignment: must be a power of two"),
      Self::TooManyParts => write!(
        f,
        "contiguous layout exceeds maximum of {} parts",
        super::MAX_CONTIGUOUS_PARTS
      ),
      Self::SizeOverflow => write!(f, "layout size or offset overflowed u32"),
      Self::ZeroSizedElement => write!(f, "slice part element type must have non-zero size"),
      Self::PartOutOfBounds { index, count } => {
        write!(f, "layout part index {index} out of bounds (count={count})")
      }
      Self::TypeMismatch {
        expected_size,
        actual_size,
        expected_align,
        actual_align,
      } => write!(
        f,
        "layout type mismatch: part is {expected_size}B align {expected_align}, requested {actual_size}B align {actual_align}"
      ),
      Self::TrimExceedsPart {
        requested_len,
        part_capacity,
      } => write!(
        f,
        "trim length {requested_len} exceeds last part capacity {part_capacity}"
      ),
    }
  }
}

impl core::error::Error for LayoutError {}

/// An error returned by `offset` arena operations.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
  /// Insufficient space in the arena.
  InsufficientSpace {
    /// The requested size.
    requested: u32,
    /// The remaining size.
    available: u32,
  },
  /// The arena is read-only.
  ReadOnly,
  /// The arena is writable, so a [`ReadOnlyView`](super::ReadOnlyView) cannot be created.
  NotReadOnly,
  /// The arena cannot be truncated while sibling clones or owned sub-bumps exist.
  SharedClones {
    /// Current reference count (`> 1`).
    refs: usize,
  },
  /// Index is out of range.
  OutOfBounds {
    /// The offset.
    offset: usize,
    /// The current allocated size of the arena.
    allocated: usize,
  },
  /// Returned when decoding a LEB128 value fails.
  DecodeVarintError(varing::DecodeError),
  /// Layout validation failed.
  Layout(LayoutError),
}

impl From<varing::DecodeError> for Error {
  #[inline]
  fn from(e: varing::DecodeError) -> Self {
    Self::DecodeVarintError(e)
  }
}

impl From<varing::ConstDecodeError> for Error {
  #[inline]
  fn from(e: varing::ConstDecodeError) -> Self {
    Self::DecodeVarintError(e.into())
  }
}

impl From<LayoutError> for Error {
  #[inline]
  fn from(e: LayoutError) -> Self {
    Self::Layout(e)
  }
}

impl core::fmt::Display for Error {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    match self {
      Self::InsufficientSpace {
        requested,
        available,
      } => write!(
        f,
        "Allocation failed: requested size is {requested}, but only {available} is available"
      ),
      Self::ReadOnly => write!(f, "Arena is read-only"),
      Self::NotReadOnly => write!(f, "Arena is not read-only"),
      Self::SharedClones { refs } => write!(
        f,
        "Cannot truncate arena while {refs} live references exist"
      ),
      Self::OutOfBounds { offset, allocated } => write!(
        f,
        "Index out of bounds: offset {offset} is out of range, the current allocated size is {allocated}"
      ),
      Self::DecodeVarintError(e) => e.fmt(f),
      Self::Layout(e) => e.fmt(f),
    }
  }
}

impl core::error::Error for Error {}
