use core::num::NonZeroUsize;

/// A buffer holds fewer initialized bytes than an operation reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InsufficientData {
  required: Option<NonZeroUsize>,
  available: usize,
}

impl InsufficientData {
  #[inline]
  pub(crate) const fn with_required(required: NonZeroUsize, available: usize) -> Self {
    debug_assert!(required.get() > available);
    Self {
      required: Some(required),
      available,
    }
  }

  /// Returns the number of bytes that the operation reads.
  ///
  /// `None` for a varint that is cut off: its length shows only in its last byte.
  #[inline]
  pub const fn required(&self) -> Option<NonZeroUsize> {
    self.required
  }

  /// Returns the number of bytes that are there.
  #[inline]
  pub const fn available(&self) -> usize {
    self.available
  }
}

impl core::fmt::Display for InsufficientData {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    match self.required {
      Some(required) => write!(
        f,
        "not enough data: {required} bytes required, but only {} available",
        self.available
      ),
      None => write!(
        f,
        "not enough data: only {} bytes available",
        self.available
      ),
    }
  }
}

impl core::error::Error for InsufficientData {}

#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
impl From<InsufficientData> for std::io::Error {
  #[inline]
  fn from(err: InsufficientData) -> Self {
    Self::new(std::io::ErrorKind::UnexpectedEof, err)
  }
}

/// A buffer has less room left than an operation writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InsufficientSpace {
  requested: NonZeroUsize,
  available: usize,
}

impl InsufficientSpace {
  #[inline]
  pub(crate) const fn new(requested: NonZeroUsize, available: usize) -> Self {
    debug_assert!(requested.get() > available);
    Self {
      requested,
      available,
    }
  }

  /// Returns the number of bytes that the operation writes.
  #[inline]
  pub const fn requested(&self) -> NonZeroUsize {
    self.requested
  }

  /// Returns the number of bytes that there is room for.
  #[inline]
  pub const fn available(&self) -> usize {
    self.available
  }
}

impl core::fmt::Display for InsufficientSpace {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    write!(
      f,
      "not enough space: {} bytes requested, but only {} available",
      self.requested, self.available
    )
  }
}

impl core::error::Error for InsufficientSpace {}

#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
impl From<InsufficientSpace> for std::io::Error {
  #[inline]
  fn from(err: InsufficientSpace) -> Self {
    Self::new(std::io::ErrorKind::WriteZero, err)
  }
}

/// A LEB128 varint cannot be decoded.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum DecodeVarintError {
  /// The bytes end before the encoding does.
  InsufficientData(InsufficientData),
  /// The bytes are no valid encoding of a value of this type.
  Overflow,
}

impl DecodeVarintError {
  // Not a `From`, which would put `varing` into the interface of this crate.
  #[inline]
  pub(crate) fn from_varing(err: varing::ConstDecodeError) -> Self {
    match err {
      varing::ConstDecodeError::InsufficientData(err) => Self::InsufficientData(InsufficientData {
        required: err.required(),
        available: err.available(),
      }),
      _ => Self::Overflow,
    }
  }
}

impl core::fmt::Display for DecodeVarintError {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    match self {
      Self::InsufficientData(err) => err.fmt(f),
      Self::Overflow => f.write_str("the bytes are no valid varint of the requested type"),
    }
  }
}

impl core::error::Error for DecodeVarintError {}

#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
impl From<DecodeVarintError> for std::io::Error {
  #[inline]
  fn from(err: DecodeVarintError) -> Self {
    match err {
      DecodeVarintError::InsufficientData(err) => err.into(),
      DecodeVarintError::Overflow => Self::new(std::io::ErrorKind::InvalidData, err),
    }
  }
}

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

/// An error returned by segment operations.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
  /// Insufficient space in the segment.
  InsufficientSpace {
    /// The requested size.
    requested: u32,
    /// The remaining size.
    available: u32,
  },
  /// There is no memory for a segment of this capacity.
  OutOfMemory {
    /// The requested capacity.
    requested: u32,
  },
  /// The memory of the segment could not be mapped, extended or locked.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  Io(std::io::ErrorKind),
  /// The segment is read-only.
  ReadOnly,
  /// The segment is writable, so a [`ReadOnlyView`](super::ReadOnlyView) cannot be created.
  NotReadOnly,
  /// The segment cannot be truncated while sibling clones or owned sub-bumps exist.
  SharedClones {
    /// Current reference count (`> 1`).
    refs: usize,
  },
  /// Index is out of range.
  OutOfBounds {
    /// The offset.
    offset: usize,
    /// The current allocated size of the segment.
    allocated: usize,
  },
  /// Returned when decoding a LEB128 value fails.
  DecodeVarint(DecodeVarintError),
  /// Layout validation failed.
  Layout(LayoutError),
}

impl From<DecodeVarintError> for Error {
  #[inline]
  fn from(e: DecodeVarintError) -> Self {
    Self::DecodeVarint(e)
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
      Self::OutOfMemory { requested } => {
        write!(f, "There is no memory for an arena of {requested} bytes")
      }
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      Self::Io(kind) => write!(f, "Cannot map the memory of the arena: {kind}"),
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
      Self::DecodeVarint(e) => e.fmt(f),
      Self::Layout(e) => e.fmt(f),
    }
  }
}

impl core::error::Error for Error {}
