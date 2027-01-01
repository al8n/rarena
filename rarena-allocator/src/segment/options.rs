use core::{mem::MaybeUninit, ptr::NonNull};

use super::{AnySegment, Borrows, Error, PreFault, memory::header_meta_for_version};
#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
use super::{HugePageFallback, HugePagePolicy};

/// Unknown freelist error.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
#[repr(transparent)]
pub struct UnknownFreelist(());

impl core::fmt::Display for UnknownFreelist {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    write!(f, "unknown freelist")
  }
}

impl core::error::Error for UnknownFreelist {}

/// The freelist configuration for a segment.
#[derive(Default, Debug, Clone, Copy, Eq, PartialEq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[repr(u8)]
#[non_exhaustive]
pub enum Freelist {
  /// Disable freelist; once bump memory is exhausted, no further allocations succeed.
  None = 0,

  /// Takes the largest free span (`O(1)` segregated highest-bin lookup in v1; descending list in
  /// v0).
  ///
  /// It splits the largest span for every request, so under steady replacement no large span is
  /// left and allocations fail early. Use it for segments that free little.
  Optimistic = 1,

  /// Takes the smallest free span that fits (`O(1)` segregated lowest-fitting-bin lookup in v1;
  /// ascending list in v0).
  #[default]
  Pessimistic = 2,

  /// Disable freelist and auto-detach legacy byte buffers on drop (pure bump allocation).
  Discard = 3,
}

impl Freelist {
  /// Whether freed spans are kept in a list and handed out again.
  #[inline]
  pub(crate) const fn has_list(self) -> bool {
    matches!(self, Self::Optimistic | Self::Pessimistic)
  }
}

impl TryFrom<u8> for Freelist {
  type Error = UnknownFreelist;

  fn try_from(value: u8) -> Result<Self, Self::Error> {
    Ok(match value {
      0 => Self::None,
      1 => Self::Optimistic,
      2 => Self::Pessimistic,
      3 => Self::Discard,
      _ => return Err(UnknownFreelist(())),
    })
  }
}

/// On-disk and unified-memory format version of a segment.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[repr(u16)]
#[non_exhaustive]
pub enum FormatVersion {
  /// The format of 0.4 to 0.6: a header of 24 bytes, and one sorted free list.
  V0 = 0,
  /// The format since 0.7: a header of 48 bytes with the byte order and a flag for a crash, and free
  /// lists by size that find a span in `O(1)`.
  #[default]
  V1 = 1,
}

/// Compatibility policy when opening an existing legacy v0 (`format_version == 0`) file.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum LegacyV0Policy {
  /// Allow read-only reopen (`map`, `map_copy_read_only`) of v0 files, and reject mutable reopen
  /// (`map_mut`, `map_copy`) fail-closed with `InvalidData`.
  #[default]
  ReadOnlyOnly,
  /// Allow both read-only and mutable reopen of v0 files, dispatching runtime header and freelist
  /// operations through the v0 compatibility engine without altering the file's v0 format.
  ReadWriteCompat,
  /// Reject v0 files on both read-only and mutable reopen with `InvalidData`.
  Reject,
}

/// What to do with the freelist that an existing file stores.
///
/// The bytes of a discarded list are lost to the segment until it is cleared, and
/// [`discarded`](AnySegment::discarded) does not count them.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum RecoveryMode {
  /// Reject any file with a dirty or structurally damaged freelist with `InvalidData`.
  #[default]
  Strict,
  /// Validate the preamble and header strictly; if the freelist is dirty or damaged, discard the
  /// freelist while preserving `allocated` and all committed data in `[data_offset .. allocated)`.
  ///
  /// A v0 file with a damaged freelist is rejected.
  DiscardCorruptFreelist,
  /// Validate the preamble and header strictly, and discard the freelist without looking at it.
  ///
  /// This is the mode for a file that is not trusted. A freelist can be in perfect order and list
  /// bytes that the application still refers to, and the segment would hand them out again.
  DiscardFreelist,
}

/// Configuration options for creating or opening a segment.
#[derive(Debug, Clone, Copy)]
pub struct SegmentOptions {
  maximum_alignment: usize,
  pub(crate) capacity: Option<u32>,
  minimum_segment_size: u32,
  maximum_retries: u8,
  magic_version: u16,
  unify: bool,
  freelist: Freelist,
  reserved: u32,
  zeroed: bool,
  format_version: FormatVersion,
  legacy_v0_policy: LegacyV0Policy,
  recovery_mode: RecoveryMode,
  prefault: PreFault,

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  mlock: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  lock_meta: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  create_new: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  create: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  read: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  write: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  append: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  truncate: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) offset: u64,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  stack: bool,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  huge_pages: HugePagePolicy,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  huge_page_fallback: HugePageFallback,
}

impl Default for SegmentOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

impl SegmentOptions {
  /// Creates options with default values (`FormatVersion::V1`, `Freelist::Pessimistic`,
  /// `LegacyV0Policy::ReadOnlyOnly`, `RecoveryMode::Strict`).
  #[inline]
  pub const fn new() -> Self {
    Self {
      maximum_alignment: 8,
      capacity: None,
      minimum_segment_size: 20,
      maximum_retries: 5,
      unify: false,
      magic_version: 0,
      freelist: Freelist::Pessimistic,
      reserved: 0,
      zeroed: false,
      format_version: FormatVersion::V1,
      legacy_v0_policy: LegacyV0Policy::ReadOnlyOnly,
      recovery_mode: RecoveryMode::Strict,
      prefault: PreFault::None,

      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      mlock: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      lock_meta: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      create_new: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      create: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      read: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      write: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      append: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      truncate: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      offset: 0,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      stack: false,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      huge_pages: HugePagePolicy::None,
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      huge_page_fallback: HugePageFallback::Regular,
    }
  }

  /// Returns the checked data offset for a unified layout with the specified format version,
  /// or `None` if the prefix overflows `u32`.
  #[inline]
  pub fn data_offset_for_version<A: AnySegment>(&self, version: FormatVersion) -> Option<usize> {
    header_meta_for_version::<A::HeaderV0, A::HeaderV1>(self.reserved as usize, true, version)
      .map(|(_, data_offset)| data_offset)
  }

  /// Returns the checked data offset for a unified layout with `self.format_version()`,
  /// or `None` if the prefix overflows `u32`.
  #[inline]
  pub fn data_offset_unify_checked<A: AnySegment>(&self) -> Option<usize> {
    self.data_offset_for_version::<A>(self.format_version)
  }

  /// Returns the checked data offset for a non-unified layout, or `None` if `reserved + 1`
  /// overflows `u32`.
  #[inline]
  pub fn data_offset_checked<A: AnySegment>(&self) -> Option<usize> {
    header_meta_for_version::<A::HeaderV0, A::HeaderV1>(
      self.reserved as usize,
      false,
      self.format_version,
    )
    .map(|(_, data_offset)| data_offset)
  }

  /// Returns the data offset of the segment in unified memory layout for `self.format_version()`.
  ///
  /// # Panics
  /// Panics if `reserved` plus the unified header prefix overflows `u32`.
  /// Use [`SegmentOptions::data_offset_unify_checked`] for a non-panicking alternative.
  ///
  /// ## Example
  ///
  /// ```rust
  /// use rarena_allocator::segment::{Segment, LocalSegment, SegmentOptions, AnySegment};
  ///
  /// let opts = SegmentOptions::new().with_capacity(100);
  /// let data_offset_from_opts = opts.data_offset::<Segment>();
  /// let arena = opts.alloc::<Segment>().unwrap();
  /// assert_eq!(data_offset_from_opts, arena.data_offset());
  ///
  /// let data_offset_from_opts = opts.data_offset_unify::<Segment>();
  /// let arena = opts.with_unify(true).alloc::<Segment>().unwrap();
  /// assert_eq!(data_offset_from_opts, arena.data_offset());
  ///
  /// let opts = SegmentOptions::new().with_capacity(100);
  /// let data_offset_from_opts = opts.data_offset::<LocalSegment>();
  /// let arena = opts.alloc::<LocalSegment>().unwrap();
  /// assert_eq!(data_offset_from_opts, arena.data_offset());
  ///
  /// let data_offset_from_opts = opts.data_offset_unify::<LocalSegment>();
  /// let arena = opts.with_unify(true).alloc::<LocalSegment>().unwrap();
  /// assert_eq!(data_offset_from_opts, arena.data_offset());
  /// ```
  pub fn data_offset_unify<A: AnySegment>(&self) -> usize {
    self
      .data_offset_unify_checked::<A>()
      .expect("reserved prefix exceeds u32::MAX")
  }

  /// Returns the data offset of the segment in non-unified memory layout.
  ///
  /// # Panics
  /// Panics if `reserved + 1` overflows `u32`.
  /// Use [`SegmentOptions::data_offset_checked`] for a non-panicking alternative.
  pub fn data_offset<A: AnySegment>(&self) -> usize {
    self
      .data_offset_checked::<A>()
      .expect("reserved prefix exceeds u32::MAX")
  }

  /// Sets the format version for newly created segments.
  ///
  /// Defaults to [`FormatVersion::V1`].
  #[inline]
  pub const fn with_format_version(mut self, version: FormatVersion) -> Self {
    self.format_version = version;
    self
  }

  /// Returns the configured format version for newly created segments.
  #[inline]
  pub const fn format_version(&self) -> FormatVersion {
    self.format_version
  }

  /// Sets the compatibility policy when opening an existing legacy v0 file.
  ///
  /// Defaults to [`LegacyV0Policy::ReadOnlyOnly`].
  #[inline]
  pub const fn with_legacy_v0_policy(mut self, policy: LegacyV0Policy) -> Self {
    self.legacy_v0_policy = policy;
    self
  }

  /// Returns the configured legacy v0 compatibility policy.
  #[inline]
  pub const fn legacy_v0_policy(&self) -> LegacyV0Policy {
    self.legacy_v0_policy
  }

  /// Sets what to do with the freelist that an existing file stores.
  ///
  /// Defaults to [`RecoveryMode::Strict`].
  #[inline]
  pub const fn with_recovery_mode(mut self, mode: RecoveryMode) -> Self {
    self.recovery_mode = mode;
    self
  }

  /// Returns what to do with the freelist that an existing file stores.
  #[inline]
  pub const fn recovery_mode(&self) -> RecoveryMode {
    self.recovery_mode
  }

  /// Sets the number of caller-reserved prefix bytes at the start of the segment.
  #[inline]
  pub const fn with_reserved(mut self, reserved: u32) -> Self {
    self.reserved = reserved;
    self
  }

  /// Sets the base alignment of the backing allocation (must be a power of two).
  ///
  /// # Panics
  /// Panics if `alignment` is not a power of two.
  #[inline]
  pub const fn with_maximum_alignment(mut self, alignment: usize) -> Self {
    assert!(
      alignment.is_power_of_two(),
      "alignment must be a power of 2"
    );
    self.maximum_alignment = alignment;
    self
  }

  /// Sets the capacity of the segment in bytes.
  #[inline]
  pub const fn with_capacity(mut self, capacity: u32) -> Self {
    self.capacity = Some(capacity);
    self
  }

  /// Sets or clears the optional capacity of the segment in bytes.
  #[inline]
  pub const fn maybe_capacity(mut self, capacity: Option<u32>) -> Self {
    self.capacity = capacity;
    self
  }

  /// Sets the minimum segment size threshold for freelist admission.
  #[inline]
  pub const fn with_minimum_segment_size(mut self, minimum_segment_size: u32) -> Self {
    self.minimum_segment_size = minimum_segment_size;
    self
  }

  /// Sets the maximum slow-path allocation retries.
  #[inline]
  pub const fn with_maximum_retries(mut self, maximum_retries: u8) -> Self {
    self.maximum_retries = maximum_retries;
    self
  }

  /// Sets whether in-memory segments use the unified inline-header layout.
  ///
  /// File-backed segments always use the unified layout.
  #[inline]
  pub const fn with_unify(mut self, unify: bool) -> Self {
    self.unify = unify;
    self
  }

  /// Sets the application-defined magic version checked on reopen.
  #[inline]
  pub const fn with_magic_version(mut self, magic_version: u16) -> Self {
    self.magic_version = magic_version;
    self
  }

  /// Sets the freelist mode. Defaults to [`Freelist::Pessimistic`].
  ///
  /// An existing v1 file that was created with either of the two list policies can be opened with
  /// either. A v0 file goes on with its own list policy, whichever of the two is given here.
  #[inline]
  pub const fn with_freelist(mut self, freelist: Freelist) -> Self {
    self.freelist = freelist;
    self
  }

  /// Sets whether legacy allocation APIs and backing storage eagerly zero-initialize data bytes.
  ///
  /// Defaults to `false`.
  #[inline]
  pub const fn with_zeroed(mut self, zeroed: bool) -> Self {
    self.zeroed = zeroed;
    self
  }

  /// Returns whether eager zero-initialization is enabled.
  #[inline]
  pub const fn zeroed(&self) -> bool {
    self.zeroed
  }

  /// Sets which pages are brought into RAM when the segment is created, and when it grows.
  ///
  /// [`PreFault::Bytes`] counts from [`data_offset`](AnySegment::data_offset). Defaults to
  /// [`PreFault::None`]: the first use of each page waits until the system has provided it.
  ///
  /// The pages of a file are read, and not written to. The first write to each of them still takes
  /// a short fault. A locked segment (`with_mlock`) has all of its pages in RAM anyway.
  #[inline]
  pub const fn with_prefault(mut self, prefault: PreFault) -> Self {
    self.prefault = prefault;
    self
  }

  /// Returns which pages are brought into RAM when the segment is created.
  #[inline]
  pub const fn prefault(&self) -> PreFault {
    self.prefault
  }

  /// Returns the number of caller-reserved prefix bytes.
  #[inline]
  pub const fn reserved(&self) -> u32 {
    self.reserved
  }

  /// Returns the configured base alignment.
  #[inline]
  pub const fn maximum_alignment(&self) -> usize {
    self.maximum_alignment
  }

  /// Returns the configured capacity, or `0` if unset.
  #[inline]
  pub const fn capacity(&self) -> u32 {
    match self.capacity {
      Some(capacity) => capacity,
      None => 0,
    }
  }

  /// Returns the configured minimum segment size threshold.
  #[inline]
  pub const fn minimum_segment_size(&self) -> u32 {
    self.minimum_segment_size
  }

  /// Returns the configured maximum slow-path retries.
  #[inline]
  pub const fn maximum_retries(&self) -> u8 {
    self.maximum_retries
  }

  /// Returns whether unified memory layout is enabled for in-memory segments.
  #[inline]
  pub const fn unify(&self) -> bool {
    self.unify
  }

  /// Returns the configured application magic version.
  #[inline]
  pub const fn magic_version(&self) -> u16 {
    self.magic_version
  }

  /// Returns the configured freelist mode.
  #[inline]
  pub const fn freelist(&self) -> Freelist {
    self.freelist
  }
}

macro_rules! constructor {
  ($this:ident.$fn:ident ($($path:ident)?)) => {{
    $crate::segment::memory::Memory::<
      A::RefCounter,
      A::PathRefCounter,
      A::HeaderV0,
      A::HeaderV1,
      A::Generation,
    >::$fn($($path,)? $this)
      .map(::core::convert::Into::into)
  }};
}

impl SegmentOptions {
  /// Creates a new [`AnySegment`] backed by an aligned heap allocation.
  ///
  /// It fails with [`Error::OutOfMemory`] if there is no memory for the capacity, and with
  /// [`Error::InsufficientSpace`] if the capacity does not hold the data of the segment itself, so a
  /// capacity is required. Every segment also takes a small `Box` or two for itself: without memory
  /// for these, the process ends.
  ///
  /// The heap can neither lock the segment in RAM (`with_mlock`) nor give it explicit huge pages: that
  /// takes `map_anon`. So it also fails, with `Error::Io(ErrorKind::Unsupported)`, for a lock and
  /// for huge pages without a fallback.
  ///
  /// ## Example
  ///
  /// ```rust
  /// use rarena_allocator::segment::{Segment, LocalSegment, SegmentOptions};
  ///
  /// let arena = SegmentOptions::new().with_capacity(100).alloc::<Segment>().unwrap();
  /// let arena = SegmentOptions::new().with_capacity(100).alloc::<LocalSegment>().unwrap();
  /// ```
  #[inline]
  pub fn alloc<A: AnySegment>(self) -> Result<A, Error> {
    constructor!(self.alloc())
  }

  /// Creates a new [`AnySegment`] in `memory`, which it borrows until its last handle is gone.
  ///
  /// It begins at the first address there that is a multiple of
  /// [`maximum_alignment`](Self::maximum_alignment) and of 8. From there it takes all of the slice,
  /// but at most 4 GiB less one byte, or as much as [`with_capacity`](Self::with_capacity) says.
  ///
  /// The segment has some data of its own in front of the blocks: see
  /// [`data_offset`](Self::data_offset) and [`data_offset_unify`](Self::data_offset_unify). The rest
  /// of what all handles share takes a small `Box` or two, as for [`alloc`](Self::alloc).
  ///
  /// The other bytes stay as they are, unless [`with_zeroed(true)`](Self::with_zeroed) is set: then
  /// the segment is filled with zeros. The slice consists of [`MaybeUninit`], because a segment can leave
  /// bytes without a value in it, for example in the padding of a type.
  ///
  /// # Errors
  ///
  /// - [`Error::InsufficientSpace`] if the slice does not hold the capacity, or not even the data of
  ///   the segment itself.
  /// - [`Error::OutOfMemory`] if the system has no memory for pages that
  ///   [`with_prefault`](Self::with_prefault) asks for, or, on Linux, does not know these pages
  ///   yet: a part of a stack that nobody has touched.
  /// - `Error::Io(ErrorKind::Unsupported)` for a lock (`with_mlock`) and for huge pages without a
  ///   fallback, as from [`alloc`](Self::alloc).
  ///
  /// ## Example
  ///
  /// ```rust
  /// use core::mem::MaybeUninit;
  /// use rarena_allocator::segment::{AnySegment, SegmentOptions, Segment};
  ///
  /// let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
  ///
  /// let arena = SegmentOptions::new().in_slice::<Segment<'_>>(&mut memory)?;
  /// let mut bytes = arena.alloc_bytes(5)?;
  /// bytes.put_slice(b"hello").unwrap();
  /// assert_eq!(&*bytes, b"hello");
  /// drop(bytes);
  /// drop(arena);
  ///
  /// // The array is free again, and this segment takes a part of it.
  /// let arena = SegmentOptions::new()
  ///   .with_capacity(1024)
  ///   .in_slice::<Segment<'_>>(&mut memory[100..])?;
  /// assert_eq!(arena.capacity(), 1024);
  /// # Ok::<(), rarena_allocator::segment::Error>(())
  /// ```
  #[inline]
  pub fn in_slice<'a, A: Borrows<'a>>(self, memory: &'a mut [MaybeUninit<u8>]) -> Result<A, Error> {
    let memory = NonNull::from(memory);
    // SAFETY: The reference is gone, and its borrow lasts for `'a`. No arena that `Borrows<'a>` lives
    // longer than that, so nobody else uses the slice while this one is there.
    unsafe { constructor!(self.in_slice(memory)) }
  }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
mod open_options;
