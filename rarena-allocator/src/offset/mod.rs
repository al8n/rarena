//! Legacy offset-addressed lock-free arena allocator (`v0.7` surface).

mod allocator;
mod common;
mod error;
mod memory;
mod options;
mod sealed;

#[cfg(test)]
#[macro_use]
mod tests;

use core::{mem, num::NonZeroUsize};

pub use allocator::Allocator;
pub use either;
pub use error::*;
pub use options::*;

#[cold]
#[inline(never)]
fn abort() -> ! {
  #[cfg(feature = "std")]
  {
    std::process::abort()
  }

  #[cfg(not(feature = "std"))]
  {
    struct AbortOnDrop;
    impl Drop for AbortOnDrop {
      fn drop(&mut self) {
        panic!();
      }
    }
    let _guard = AbortOnDrop;
    panic!("reference count overflow");
  }
}

const FREELIST_OFFSET: usize = 1;
const FREELIST_SIZE: usize = mem::size_of::<Freelist>();
const MAGIC_TEXT: [u8; 2] = *b"al";
const MAGIC_TEXT_OFFSET: usize = FREELIST_OFFSET + FREELIST_SIZE;
const MAGIC_TEXT_SIZE: usize = MAGIC_TEXT.len();
const MAGIC_VERISON_OFFSET: usize = MAGIC_TEXT_OFFSET + MAGIC_TEXT_SIZE;
const MAGIC_VERISON_SIZE: usize = mem::size_of::<u16>();
const VERSION_OFFSET: usize = MAGIC_VERISON_OFFSET + MAGIC_VERISON_SIZE;
const VERSION_SIZE: usize = mem::size_of::<u16>();
const CURRENT_VERSION: u16 = 0;
const SENTINEL_SEGMENT_NODE_OFFSET: u32 = u32::MAX;
const SENTINEL_SEGMENT_NODE_SIZE: u32 = u32::MAX;

#[cfg(all(feature = "std", not(target_family = "wasm")))]
static PAGE_SIZE: std::sync::LazyLock<u32> = std::sync::LazyLock::new(|| {
  #[cfg(not(windows))]
  {
    rustix::param::page_size() as u32
  }

  #[cfg(windows)]
  {
    use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};

    unsafe {
      let mut system_info: SYSTEM_INFO = core::mem::zeroed();
      GetSystemInfo(&mut system_info);
      system_info.dwPageSize
    }
  }
});

#[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
static PAGE_SIZE: &u32 = &4096;

/// Enumeration of possible methods to seek within an [`Allocator`].
#[derive(Copy, PartialEq, Eq, Clone, Debug)]
pub enum ArenaPosition {
  /// Sets the offset to the provided number of bytes.
  Start(u32),

  /// Sets the offset to the capacity of the allocator minus the provided number of bytes.
  End(u32),

  /// Sets the offset to the current position plus the specified number of
  /// bytes.
  ///
  /// It is possible to seek beyond the end of an object, but it's an error to
  /// seek before byte 0.
  Current(i64),
}

bitflags::bitflags! {
  #[derive(Clone, Copy)]
  pub(crate) struct MemoryFlags: u8 {
    const ON_DISK = 0b0000_0001;
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    const MMAP = 0b0000_0010;
  }
}

/// The memory chunk allocated from the allocator.
pub trait Buffer {
  /// Returns how many bytes of accessible buffer occupies.
  fn capacity(&self) -> usize;

  /// Returns the accessible offset to the pointer of the allocator.
  fn offset(&self) -> usize;

  /// Returns how many bytes of the whole buffer occupies.
  fn buffer_capacity(&self) -> usize;

  /// Returns the offset to the pointer of the allocator.
  fn buffer_offset(&self) -> usize;

  /// Detach the value from the ARENA, which means when the value is dropped,
  /// the underlying buffer will not be collected for futhur allocation.
  ///
  /// ## Safety
  /// - The caller must ensure the value is dropped before the ARENA is dropped.
  unsafe fn detach(&mut self);

  /// Flush the buffer to the disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn flush(&self) -> std::io::Result<()>;

  /// Asynchronously flush the buffer to the disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn flush_async(&self) -> std::io::Result<()>;
}

#[inline]
fn write_sanity(freelist: u8, magic_version: u16, data: &mut [u8]) {
  data[FREELIST_OFFSET] = freelist;
  data[MAGIC_TEXT_OFFSET..MAGIC_TEXT_OFFSET + MAGIC_TEXT_SIZE].copy_from_slice(&MAGIC_TEXT);
  data[MAGIC_VERISON_OFFSET..MAGIC_VERISON_OFFSET + MAGIC_VERISON_SIZE]
    .copy_from_slice(&magic_version.to_le_bytes());
  data[VERSION_OFFSET..VERSION_OFFSET + VERSION_SIZE]
    .copy_from_slice(&CURRENT_VERSION.to_le_bytes());
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn sanity_check(
  freelist: Option<Freelist>,
  magic_version: u16,
  data: &[u8],
) -> std::io::Result<Freelist> {
  let stored_freelist = data[FREELIST_OFFSET];
  let stored_freelist = Freelist::try_from(stored_freelist).map_err(invalid_data)?;

  if let Some(freelist) = freelist
    && stored_freelist != freelist
  {
    return Err(bad_freelist());
  }

  let stored_magic_version: u16 = u16::from_le_bytes(
    data[MAGIC_VERISON_OFFSET..MAGIC_VERISON_OFFSET + MAGIC_VERISON_SIZE]
      .try_into()
      .unwrap(),
  );
  let version: u16 = u16::from_le_bytes(
    data[VERSION_OFFSET..VERSION_OFFSET + VERSION_SIZE]
      .try_into()
      .unwrap(),
  );

  if stored_magic_version != magic_version {
    return Err(invalid_data(MagicVersionMismatch::new(
      magic_version,
      stored_magic_version,
    )));
  }

  if version != CURRENT_VERSION {
    return Err(invalid_data(VersionMismatch::new(CURRENT_VERSION, version)));
  }

  if data[MAGIC_TEXT_OFFSET..MAGIC_TEXT_OFFSET + MAGIC_TEXT_SIZE] != MAGIC_TEXT {
    return Err(bad_magic());
  }
  Ok(stored_freelist)
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn invalid_data<E: std::error::Error + Send + Sync + 'static>(e: E) -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidData, e)
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn invalid_input<E: Into<std::boxed::Box<dyn std::error::Error + Send + Sync>>>(
  e: E,
) -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidInput, e)
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn range_out_of_bounds(offset: usize, len: usize, cap: usize) -> std::io::Error {
  #[derive(Debug)]
  struct Err {
    offset: usize,
    len: usize,
    cap: usize,
  }

  impl std::fmt::Display for Err {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      write!(
        f,
        "range [{}..{}] out of bounds (cap={})",
        self.offset, self.len, self.cap
      )
    }
  }

  impl std::error::Error for Err {}

  std::io::Error::new(std::io::ErrorKind::InvalidInput, Err { offset, len, cap })
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn bad_magic() -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidData, "arena has bad magic")
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn bad_freelist() -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidData, "freelist mismatch")
}

#[inline]
const fn decode_segment_node(val: u64) -> (u32, u32) {
  ((val >> 32) as u32, val as u32)
}

#[inline]
const fn encode_segment_node(size: u32, next: u32) -> u64 {
  ((size as u64) << 32) | next as u64
}

/// Calculates the aligned offset for a given type `T` starting from `current_offset`.
///
/// This function aligns the given `current_offset` to the next boundary that satisfies the alignment requirements of type `T`.
///
/// # Parameters
///
/// - `current_offset`: The initial offset that needs to be aligned.
///
/// # Returns
///
/// The aligned offset that is the next multiple of the alignment requirement of type `T`.
///
/// ## Examples
///
/// ```ignore
/// use std::mem;
///
/// #[repr(C, align(8))]
/// struct Meta {
///     a: u64,
///     b: u64,
/// }
///
/// let initial_offset: u32 = 1;
/// let aligned_offset = align_offset::<Meta>(initial_offset);
/// assert_eq!(aligned_offset, 8);
/// ```
///
/// # Explanation
///
/// - Given an `alignment` of type `T`, this function calculates the next aligned offset from `current_offset`.
/// - It ensures that the result is a multiple of `alignment` by adding `alignment - 1` to `current_offset` and then clearing the lower bits using bitwise AND with the negation of `alignment - 1`.
///
/// ```ignore
/// let alignment = mem::align_of::<T>() as u32;
/// (current_offset + alignment - 1) & !(alignment - 1)
/// ```
#[inline]
pub const fn align_offset<T>(current_offset: u32) -> u32 {
  let alignment = core::mem::align_of::<T>() as u32;
  (current_offset + alignment - 1) & !(alignment - 1)
}

// The backing allocation can be less aligned than T. Only the low address
// bits determine padding, even when the hypothetical cursor wraps usize.
#[inline]
fn align_offset_for_base<T>(base: *const u8, current_offset: u32) -> Option<u32> {
  let addr = base.addr().wrapping_add(current_offset as usize);
  let padding = addr.wrapping_neg() & (mem::align_of::<T>() - 1);
  current_offset.checked_add(u32::try_from(padding).ok()?)
}

#[inline]
fn aligned_bytes_size<T>(arena: &impl Allocator, extra: u32) -> Result<u32, Error> {
  u32::try_from(mem::size_of::<T>())
    .ok()
    .and_then(|size| size.checked_add(extra))
    .ok_or_else(|| Error::InsufficientSpace {
      requested: u32::MAX,
      available: arena.remaining() as u32,
    })
}

// An overflowing bump end can still leave room for the request in a lower segment.
#[inline]
fn aligned_bytes_end<T>(base: *const u8, allocated: u32, size: u32, cap: u32) -> Option<u32> {
  align_offset_for_base::<T>(base, allocated)?
    .checked_add(size)
    .filter(|&end| end <= cap)
}

// Exact aligned size needed within a candidate segment whose payload starts at data_offset.
#[inline]
fn aligned_segment_size<T>(base: *const u8, data_offset: u32, requested: u32) -> Option<u32> {
  let addr = base.addr().wrapping_add(data_offset as usize);
  let padding = addr.wrapping_neg() & (mem::align_of::<T>() - 1);
  requested.checked_add(u32::try_from(padding).ok()?)
}

#[cfg(feature = "std")]
macro_rules! write_byte_order {
  ($write_name:ident::$put_name:ident::$converter:ident($ty:ident, $endian:literal)) => {
    paste::paste! {
      #[doc = "Write a `" $ty "` value into the buffer in " $endian " byte order, return an error if the buffer does not have enough space."]
      #[inline]
      #[cfg(feature = "std")]
      pub fn $write_name(&mut self, value: $ty) -> std::io::Result<()> {
        self.$put_name(value).map_err(|e| std::io::Error::new(std::io::ErrorKind::WriteZero, e))
      }
    }
  }
}

macro_rules! put_byte_order {
  ($name:ident::$converter:ident($ty:ident, $endian:literal)) => {
    paste::paste! {
      #[doc = "Put a `" $ty "` value into the buffer in " $endian " byte order, return an error if the buffer does not have enough space."]
      #[inline]
      pub fn $name(&mut self, value: $ty) -> Result<(), InsufficientSpace> {
        const SIZE: NonZeroUsize = NonZeroUsize::new(core::mem::size_of::<$ty>()).unwrap();

        if self.len + SIZE.get() > self.capacity() {
          return Err(InsufficientSpace::new(SIZE, self.capacity() - self.len));
        }

        // SAFETY: We have checked the buffer size.
        unsafe { self. [< $name _unchecked >](value); }
        Ok(())
      }

      #[doc = "Put a `" $ty "` value into the buffer in " $endian " byte order, without doing bounds checking."]
      ///
      #[doc = "For a safe alternative see [`" $name "`](Self::" $name ")."]
      ///
      /// ## Safety
      ///
      /// Calling this method if the buffer does not have enough space to hold the value is *[undefined behavior]*.
      ///
      /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
      #[inline]
      pub unsafe fn [< $name _unchecked >] (&mut self, value: $ty) {
        const SIZE: usize = core::mem::size_of::<$ty>();

        let cur = self.len;
        let buf = self.buffer_mut();
        buf[cur..cur + SIZE].copy_from_slice(&value.$converter());
        self.len += SIZE;
      }
    }
  }
}

#[cfg(feature = "std")]
macro_rules! write_varint {
  ($write_name:ident::$put_name:ident($ty:ident)) => {
    paste::paste! {
      #[doc = "Write a `" $ty "` value into the buffer in LEB128 format, return number of bytes written on success, or an error if the buffer does not have enough space."]
      #[inline]
      #[cfg(feature = "std")]
      pub fn $write_name(&mut self, value: $ty) -> std::io::Result<NonZeroUsize> {
        self.$put_name(value).map_err(|e| std::io::Error::new(std::io::ErrorKind::WriteZero, e))
      }
    }
  }
}

macro_rules! put_varint {
  ($name:ident($ty:ident)) => {
    paste::paste! {
      #[doc = "Put a `" $ty "` value into the buffer in LEB128 format, return an error if the buffer does not have enough space."]
      ///
      /// Returns the number of bytes written.
      #[inline]
      pub fn $name(&mut self, value: $ty) -> Result<NonZeroUsize, varing::ConstEncodeError> {
        let buf = unsafe {
          core::slice::from_raw_parts_mut(self.as_mut_ptr().add(self.len), self.capacity() - self.len)
        };
        varing::[< encode_ $ty _varint_to >](value, buf)
          .inspect(|len| self.len += len.get())
          .map_err(Into::into)
      }

      #[doc = "Put a `" $ty "` value into the buffer in LEB128 format, without doing error checking."]
      ///
      /// Returns the number of bytes written.
      ///
      /// # Panics
      ///
      #[doc = "- If the buffer does not have enough space to hold the `" $ty "`."]
      #[inline]
      pub fn [< $name _unchecked >] (&mut self, value: $ty) -> NonZeroUsize {
        let buf = unsafe {
          core::slice::from_raw_parts_mut(self.as_mut_ptr().add(self.len), self.capacity() - self.len)
        };
        varing::[< encode_ $ty _varint_to >] (value, buf).inspect(|len| self.len += len.get()).unwrap()
      }
    }
  }
}

trait ArenaSource {
  type Arena: Allocator;

  fn arena_ref(&self) -> Option<&Self::Arena>;
}

impl<A: Allocator> ArenaSource for &A {
  type Arena = A;

  #[inline]
  fn arena_ref(&self) -> Option<&A> {
    Some(self)
  }
}

impl<A: Allocator> ArenaSource for either::Either<A, core::ptr::NonNull<u8>> {
  type Arena = A;

  #[inline]
  fn arena_ref(&self) -> Option<&A> {
    self.as_ref().left()
  }
}

macro_rules! impl_bytes_mut_utils {
  (align) => {
    /// Advance the buffer length by the padding needed to align `T`.
    ///
    /// Returns an aligned pointer without reserving space for the value.
    #[inline]
    pub fn align_to<T>(&mut self) -> Result<core::ptr::NonNull<T>, InsufficientSpace> {
      self.aligned_ptr::<T>(0)
    }

    #[inline]
    fn aligned_ptr<T>(&mut self, size: usize) -> Result<core::ptr::NonNull<T>, InsufficientSpace> {
      if mem::size_of::<T>() == 0 {
        return Ok(core::ptr::NonNull::dangling());
      }
      if let Some(arena) = ArenaSource::arena_ref(&self.arena)
        && arena.is_ondisk()
        && mem::align_of::<T>() > arena.page_size()
      {
        return Err(InsufficientSpace::new(
          NonZeroUsize::new(size.max(1)).unwrap(),
          0,
        ));
      }

      let cursor = self.as_mut_ptr().wrapping_add(self.len);
      let padding = cursor.align_offset(mem::align_of::<T>());
      let available = self.capacity() - self.len;
      if padding > available || size > available - padding {
        let needed = NonZeroUsize::new(padding.saturating_add(size)).unwrap();
        return Err(InsufficientSpace::new(needed, available));
      }

      self.len += padding;
      // SAFETY: The aligned cursor is within the visible buffer or at its end.
      Ok(unsafe {
        core::ptr::NonNull::new_unchecked(cursor.add(padding).cast::<T>())
      })
    }

    /// Set the buffer length.
    ///
    /// # Panics
    /// - If `len` is greater than the capacity of the buffer.
    #[inline]
    pub fn set_len(&mut self, len: usize) {
      if len > self.capacity() {
        panic!("length out of bounds");
      }

      if len == self.len {
        return;
      }

      let olen = self.len;
      self.len = len;
      if len > olen {
        unsafe { core::ptr::write_bytes(self.as_mut_ptr().add(olen), 0, len - olen) };
      } else {
        unsafe { core::ptr::write_bytes(self.as_mut_ptr().add(len), 0, olen - len) };
      }
    }

    /// Put `T` into the buffer, return an error if the buffer does not have enough space.
    ///
    /// You may want to use `put_aligned` instead of this method.
    ///
    /// ## Safety
    ///
    /// - Must invoke `align_to` before invoking this method, if `T` is not ZST.
    /// - If `T` needs to be dropped and callers invoke [`detach`](crate::offset::Buffer::detach),
    ///   then the caller must ensure that the `T` is dropped before the allocator is dropped.
    ///   Otherwise, it will lead to memory leaks.
    ///
    /// - If this is file backed allocator, then `T` must be recoverable from bytes.
    ///   1. Types require allocation are not recoverable.
    ///   2. Pointers are not recoverable, like `*const T`, `*mut T`, `NonNull` and any structs contains pointers,
    ///      although those types are on stack, but they cannot be recovered, when reopens the file.
    pub unsafe fn put<T>(&mut self, val: T) -> Result<&mut T, InsufficientSpace> { unsafe {
      let size = core::mem::size_of::<T>();

      if size == 0 {
        // Even an empty buffer or an unaligned cursor must yield an aligned ZST reference.
        let mut ptr = core::ptr::NonNull::<T>::dangling();
        ptr.as_ptr().write(val);
        return Ok(ptr.as_mut());
      }

      if self.len.checked_add(size).is_none_or(|end| end > self.capacity()) {
        return Err(InsufficientSpace::new(NonZeroUsize::new(size).unwrap(), self.capacity() - self.len));
      }

      // SAFETY: We have checked the buffer size.
      let ptr = self.as_mut_ptr().add(self.len).cast::<T>();
      ptr.write(val);
      self.len += size;
      Ok(&mut *ptr)
    }}

    /// Put `T` into the buffer, return an error if the buffer does not have enough space.
    ///
    /// ## Safety
    ///
    /// - If `T` needs to be dropped and callers invoke [`RefMut::detach`](crate::offset::RefMut::detach),
    ///   then the caller must ensure that the `T` is dropped before the allocator is dropped.
    ///   Otherwise, it will lead to memory leaks.
    ///
    /// - If this is file backed allocator, then `T` must be recoverable from bytes.
    ///   1. Types require allocation are not recoverable.
    ///   2. Pointers are not recoverable, like `*const T`, `*mut T`, `NonNull` and any structs contains pointers,
    ///      although those types are on stack, but they cannot be recovered, when reopens the file.
    pub unsafe fn put_aligned<T>(&mut self, val: T) -> Result<&mut T, InsufficientSpace> { unsafe {
      let size = mem::size_of::<T>();
      let mut ptr = self.aligned_ptr::<T>(size)?;

      ptr.as_ptr().write(val);
      self.len += size;
      Ok(ptr.as_mut())
    }}
  };
  (slice) => {
    /// Put a bytes slice into the buffer, return an error if the buffer does not have enough space.
    #[inline]
    pub fn put_slice(&mut self, slice: &[u8]) -> Result<(), InsufficientSpace> {
      let size = slice.len();

      if self.len + size > self.capacity() {
        return Err(InsufficientSpace::new(NonZeroUsize::new(size).unwrap(), self.capacity() - self.len));
      }

      // SAFETY: We have checked the buffer size.
      unsafe { self.put_slice_unchecked(slice); }
      Ok(())
    }

    /// Put a bytes slice into the buffer, without doing bounds checking.
    ///
    /// For a safe alternative see [`put_slice`](Self::put_slice).
    ///
    /// ## Safety
    ///
    /// Calling this method if the buffer does not have enough space to hold the slice is *[undefined behavior]*.
    ///
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[inline]
    pub unsafe fn put_slice_unchecked(&mut self, slice: &[u8]) {
      let size = slice.len();
      let cur = self.len;
      let buf = self.buffer_mut();
      buf[cur..cur + size].copy_from_slice(slice);
      self.len += size;
    }
  };
  ($($ty:ident), +$(,)?) => {
    $(
      paste::paste! {
        put_byte_order!([< put_ $ty _be>]::to_be_bytes($ty, "big-endian"));
        put_byte_order!([< put_ $ty _le >]::to_le_bytes($ty, "little-endian"));
        put_byte_order!([< put_ $ty _ne >]::to_ne_bytes($ty, "native-endian"));
        #[cfg(feature="std")]
        write_byte_order!([< write_ $ty _be>]::[< put_ $ty _be>]::to_be_bytes($ty, "big-endian"));
        #[cfg(feature="std")]
        write_byte_order!([< write_ $ty _le >]::[< put_ $ty _le >]::to_le_bytes($ty, "little-endian"));
        #[cfg(feature="std")]
        write_byte_order!([< write_ $ty _ne >]::[< put_ $ty _ne >]::to_ne_bytes($ty, "native-endian"));
      }
    )*
  };
  (leb($($ty:ident), +$(,)?)) => {
    $(
      paste::paste! {
        put_varint!([< put_ $ty _varint>]($ty));
        #[cfg(feature="std")]
        write_varint!([< write_ $ty _varint>]::[< put_ $ty _varint>]($ty));
      }
    )*
  };
  (8) => {
    /// Put a `u8` value into the buffer, return an error if the buffer does not have enough space.
    #[inline]
    pub fn put_u8(&mut self, value: u8) -> Result<(), InsufficientSpace> {
      const SIZE: NonZeroUsize = NonZeroUsize::new(core::mem::size_of::<u8>()).unwrap();

      if self.len + SIZE.get() > self.capacity() {
        return Err(InsufficientSpace::new(SIZE, self.capacity() - self.len));
      }

      // SAFETY: We have checked the buffer size.
      unsafe { self.put_u8_unchecked(value); }
      Ok(())
    }

    /// Put a `u8` value into the buffer, without doing bounds checking.
    ///
    /// For a safe alternative see [`put_u8`](Self::put_u8).
    ///
    /// ## Safety
    ///
    /// Calling this method if the buffer does not have enough space to hold the value is *[undefined behavior]*.
    ///
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[inline]
    pub unsafe fn put_u8_unchecked(&mut self, value: u8) {
      let cur = self.len;
      let buf = self.buffer_mut();
      buf[cur] = value;
      self.len += 1;
    }

    /// Put a `i8` value into the buffer, return an error if the buffer does not have enough space.
    #[inline]
    pub fn put_i8(&mut self, value: i8) -> Result<(), InsufficientSpace> {
      self.put_u8(value as u8)
    }

    /// Put a `i8` value into the buffer, without doing bounds checking.
    ///
    /// For a safe alternative see [`put_i8`](Self::put_i8).
    ///
    /// ## Safety
    ///
    /// Calling this method if the buffer does not have enough space to hold the value is *[undefined behavior]*.
    ///
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[inline]
    pub unsafe fn put_i8_unchecked(&mut self, value: i8) { unsafe {
      self.put_u8_unchecked(value as u8)
    }}
  };
}

macro_rules! get_byte_order {
  ($name:ident::$converter:ident($ty:ident, $endian:literal)) => {
    paste::paste! {
      #[doc = "Get a `" $ty "` value from the buffer in " $endian " byte order, return an error if the buffer does not have enough bytes."]
      #[inline]
      pub fn $name(&mut self) -> Result<$ty, InsufficientData> {
        const SIZE: NonZeroUsize = NonZeroUsize::new(core::mem::size_of::<$ty>()).unwrap();

        if self.len < SIZE.get() {
          return Err(InsufficientData::with_required(SIZE, self.len));
        }

        // SAFETY: We have checked the buffer size.
        unsafe { Ok(self.[< $name _unchecked >]()) }
      }

      #[doc = "Get a `" $ty "` value from the buffer in " $endian " byte order, without doing bounds checking."]
      ///
      #[doc = "For a safe alternative see [`" $name "`](Self::" $name ")."]
      ///
      /// ## Safety
      ///
      /// Calling this method if the buffer does not have enough bytes to read the value is *[undefined behavior]*.
      ///
      /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
      #[inline]
      pub unsafe fn [< $name _unchecked >](&mut self) -> $ty {
        const SIZE: NonZeroUsize = NonZeroUsize::new(core::mem::size_of::<$ty>()).unwrap();

        let cur = self.len - SIZE.get();
        let buf = self.buffer();
        let value = <$ty>::$converter(buf[cur..cur + SIZE.get()].try_into().unwrap());
        self.len -= SIZE.get();
        value
      }
    }
  }
}

macro_rules! get_varint {
  ($name:ident($ty:ident)) => {
    paste::paste! {
      #[doc = "Get a `" $ty "` value from the buffer in LEB128 format, return an error if the buffer does not have a valid LEB128 format `" $ty "`."]
      ///
      /// # Returns
      ///
      /// - The first element of the tuple is the number of bytes read from the buffer.
      /// - The second element of the tuple is the decoded value.
      #[doc = "- The second element of the tuple is the decoded `" $ty "`."]
      #[inline]
      pub fn $name(&self) -> Result<(NonZeroUsize, $ty), varing::ConstDecodeError> {
        varing::[< decode_ $ty _varint >](self)
          .map(|(bytes, value)| (bytes, value as $ty))
      }

      #[doc = "Get a `" $ty "` value from the buffer in LEB128 format, without doing checking."]
      ///
      #[doc = "For a safe alternative see [`" $name "`](Self::" $name ")."]
      ///
      /// # Panics
      ///
      #[doc = "- If the buffer does not have a valid LEB128 format `" $ty "`."]
      #[inline]
      pub fn [< $name _unchecked >](&mut self) -> (NonZeroUsize, $ty) {
        varing::[< decode_ $ty _varint >](self)
          .map(|(bytes, value)| (bytes, value as $ty))
          .unwrap()
      }
    }
  }
}

macro_rules! impl_bytes_utils {
  (slice) => {
    /// Get a byte slice from the buffer, return an error if the buffer does not have enough bytes.
    #[inline]
    pub fn get_slice(&self, size: usize) -> Result<&[u8], InsufficientData> {
      if self.len < size {
        return Err(InsufficientData::with_required(NonZeroUsize::new(size).unwrap(), self.len));
      }

      // SAFETY: We have checked the buffer size.
      unsafe { Ok(self.get_slice_unchecked(size)) }
    }

    /// Get a byte slice from the buffer, without doing bounds checking.
    ///
    /// For a safe alternative see [`get_slice`](Self::get_slice).
    ///
    /// ## Safety
    ///
    /// Calling this method if the buffer does not have enough bytes to read the slice is *[undefined behavior]*.
    ///
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[inline]
    pub unsafe fn get_slice_unchecked(&self, size: usize) -> &[u8] {
      let buf = self.buffer();
      &buf[..size]
    }

    /// Get a mutable byte slice from the buffer, return an error if the buffer does not have enough bytes.
    #[inline]
    pub fn get_slice_mut(&mut self, size: usize) -> Result<&mut [u8], InsufficientData> {
      if self.len < size {
        return Err(InsufficientData::with_required(NonZeroUsize::new(size).unwrap(), self.len));
      }

      // SAFETY: We have checked the buffer size.
      unsafe { Ok(self.get_slice_mut_unchecked(size)) }
    }

    /// Get a mutable byte slice from the buffer, without doing bounds checking.
    ///
    /// For a safe alternative see [`get_slice_mut`](Self::get_slice_mut).
    ///
    /// ## Safety
    ///
    /// Calling this method if the buffer does not have enough bytes to read the slice is *[undefined behavior]*.
    ///
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[inline]
    pub unsafe fn get_slice_mut_unchecked(&mut self, size: usize) -> &mut [u8] {
      let buf = self.buffer_mut();
      &mut buf[..size]
    }
  };
  ($($ty:ident), +$(,)?) => {
    $(
      paste::paste! {
        get_byte_order!([< get_ $ty _be >]::from_be_bytes($ty, "big-endian"));
        get_byte_order!([< get_ $ty _le >]::from_le_bytes($ty, "little-endian"));
        get_byte_order!([< get_ $ty _ne >]::from_ne_bytes($ty, "native-endian"));
      }
    )*
  };
  (leb($($ty:ident), +$(,)?)) => {
    $(
      paste::paste! {
        get_varint!([< get_ $ty _varint >]($ty));
      }
    )*
  };
  (8) => {
    /// Get a `u8` value from the buffer, return an error if the buffer does not have enough bytes.
    #[inline]
    pub fn get_u8(&mut self) -> Result<u8, InsufficientData> {
      if self.len < 1 {
        return Err(InsufficientData::with_required(NonZeroUsize::new(1).unwrap(), self.len));
      }

      // SAFETY: We have checked the buffer size.
      unsafe { Ok(self.get_u8_unchecked()) }
    }

    /// Get a `u8` value from the buffer, without doing bounds checking.
    ///
    /// For a safe alternative see [`get_u8`](Self::get_u8).
    ///
    /// ## Safety
    ///
    /// Calling this method if the buffer does not have enough bytes to read the value is *[undefined behavior]*.
    ///
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[inline]
    pub unsafe fn get_u8_unchecked(&mut self) -> u8 {
      let cur = self.len - 1;
      let buf = self.buffer();
      let value = buf[cur];
      self.len -= 1;
      value
    }

    /// Get a `i8` value from the buffer, return an error if the buffer does not have enough bytes.
    #[inline]
    pub fn get_i8(&mut self) -> Result<i8, InsufficientData> {
      self.get_u8().map(|v| v as i8)
    }

    /// Get a `i8` value from the buffer, without doing bounds checking.
    ///
    /// For a safe alternative see [`get_i8`](Self::get_i8).
    ///
    /// ## Safety
    ///
    /// Calling this method if the buffer does not have enough bytes to read the value is *[undefined behavior]*.
    ///
    /// [undefined behavior]: https://doc.rust-lang.org/reference/behavior-considered-undefined.html
    #[inline]
    pub unsafe fn get_i8_unchecked(&mut self) -> i8 { unsafe {
      self.get_u8_unchecked() as i8
    }}
  };
}

#[cfg(feature = "std")]
macro_rules! impl_write_in {
  () => {
    #[inline]
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
      self
        .put_slice(buf)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::WriteZero, e))
        .map(|_| buf.len())
    }

    #[inline(always)]
    fn flush(&mut self) -> std::io::Result<()> {
      Ok(())
    }
  };
}

macro_rules! impl_write {
  ($ident: ident) => {
    #[cfg(feature = "std")]
    impl std::io::Write for $ident {
      impl_write_in!();
    }
  };
  ($ident: ident<'a>) => {
    #[cfg(feature = "std")]
    impl<'a> std::io::Write for $ident<'a> {
      impl_write_in!();
    }
  };
  ($ident: ident<T>) => {
    #[cfg(feature = "std")]
    impl<T> std::io::Write for $ident<T> {
      impl_write_in!();
    }
  };
  ($ident: ident<A>) => {
    #[cfg(feature = "std")]
    impl<A: $crate::offset::Allocator> std::io::Write for $ident<A> {
      impl_write_in!();
    }
  };
  ($ident: ident<'a, A>) => {
    #[cfg(feature = "std")]
    impl<A: $crate::offset::Allocator> std::io::Write for $ident<'_, A> {
      impl_write_in!();
    }
  };
}

/// The metadata of the structs allocated from ARENA.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Meta {
  parent_ptr: *const u8,
  memory_offset: u32,
  memory_size: u32,
  ptr_offset: u32,
  ptr_size: u32,
}

unsafe impl Send for Meta {}
unsafe impl Sync for Meta {}

impl Meta {
  #[inline]
  const fn null(parent_ptr: *const u8) -> Self {
    Self {
      parent_ptr,
      memory_offset: 0,
      memory_size: 0,
      ptr_offset: 0,
      ptr_size: 0,
    }
  }

  #[inline]
  const fn new(parent_ptr: *const u8, memory_offset: u32, memory_size: u32) -> Self {
    Self {
      parent_ptr,
      memory_offset,
      memory_size,
      // just set the ptr_offset to the memory_offset, and ptr_size to the memory_size.
      // we will align the ptr_offset and ptr_size when it should be aligned.
      ptr_offset: memory_offset,
      ptr_size: memory_size,
    }
  }

  #[inline]
  unsafe fn clear<A: Allocator>(&self, arena: &A) {
    unsafe {
      let ptr = arena.raw_mut_ptr().add(self.ptr_offset as usize);
      core::ptr::write_bytes(ptr, 0, self.ptr_size as usize);
    }
  }

  #[inline]
  fn align_to<T>(&mut self) {
    self.align_bytes_to::<T>();
    let size = u32::try_from(mem::size_of::<T>()).expect("type size checked before allocation");
    assert!(size <= self.ptr_size, "type exceeds its backing allocation");
    self.ptr_size = size;
  }

  #[inline]
  fn align_bytes_to<T>(&mut self) {
    // The bump path reserves exact padding and the freelist reserves the maximum.
    self.ptr_offset = align_offset_for_base::<T>(self.parent_ptr, self.memory_offset)
      .expect("aligned offset exceeds arena range");
    self.ptr_size = self
      .memory_offset
      .checked_add(self.memory_size)
      .and_then(|end| end.checked_sub(self.ptr_offset))
      .expect("aligned payload exceeds its backing allocation");
  }
}

mod bytes;
pub use bytes::*;

mod object;
pub use object::*;

#[cfg(feature = "allocator_api2")]
macro_rules! impl_core_allocator {
  ($arena:ty, $($mod:ident)::+) => {
    fn allocate(
      &self,
      layout: core::alloc::Layout,
    ) -> Result<core::ptr::NonNull<[u8]>, $($mod)::+::AllocError> {
      if layout.size() == 0 {
        return Ok(core::ptr::NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
      }

      // We store an 8-byte header (memory_offset: u32, memory_size: u32) before the
      // user-visible pointer. Over-allocate to guarantee alignment after this header.
      let header_size = core::mem::size_of::<u32>() * 2; // 8 bytes
      let align = layout.align();
      // Total extra: header + worst-case alignment padding
      let extra = header_size
        .checked_add(align)
        .and_then(|v| v.checked_sub(1))
        .ok_or($($mod)::+::AllocError)?;
      let total = layout
        .size()
        .checked_add(extra)
        .and_then(|v| u32::try_from(v).ok())
        .ok_or($($mod)::+::AllocError)?;

      let mut buf = Allocator::alloc_bytes(self, total).map_err(|_| $($mod)::+::AllocError)?;

      let memory_offset = Buffer::buffer_offset(&buf) as u32;
      let memory_size = Buffer::buffer_capacity(&buf) as u32;

      // Detach so the arena doesn't dealloc when BytesRefMut drops
      unsafe { Buffer::detach(&mut buf) };

      // Use the arena's raw pointer for provenance that outlives the BytesRefMut
      let base_ptr = Allocator::raw_mut_ptr(self);

      // Find the aligned pointer after the header
      let buf_ptr = unsafe { base_ptr.add(memory_offset as usize) };
      let header_end = unsafe { buf_ptr.add(header_size) };
      let aligned_ptr = {
        let addr = header_end as usize;
        let aligned_addr = (addr + align - 1) & !(align - 1);
        let offset = aligned_addr - addr;
        unsafe { header_end.add(offset) }
      };

      // Write the memory_offset and memory_size just before the aligned pointer
      unsafe {
        let meta_ptr = aligned_ptr.sub(header_size);
        core::ptr::write_unaligned(meta_ptr as *mut u32, memory_offset);
        core::ptr::write_unaligned(
          meta_ptr.add(core::mem::size_of::<u32>()) as *mut u32,
          memory_size,
        );
      }

      let ptr = unsafe { core::ptr::NonNull::new_unchecked(aligned_ptr) };
      Ok(core::ptr::NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    unsafe fn deallocate(&self, ptr: core::ptr::NonNull<u8>, layout: core::alloc::Layout) {
      if layout.size() == 0 {
        return;
      }

      unsafe {
        let header_size = core::mem::size_of::<u32>() * 2;
        // Compute the offset of the metadata within the arena from the returned pointer.
        // We use the arena's raw pointer for provenance to avoid Stacked Borrows issues,
        // since the returned pointer's tag may not cover the metadata region.
        let base_ptr = Allocator::raw_mut_ptr(self);
        let ptr_offset = ptr.as_ptr().offset_from(base_ptr) as usize;
        let meta_ptr = base_ptr.add(ptr_offset - header_size);
        let memory_offset = core::ptr::read_unaligned(meta_ptr as *const u32);
        let memory_size =
          core::ptr::read_unaligned(meta_ptr.add(core::mem::size_of::<u32>()) as *const u32);
        Allocator::dealloc(self, memory_offset, memory_size);
      }
    }
  };
}

/// Lock-free allocator allocator can be used in concurrent environments.
#[cfg(target_has_atomic = "64")]
#[cfg_attr(docsrs, doc(cfg(target_has_atomic = "64")))]
pub mod sync;

/// allocator allocator for single-threaded environments.
pub mod unsync;
