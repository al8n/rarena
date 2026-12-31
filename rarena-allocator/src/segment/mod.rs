//! Offset-addressed lock-free and single-threaded arena allocators with persistence support.
//!
//! Threads share a [`Segment`], and an [`LocalSegment`] is for one thread. [`SegmentOptions`] make
//! either, in one of these places:
//!
//! | Memory     | Constructor                                                    | What it is                                       |
//! |------------|----------------------------------------------------------------|--------------------------------------------------|
//! | The heap   | [`SegmentOptions::alloc`]                                             | One block of the global allocator                |
//! | The system | `SegmentOptions::map_anon`                                            | An anonymous memory map                          |
//! | A file     | `SegmentOptions::map_mut`, `map`, `map_copy` and `map_copy_read_only` | A map of the file, which can be opened again     |
//! | Yours      | [`SegmentOptions::in_slice`]                                          | A slice of any lifetime, which the arena borrows |
//!
//! The lifetime of an arena says how long its memory is there. The first three have memory of their
//! own, so they are an `Segment<'static>`.

mod allocator;
mod bytes;
mod common;
mod contiguous;
mod error;
pub(crate) mod freelist;
mod memory;
mod object;
mod options;
mod pages;
mod read_only;
mod sealed;
mod stats;
mod sub_bump;
#[cfg(all(feature = "tracing", target_has_atomic = "ptr"))]
pub(crate) mod tracing_export;
mod vacant;

#[cfg(test)]
#[macro_use]
mod tests;

use core::{mem, num::NonZeroUsize};

pub use crate::page_policy::{HugePageFallback, HugePagePolicy, PreFault};
pub use allocator::{AnySegment, Borrows};
pub use bytes::*;
pub use contiguous::{
  ContiguousLayout, ContiguousPublished, ContiguousReservation, LayoutPart, MAX_CONTIGUOUS_PARTS,
};
pub use error::*;
pub use object::*;
pub use options::*;
pub use read_only::ReadOnlyView;
pub use stats::SegmentStats;
pub use sub_bump::{SubBump, SubBumpOwned, SubBumpStats};
#[cfg(target_has_atomic = "64")]
#[cfg_attr(docsrs, doc(cfg(target_has_atomic = "64")))]
pub use sync::Segment;
pub use unsync::LocalSegment;
pub use vacant::{PublishedSpan, VacantBuffer, VacantBufferOwned, VacantSlice};

/// For the benchmarks and tests of this crate. Not part of its interface.
#[doc(hidden)]
pub mod __private {
  pub use super::freelist::measure_v1_freelist_steps;
}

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

pub(crate) const PREAMBLE_SIZE: usize = 8;
pub(crate) const PREAMBLE_FLAGS_OFFSET: usize = 0;
pub(crate) const ENDIAN_BIG_BIT: u8 = 0b0000_0001;
pub(crate) const FREELIST_OFFSET: usize = 1;
const FREELIST_SIZE: usize = arena::size_of::<Freelist>();
pub(crate) const MAGIC_TEXT: [u8; 2] = *b"al";
pub(crate) const MAGIC_TEXT_OFFSET: usize = FREELIST_OFFSET + FREELIST_SIZE;
pub(crate) const MAGIC_TEXT_SIZE: usize = MAGIC_TEXT.len();
pub(crate) const MAGIC_VERSION_OFFSET: usize = MAGIC_TEXT_OFFSET + MAGIC_TEXT_SIZE;
pub(crate) const MAGIC_VERSION_SIZE: usize = arena::size_of::<u16>();
pub(crate) const VERSION_OFFSET: usize = MAGIC_VERSION_OFFSET + MAGIC_VERSION_SIZE;
pub(crate) const VERSION_SIZE: usize = arena::size_of::<u16>();
#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
pub(crate) const V0_VERSION: u16 = FormatVersion::V0 as u16;
#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
pub(crate) const V1_VERSION: u16 = FormatVersion::V1 as u16;
pub(crate) const SENTINEL_SEGMENT_NODE_OFFSET: u32 = u32::MAX;
pub(crate) const SENTINEL_SEGMENT_NODE_SIZE: u32 = u32::MAX;
pub(crate) const DIRTY_FREELIST_FLAG: u32 = 1;

#[cfg(all(feature = "std", not(target_family = "wasm")))]
static PAGE_SIZE: std::sync::LazyLock<u32> = std::sync::LazyLock::new(|| {
  #[cfg(not(windows))]
  {
    rustix::param::page_size() as u32
  }

  #[cfg(windows)]
  {
    use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};

    // SAFETY: `SYSTEM_INFO` is a plain C struct initialized by `GetSystemInfo`.
    unsafe {
      let mut system_info: SYSTEM_INFO = core::arena::zeroed();
      GetSystemInfo(&mut system_info);
      system_info.dwPageSize
    }
  }
});

#[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
static PAGE_SIZE: &u32 = &4096;

/// Enumeration of possible methods to seek within an [`AnySegment`].
#[derive(Copy, PartialEq, Eq, Clone, Debug)]
pub enum Position {
  /// Sets the offset to the provided number of bytes.
  Start(u32),

  /// Sets the offset to the capacity of the allocator minus the provided number of bytes.
  End(u32),

  /// Sets the offset to the current position plus the specified number of bytes.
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

/// A memory chunk allocated from an `offset` [`AnySegment`].
///
/// This trait is sealed: the buffers of this module implement it, and no other type can.
pub trait Buffer: sealed::SealedBuffer {
  /// Returns how many accessible bytes the buffer occupies.
  fn capacity(&self) -> usize;

  /// Returns the accessible offset from the start of the arena.
  fn offset(&self) -> usize;

  /// Returns how many total backing bytes the buffer occupies (including alignment padding).
  fn buffer_capacity(&self) -> usize;

  /// Returns the backing allocation start offset from the start of the arena.
  fn buffer_offset(&self) -> usize;

  /// Detaches the buffer from the arena so dropping it does not deallocate the backing range.
  ///
  /// # Safety
  /// The caller must ensure no dangling references or leaked destructors outlive the arena.
  unsafe fn detach(&mut self);

  /// Flushes the buffer range to disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn flush(&self) -> std::io::Result<()>;

  /// Asynchronously flushes the buffer range to disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn flush_async(&self) -> std::io::Result<()>;
}

#[inline]
pub(crate) fn write_preamble(
  version: FormatVersion,
  freelist: u8,
  magic_version: u16,
  data: &mut [u8],
) {
  debug_assert!(data.len() >= PREAMBLE_SIZE);
  data[PREAMBLE_FLAGS_OFFSET] = match version {
    FormatVersion::V0 => 0,
    FormatVersion::V1 => {
      if cfg!(target_endian = "big") {
        ENDIAN_BIG_BIT
      } else {
        0
      }
    }
  };
  data[FREELIST_OFFSET] = freelist;
  data[MAGIC_TEXT_OFFSET..MAGIC_TEXT_OFFSET + MAGIC_TEXT_SIZE].copy_from_slice(&MAGIC_TEXT);
  data[MAGIC_VERSION_OFFSET..MAGIC_VERSION_OFFSET + MAGIC_VERSION_SIZE]
    .copy_from_slice(&magic_version.to_le_bytes());
  data[VERSION_OFFSET..VERSION_OFFSET + VERSION_SIZE]
    .copy_from_slice(&(version as u16).to_le_bytes());
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[inline]
pub(crate) fn invalid_data<E: core::error::Error + Send + Sync + 'static>(e: E) -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidData, e)
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[inline]
pub(crate) fn invalid_input<E: Into<std::boxed::Box<dyn core::error::Error + Send + Sync>>>(
  e: E,
) -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidInput, e)
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
pub(crate) fn range_out_of_bounds(offset: usize, len: usize, cap: usize) -> std::io::Error {
  #[derive(Debug)]
  struct RangeErr {
    offset: usize,
    len: usize,
    cap: usize,
  }

  impl core::fmt::Display for RangeErr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
      write!(
        f,
        "range [{}..+{}) out of bounds (cap={})",
        self.offset, self.len, self.cap
      )
    }
  }

  impl core::error::Error for RangeErr {}

  std::io::Error::new(
    std::io::ErrorKind::InvalidInput,
    RangeErr { offset, len, cap },
  )
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[inline]
pub(crate) fn bad_magic() -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidData, "arena has bad magic")
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[inline]
pub(crate) fn bad_freelist() -> std::io::Error {
  std::io::Error::new(std::io::ErrorKind::InvalidData, "freelist mismatch")
}

#[inline]
pub(crate) const fn decode_segment_node(val: u64) -> (u32, u32) {
  ((val >> 32) as u32, val as u32)
}

#[inline]
pub(crate) const fn encode_segment_node(size: u32, next: u32) -> u64 {
  ((size as u64) << 32) | next as u64
}

#[inline]
pub(crate) const fn checked_align_up_u32(val: u32, align: u32) -> Option<u32> {
  debug_assert!(align.is_power_of_two());
  let mask = align - 1;
  match val.checked_add(mask) {
    Some(v) => Some(v & !mask),
    None => None,
  }
}

#[inline]
pub(crate) const fn checked_align_up_8(offset: u32) -> Option<u32> {
  checked_align_up_u32(offset, 8)
}

/// Calculates the next offset at or after `current_offset` aligned to `align_of::<T>()`.
#[inline]
pub const fn align_offset<T>(current_offset: u32) -> u32 {
  let alignment = core::arena::align_of::<T>() as u32;
  (current_offset + alignment - 1) & !(alignment - 1)
}

// The backing allocation can be less aligned than `align`; only the low address bits
// determine padding, even when the hypothetical cursor wraps `usize`.
#[inline(always)]
pub(crate) fn align_offset_for_base_align(
  base: *const u8,
  current_offset: u32,
  align: u32,
) -> Option<u32> {
  debug_assert!(align.is_power_of_two());
  if align <= 1 {
    return Some(current_offset);
  }
  let addr = base.addr().wrapping_add(current_offset as usize);
  let padding = (addr.wrapping_neg() & ((align as usize) - 1)) as u32;
  current_offset.checked_add(padding)
}

#[inline]
pub(crate) fn align_offset_for_base<T>(base: *const u8, current_offset: u32) -> Option<u32> {
  let addr = base.addr().wrapping_add(current_offset as usize);
  let padding = addr.wrapping_neg() & (arena::align_of::<T>() - 1);
  current_offset.checked_add(u32::try_from(padding).ok()?)
}

#[inline]
pub(crate) fn aligned_bytes_size<T>(arena: &impl AnySegment, extra: u32) -> Result<u32, Error> {
  u32::try_from(arena::size_of::<T>())
    .ok()
    .and_then(|size| size.checked_add(extra))
    .ok_or_else(|| Error::InsufficientSpace {
      requested: u32::MAX,
      available: arena.remaining() as u32,
    })
}

#[inline]
pub(crate) fn aligned_bytes_end_align(
  base: *const u8,
  allocated: u32,
  size: u32,
  align: u32,
  cap: u32,
) -> Option<u32> {
  align_offset_for_base_align(base, allocated, align)?
    .checked_add(size)
    .filter(|&end| end <= cap)
}

#[cfg(test)]
#[inline]
pub(crate) fn aligned_bytes_end<T>(
  base: *const u8,
  allocated: u32,
  size: u32,
  cap: u32,
) -> Option<u32> {
  align_offset_for_base::<T>(base, allocated)?
    .checked_add(size)
    .filter(|&end| end <= cap)
}

#[inline]
pub(crate) fn aligned_segment_size_align(
  base: *const u8,
  data_offset: u32,
  align: u32,
  requested: u32,
) -> Option<u32> {
  debug_assert!(align.is_power_of_two());
  if align <= 1 {
    return Some(requested);
  }
  let addr = base.addr().wrapping_add(data_offset as usize);
  let padding = addr.wrapping_neg() & ((align as usize) - 1);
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
  };
}

macro_rules! put_byte_order {
  ($name:ident::$converter:ident($ty:ident, $endian:literal)) => {
    paste::paste! {
      #[doc = "Put a `" $ty "` value into the buffer in " $endian " byte order, return an error if the buffer does not have enough space."]
      #[inline]
      pub fn $name(&mut self, value: $ty) -> Result<(), InsufficientSpace> {
        const SIZE: NonZeroUsize = NonZeroUsize::new(core::arena::size_of::<$ty>()).unwrap();

        if self.len.checked_add(SIZE.get()).is_none_or(|end| end > self.capacity()) {
          return Err(InsufficientSpace::new(SIZE, self.capacity() - self.len));
        }

        // SAFETY: Checked `self.len + SIZE <= self.capacity()`.
        unsafe { self.[< $name _unchecked >](value); }
        Ok(())
      }

      #[doc = "Put a `" $ty "` value into the buffer in " $endian " byte order, without doing bounds checking."]
      ///
      #[doc = "For a safe alternative see [`" $name "`](Self::" $name ")."]
      ///
      /// ## Safety
      /// Calling this method when `self.len() + size_of::<T>() > self.capacity()` is undefined behavior.
      #[inline]
      pub unsafe fn [< $name _unchecked >] (&mut self, value: $ty) {
        const SIZE: usize = core::arena::size_of::<$ty>();
        let bytes = value.$converter();
        // SAFETY: Caller guarantees `self.len + SIZE <= self.capacity()`.
        unsafe {
          core::ptr::copy_nonoverlapping(bytes.as_ptr(), self.as_mut_ptr().add(self.len), SIZE);
        }
        self.len += SIZE;
      }
    }
  };
}

#[cfg(feature = "std")]
macro_rules! write_varint {
  ($write_name:ident::$put_name:ident($ty:ident)) => {
    paste::paste! {
      #[doc = "Write a `" $ty "` value into the buffer in LEB128 format, returning bytes written."]
      #[inline]
      #[cfg(feature = "std")]
      pub fn $write_name(&mut self, value: $ty) -> std::io::Result<NonZeroUsize> {
        self.$put_name(value).map_err(|e| std::io::Error::new(std::io::ErrorKind::WriteZero, e))
      }
    }
  };
}

macro_rules! put_varint {
  ($name:ident($ty:ident)) => {
    paste::paste! {
      #[doc = "Put a `" $ty "` value into the buffer in LEB128 format, returning bytes written."]
      #[inline]
      pub fn $name(&mut self, value: $ty) -> Result<NonZeroUsize, InsufficientSpace> {
        let mut tmp = [0u8; 19];
        let available = self.capacity() - self.len;
        let max_len = available.min(tmp.len());
        let len = varing::[< encode_ $ty _varint_to >](value, &mut tmp[..max_len]).map_err(|_| {
          InsufficientSpace::new(varing::[< encoded_ $ty _varint_len >](value), available)
        })?;
        // SAFETY: `len.get() <= max_len <= self.capacity() - self.len`.
        unsafe {
          core::ptr::copy_nonoverlapping(
            tmp.as_ptr(),
            self.as_mut_ptr().add(self.len),
            len.get(),
          );
        }
        self.len += len.get();
        Ok(len)
      }

      #[doc = "Put a `" $ty "` value into the buffer in LEB128 format, panicking if out of space."]
      #[inline]
      pub fn [< $name _unchecked >] (&mut self, value: $ty) -> NonZeroUsize {
        self.$name(value).unwrap()
      }
    }
  };
}

pub(crate) trait ArenaSource {
  type Arena: AnySegment;

  fn arena_ref(&self) -> Option<&Self::Arena>;
}

impl<A: AnySegment> ArenaSource for vacant::ReservationTarget<'_, A> {
  type Arena = A;

  #[inline]
  fn arena_ref(&self) -> Option<&A> {
    Some(self.arena())
  }
}

impl<A: AnySegment> ArenaSource for either::Either<A, core::ptr::NonNull<u8>> {
  type Arena = A;

  #[inline]
  fn arena_ref(&self) -> Option<&A> {
    self.as_ref().left()
  }
}

macro_rules! impl_bytes_mut_utils {
  (align) => {
    /// Advances the buffer length by the zero-initialized padding needed to align `T`.
    #[inline]
    pub fn align_to<T>(&mut self) -> Result<core::ptr::NonNull<T>, InsufficientSpace> {
      self.aligned_ptr::<T>(0)
    }

    #[inline]
    fn aligned_ptr<T>(&mut self, size: usize) -> Result<core::ptr::NonNull<T>, InsufficientSpace> {
      if arena::size_of::<T>() == 0 {
        return Ok(core::ptr::NonNull::dangling());
      }
      if let Some(arena) = ArenaSource::arena_ref(&self.arena)
        && arena.is_ondisk()
        && arena::align_of::<T>() > arena.effective_page_align_cap()
      {
        return Err(InsufficientSpace::new(
          NonZeroUsize::new(size.max(1)).unwrap(),
          0,
        ));
      }

      let cursor = self.as_mut_ptr().wrapping_add(self.len);
      let padding = cursor.align_offset(arena::align_of::<T>());
      let available = self.capacity() - self.len;
      if padding > available || size > available - padding {
        let needed = NonZeroUsize::new(padding.saturating_add(size)).unwrap();
        return Err(InsufficientSpace::new(needed, available));
      }

      if padding > 0 {
        // SAFETY: `padding <= available`, and zeroing ensures `Deref` over `[0..self.len]`
        // never exposes uninitialized alignment padding bytes.
        unsafe { core::ptr::write_bytes(cursor, 0, padding) };
      }

      self.len += padding;
      // SAFETY: The aligned cursor is within the visible buffer or at its end.
      Ok(unsafe {
        core::ptr::NonNull::new_unchecked(cursor.add(padding).cast::<T>())
      })
    }

    /// Sets the initialized buffer length, zero-filling any newly exposed prefix bytes.
    ///
    /// # Panics
    /// Panics if `len > self.capacity()`.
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
        // SAFETY: `olen < len <= self.capacity()`; zeroing guarantees `[0..self.len]` is initialized.
        unsafe { core::ptr::write_bytes(self.as_mut_ptr().add(olen), 0, len - olen) };
      } else if ArenaSource::arena_ref(&self.arena).is_some_and(AnySegment::zeroed) {
        // SAFETY: `len < olen <= self.capacity()`.
        unsafe { core::ptr::write_bytes(self.as_mut_ptr().add(len), 0, olen - len) };
      }
    }

    /// Writes `val` at the current buffer cursor.
    ///
    /// # Safety
    /// - The cursor must be aligned for `T` if `T` is not zero-sized (call `align_to::<T>()` first).
    /// - If `T` needs drop and the buffer is detached, the caller must drop `T` before the arena drops.
    /// - For file-backed arenas, `T` must be byte-recoverable across process restarts.
    /// - If the buffer is subsequently read as `&[u8]`, `T` must contain no uninitialized padding bytes.
    pub unsafe fn put<T>(&mut self, val: T) -> Result<&mut T, InsufficientSpace> {
      let size = core::arena::size_of::<T>();

      if size == 0 {
        let mut ptr = core::ptr::NonNull::<T>::dangling();
        // SAFETY: Dangling aligned pointer is valid for zero-sized `T`.
        unsafe {
          ptr.as_ptr().write(val);
          return Ok(ptr.as_mut());
        }
      }

      if self.len.checked_add(size).is_none_or(|end| end > self.capacity()) {
        return Err(InsufficientSpace::new(
          NonZeroUsize::new(size).unwrap(),
          self.capacity() - self.len,
        ));
      }

      // SAFETY: Checked capacity and caller guarantees cursor alignment for `T`.
      unsafe {
        let ptr = self.as_mut_ptr().add(self.len).cast::<T>();
        ptr.write(val);
        self.len += size;
        Ok(&mut *ptr)
      }
    }

    /// Aligns the buffer cursor for `T` (zero-filling padding) and writes `val`.
    ///
    /// # Safety
    /// - If `T` needs drop and the buffer is detached, the caller must drop `T` before the arena drops.
    /// - For file-backed arenas, `T` must be byte-recoverable across process restarts.
    /// - If the buffer is subsequently read as `&[u8]`, `T` must contain no uninitialized padding bytes.
    pub unsafe fn put_aligned<T>(&mut self, val: T) -> Result<&mut T, InsufficientSpace> {
      let size = arena::size_of::<T>();
      let mut ptr = self.aligned_ptr::<T>(size)?;

      // SAFETY: `aligned_ptr` verified alignment and space for `size` bytes.
      unsafe {
        ptr.as_ptr().write(val);
        self.len += size;
        Ok(ptr.as_mut())
      }
    }
  };
  (slice) => {
    /// Copies `slice` into the buffer, returning an error if there is insufficient capacity.
    #[inline]
    pub fn put_slice(&mut self, slice: &[u8]) -> Result<(), InsufficientSpace> {
      let size = slice.len();
      if size == 0 {
        return Ok(());
      }

      if self.len.checked_add(size).is_none_or(|end| end > self.capacity()) {
        return Err(InsufficientSpace::new(
          NonZeroUsize::new(size).unwrap(),
          self.capacity() - self.len,
        ));
      }

      // SAFETY: Checked `self.len + size <= self.capacity()`.
      unsafe { self.put_slice_unchecked(slice); }
      Ok(())
    }

    /// Copies `slice` into the buffer without bounds checking.
    ///
    /// # Safety
    /// Calling this method when `self.len() + slice.len() > self.capacity()` is undefined behavior.
    #[inline]
    pub unsafe fn put_slice_unchecked(&mut self, slice: &[u8]) {
      let size = slice.len();
      if size == 0 {
        return;
      }
      // SAFETY: Caller guarantees `self.len + size <= self.capacity()`, and `slice` cannot alias `&mut self`.
      unsafe {
        core::ptr::copy_nonoverlapping(slice.as_ptr(), self.as_mut_ptr().add(self.len), size);
      }
      self.len += size;
    }
  };
  ($($ty:ident), +$(,)?) => {
    $(
      paste::paste! {
        $crate::segment::put_byte_order!([< put_ $ty _be>]::to_be_bytes($ty, "big-endian"));
        $crate::segment::put_byte_order!([< put_ $ty _le >]::to_le_bytes($ty, "little-endian"));
        $crate::segment::put_byte_order!([< put_ $ty _ne >]::to_ne_bytes($ty, "native-endian"));
        #[cfg(feature="std")]
        $crate::segment::write_byte_order!([< write_ $ty _be>]::[< put_ $ty _be>]::to_be_bytes($ty, "big-endian"));
        #[cfg(feature="std")]
        $crate::segment::write_byte_order!([< write_ $ty _le >]::[< put_ $ty _le >]::to_le_bytes($ty, "little-endian"));
        #[cfg(feature="std")]
        $crate::segment::write_byte_order!([< write_ $ty _ne >]::[< put_ $ty _ne >]::to_ne_bytes($ty, "native-endian"));
      }
    )*
  };
  (leb($($ty:ident), +$(,)?)) => {
    $(
      paste::paste! {
        $crate::segment::put_varint!([< put_ $ty _varint>]($ty));
        #[cfg(feature="std")]
        $crate::segment::write_varint!([< write_ $ty _varint>]::[< put_ $ty _varint>]($ty));
      }
    )*
  };
  (8) => {
    /// Appends a `u8` to the buffer.
    #[inline]
    pub fn put_u8(&mut self, value: u8) -> Result<(), InsufficientSpace> {
      const SIZE: NonZeroUsize = NonZeroUsize::new(core::arena::size_of::<u8>()).unwrap();

      if self.len.checked_add(SIZE.get()).is_none_or(|end| end > self.capacity()) {
        return Err(InsufficientSpace::new(SIZE, self.capacity() - self.len));
      }

      // SAFETY: Checked `self.len + 1 <= self.capacity()`.
      unsafe { self.put_u8_unchecked(value); }
      Ok(())
    }

    /// Appends a `u8` to the buffer without bounds checking.
    ///
    /// # Safety
    /// Calling this method when `self.len() >= self.capacity()` is undefined behavior.
    #[inline]
    pub unsafe fn put_u8_unchecked(&mut self, value: u8) {
      // SAFETY: Caller guarantees `self.len < self.capacity()`.
      unsafe { *self.as_mut_ptr().add(self.len) = value; }
      self.len += 1;
    }

    /// Appends an `i8` to the buffer.
    #[inline]
    pub fn put_i8(&mut self, value: i8) -> Result<(), InsufficientSpace> {
      self.put_u8(value as u8)
    }

    /// Appends an `i8` to the buffer without bounds checking.
    ///
    /// # Safety
    /// Calling this method when `self.len() >= self.capacity()` is undefined behavior.
    #[inline]
    pub unsafe fn put_i8_unchecked(&mut self, value: i8) {
      // SAFETY: Caller guarantees `self.len < self.capacity()`.
      unsafe { self.put_u8_unchecked(value as u8) }
    }
  };
}

macro_rules! get_byte_order {
  ($name:ident::$converter:ident($ty:ident, $endian:literal)) => {
    paste::paste! {
      #[doc = "Pops a `" $ty "` value from the end of the initialized prefix in " $endian " byte order."]
      #[inline]
      pub fn $name(&mut self) -> Result<$ty, InsufficientData> {
        const SIZE: NonZeroUsize = NonZeroUsize::new(core::arena::size_of::<$ty>()).unwrap();

        if self.len < SIZE.get() {
          return Err(InsufficientData::with_required(SIZE, self.len));
        }

        // SAFETY: Checked `self.len >= SIZE`.
        unsafe { Ok(self.[< $name _unchecked >]()) }
      }

      #[doc = "Pops a `" $ty "` value from the end of the initialized prefix without bounds checking."]
      ///
      /// # Safety
      /// Calling this method when `self.len() < size_of::<T>()` is undefined behavior.
      #[inline]
      pub unsafe fn [< $name _unchecked >](&mut self) -> $ty {
        const SIZE: usize = core::arena::size_of::<$ty>();

        let cur = self.len - SIZE;
        // SAFETY: Caller guarantees `self.len >= SIZE` and `[cur..cur + SIZE)` is initialized.
        let bytes = unsafe { core::slice::from_raw_parts(self.as_ptr().add(cur), SIZE) };
        let value = <$ty>::$converter(bytes.try_into().unwrap());
        self.len -= SIZE;
        value
      }
    }
  };
}

macro_rules! get_varint {
  ($name:ident($ty:ident)) => {
    paste::paste! {
      #[doc = "Decodes a `" $ty "` value in LEB128 format from the initialized prefix."]
      #[inline]
      pub fn $name(&self) -> Result<(NonZeroUsize, $ty), DecodeVarintError> {
        varing::[< decode_ $ty _varint >](self).map_err(DecodeVarintError::from_varing)
      }

      #[doc = "Decodes a `" $ty "` value in LEB128 format from the initialized prefix, panicking on error."]
      #[inline]
      pub fn [< $name _unchecked >](&mut self) -> (NonZeroUsize, $ty) {
        self.$name().unwrap()
      }
    }
  };
}

macro_rules! impl_bytes_utils {
  (slice) => {
    /// Returns the first `size` bytes of the initialized prefix.
    #[inline]
    pub fn get_slice(&self, size: usize) -> Result<&[u8], InsufficientData> {
      if size == 0 {
        return Ok(&[]);
      }
      if self.len < size {
        return Err(InsufficientData::with_required(
          NonZeroUsize::new(size).unwrap(),
          self.len,
        ));
      }

      Ok(&self[..size])
    }

    /// Returns the first `size` bytes without bounds checking.
    ///
    /// # Safety
    /// Calling this method when `size > self.len()` is undefined behavior.
    #[inline]
    pub unsafe fn get_slice_unchecked(&self, size: usize) -> &[u8] {
      if size == 0 {
        return &[];
      }
      // SAFETY: Caller guarantees `[0..size)` is initialized and in-bounds.
      unsafe { core::slice::from_raw_parts(self.as_ptr(), size) }
    }

    /// Returns the first `size` bytes of the initialized prefix mutably.
    #[inline]
    pub fn get_slice_mut(&mut self, size: usize) -> Result<&mut [u8], InsufficientData> {
      if size == 0 {
        return Ok(&mut []);
      }
      if self.len < size {
        return Err(InsufficientData::with_required(
          NonZeroUsize::new(size).unwrap(),
          self.len,
        ));
      }

      Ok(&mut self[..size])
    }

    /// Returns the first `size` bytes mutably without bounds checking.
    ///
    /// # Safety
    /// Calling this method when `size > self.len()` is undefined behavior.
    #[inline]
    pub unsafe fn get_slice_mut_unchecked(&mut self, size: usize) -> &mut [u8] {
      if size == 0 {
        return &mut [];
      }
      // SAFETY: Caller guarantees `[0..size)` is initialized and in-bounds.
      unsafe { core::slice::from_raw_parts_mut(self.as_mut_ptr(), size) }
    }
  };
  ($($ty:ident), +$(,)?) => {
    $(
      paste::paste! {
        $crate::segment::get_byte_order!([< get_ $ty _be >]::from_be_bytes($ty, "big-endian"));
        $crate::segment::get_byte_order!([< get_ $ty _le >]::from_le_bytes($ty, "little-endian"));
        $crate::segment::get_byte_order!([< get_ $ty _ne >]::from_ne_bytes($ty, "native-endian"));
      }
    )*
  };
  (leb($($ty:ident), +$(,)?)) => {
    $(
      paste::paste! {
        $crate::segment::get_varint!([< get_ $ty _varint >]($ty));
      }
    )*
  };
  (8) => {
    /// Pops a `u8` from the end of the initialized prefix.
    #[inline]
    pub fn get_u8(&mut self) -> Result<u8, InsufficientData> {
      if self.len < 1 {
        return Err(InsufficientData::with_required(NonZeroUsize::new(1).unwrap(), self.len));
      }

      // SAFETY: Checked `self.len >= 1`.
      unsafe { Ok(self.get_u8_unchecked()) }
    }

    /// Pops a `u8` from the end of the initialized prefix without bounds checking.
    ///
    /// # Safety
    /// Calling this method when `self.len() == 0` is undefined behavior.
    #[inline]
    pub unsafe fn get_u8_unchecked(&mut self) -> u8 {
      let cur = self.len - 1;
      // SAFETY: Caller guarantees `self.len >= 1` and byte `cur` is initialized.
      let value = unsafe { *self.as_ptr().add(cur) };
      self.len -= 1;
      value
    }

    /// Pops an `i8` from the end of the initialized prefix.
    #[inline]
    pub fn get_i8(&mut self) -> Result<i8, InsufficientData> {
      self.get_u8().map(|v| v as i8)
    }

    /// Pops an `i8` from the end of the initialized prefix without bounds checking.
    ///
    /// # Safety
    /// Calling this method when `self.len() == 0` is undefined behavior.
    #[inline]
    pub unsafe fn get_i8_unchecked(&mut self) -> i8 {
      // SAFETY: Caller guarantees `self.len >= 1`.
      unsafe { self.get_u8_unchecked() as i8 }
    }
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
  ($ident: ident<A>) => {
    #[cfg(feature = "std")]
    impl<A: $crate::segment::AnySegment> std::io::Write for $ident<A> {
      $crate::segment::impl_write_in!();
    }
  };
  ($ident: ident<'a, A>) => {
    #[cfg(feature = "std")]
    impl<A: $crate::segment::AnySegment> std::io::Write for $ident<'_, A> {
      $crate::segment::impl_write_in!();
    }
  };
}

pub(crate) use get_byte_order;
pub(crate) use get_varint;
pub(crate) use impl_bytes_mut_utils;
pub(crate) use impl_bytes_utils;
pub(crate) use impl_write;
#[cfg(feature = "std")]
pub(crate) use impl_write_in;
pub(crate) use put_byte_order;
pub(crate) use put_varint;
#[cfg(feature = "std")]
pub(crate) use write_byte_order;
#[cfg(feature = "std")]
pub(crate) use write_varint;

/// Metadata describing an allocated region within an `offset` arena.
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
  pub(crate) const fn null(parent_ptr: *const u8) -> Self {
    Self {
      parent_ptr,
      memory_offset: 0,
      memory_size: 0,
      ptr_offset: 0,
      ptr_size: 0,
    }
  }

  #[inline(always)]
  pub(crate) const fn new(parent_ptr: *const u8, memory_offset: u32, memory_size: u32) -> Self {
    Self {
      parent_ptr,
      memory_offset,
      memory_size,
      ptr_offset: memory_offset,
      ptr_size: memory_size,
    }
  }

  #[inline]
  pub(crate) unsafe fn clear<A: AnySegment>(&self, arena: &A) {
    if self.ptr_size == 0 {
      return;
    }
    // SAFETY: Caller owns `[ptr_offset .. ptr_offset + ptr_size)` exclusively.
    unsafe {
      let ptr = arena.raw_mut_ptr().add(self.ptr_offset as usize);
      core::ptr::write_bytes(ptr, 0, self.ptr_size as usize);
    }
  }

  #[inline]
  pub(crate) fn align_to_runtime(&mut self, align: u32, exact_size: Option<u32>) {
    self.ptr_offset = align_offset_for_base_align(self.parent_ptr, self.memory_offset, align)
      .expect("aligned offset exceeds arena range");
    let avail = self
      .memory_offset
      .checked_add(self.memory_size)
      .and_then(|end| end.checked_sub(self.ptr_offset))
      .expect("aligned payload exceeds its backing allocation");
    self.ptr_size = match exact_size {
      Some(sz) => {
        assert!(sz <= avail, "requested payload exceeds backing allocation");
        sz
      }
      None => avail,
    };
  }

  #[cfg(test)]
  #[inline]
  pub(crate) fn align_to<T>(&mut self) {
    self.align_bytes_to::<T>();
    let size = u32::try_from(arena::size_of::<T>()).expect("type size checked before allocation");
    assert!(size <= self.ptr_size, "type exceeds its backing allocation");
    self.ptr_size = size;
  }

  #[cfg(test)]
  #[inline]
  pub(crate) fn align_bytes_to<T>(&mut self) {
    self.ptr_offset = align_offset_for_base::<T>(self.parent_ptr, self.memory_offset)
      .expect("aligned offset exceeds arena range");
    self.ptr_size = self
      .memory_offset
      .checked_add(self.memory_size)
      .and_then(|end| end.checked_sub(self.ptr_offset))
      .expect("aligned payload exceeds its backing allocation");
  }
}

#[cfg(feature = "allocator_api2")]
macro_rules! impl_core_allocator {
  ($arena:ty, $($mod:ident)::+) => {
    fn allocate(
      &self,
      layout: core::alloc::Layout,
    ) -> Result<core::ptr::NonNull<[u8]>, $($mod)::+::AllocError> {
      if self.read_only() {
        return Err($($mod)::+::AllocError);
      }
      if self.is_ondisk() && layout.align() > self.effective_page_align_cap() {
        return Err($($mod)::+::AllocError);
      }
      if layout.size() == 0 {
        return Ok(core::ptr::NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
      }

      // Store an 8-byte header (`memory_offset: u32, memory_size: u32`) immediately preceding
      // the returned aligned pointer so `deallocate` can recover the backing span.
      let header_size = core::arena::size_of::<u32>() * 2;
      let align = layout.align();
      let extra = header_size
        .checked_add(align)
        .and_then(|v| v.checked_sub(1))
        .ok_or($($mod)::+::AllocError)?;
      let total = layout
        .size()
        .checked_add(extra)
        .and_then(|v| u32::try_from(v).ok())
        .ok_or($($mod)::+::AllocError)?;

      let mut buf = AnySegment::alloc_bytes(self, total).map_err(|_| $($mod)::+::AllocError)?;
      let memory_offset = Buffer::buffer_offset(&buf) as u32;
      let memory_size = Buffer::buffer_capacity(&buf) as u32;

      // SAFETY: Detach so ownership transfers to the returned `NonNull<[u8]>`.
      unsafe { Buffer::detach(&mut buf) };
      drop(buf);

      // Derive from the arena's root pointer for strict provenance across `deallocate`.
      let base_ptr = AnySegment::raw_mut_ptr(self);
      // SAFETY: `memory_offset + header_size + pad + layout.size() <= memory_offset + memory_size <= cap`.
      let aligned_ptr = unsafe {
        let buf_ptr = base_ptr.add(memory_offset as usize);
        let header_end = buf_ptr.add(header_size);
        let pad = header_end.align_offset(align);
        header_end.add(pad)
      };

      // SAFETY: `header_size` bytes immediately precede `aligned_ptr` inside `[memory_offset..memory_offset + memory_size)`.
      unsafe {
        let meta_ptr = aligned_ptr.sub(header_size);
        core::ptr::write_unaligned(meta_ptr.cast::<u32>(), memory_offset);
        core::ptr::write_unaligned(
          meta_ptr.add(core::arena::size_of::<u32>()).cast::<u32>(),
          memory_size,
        );
      }

      // SAFETY: `aligned_ptr` lies within the non-null arena backing.
      let ptr = unsafe { core::ptr::NonNull::new_unchecked(aligned_ptr) };
      Ok(core::ptr::NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    unsafe fn deallocate(&self, ptr: core::ptr::NonNull<u8>, layout: core::alloc::Layout) {
      if layout.size() == 0 {
        return;
      }

      // SAFETY: `ptr` was returned by `allocate` on this arena, and `base_ptr` carries
      // provenance over both the user slice and its preceding 8-byte header.
      unsafe {
        let header_size = core::arena::size_of::<u32>() * 2;
        let base_ptr = AnySegment::raw_mut_ptr(self);
        let ptr_offset = ptr.as_ptr().offset_from(base_ptr) as usize;
        let meta_ptr = base_ptr.add(ptr_offset - header_size);
        let memory_offset = core::ptr::read_unaligned(meta_ptr.cast::<u32>());
        let memory_size =
          core::ptr::read_unaligned(meta_ptr.add(core::arena::size_of::<u32>()).cast::<u32>());
        AnySegment::dealloc(self, memory_offset, memory_size);
      }
    }
  };
}

/// Lock-free concurrent `offset` arena allocator.
#[cfg(target_has_atomic = "64")]
#[cfg_attr(docsrs, doc(cfg(target_has_atomic = "64")))]
pub(crate) mod sync;

/// Single-threaded `offset` arena allocator.
pub(crate) mod unsync;
