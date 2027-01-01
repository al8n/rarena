use core::{ops, ptr::NonNull};

use either::Either;

use super::{vacant::ReservationTarget, *};

/// An owned byte buffer allocated from an `offset` arena.
pub struct BytesMut<A: AnySegment> {
  arena: Either<A, NonNull<u8>>,
  detach: bool,
  len: usize,
  allocated: Meta,
}

impl<A: AnySegment> core::fmt::Debug for BytesMut<A> {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("BytesMut")
      .field("len", &self.len)
      .field("meta", &self.allocated)
      .finish()
  }
}

unsafe impl<A: AnySegment + Send> Send for BytesMut<A> {}
unsafe impl<A: AnySegment + Sync> Sync for BytesMut<A> {}

impl<A: AnySegment> ops::Deref for BytesMut<A> {
  type Target = [u8];

  #[inline]
  fn deref(&self) -> &Self::Target {
    if self.len == 0 {
      return &[];
    }
    match self.arena {
      // SAFETY: `[offset .. offset + self.len)` is initialized and exclusively owned by `self`.
      Either::Left(ref arena) => unsafe { arena.get_bytes(self.offset(), self.len) },
      Either::Right(_) => &[],
    }
  }
}

impl<A: AnySegment> ops::DerefMut for BytesMut<A> {
  #[inline]
  fn deref_mut(&mut self) -> &mut Self::Target {
    if self.len == 0 {
      return &mut [];
    }
    let offset = self.offset();
    match self.arena {
      // SAFETY: `[offset .. offset + self.len)` is initialized and exclusively owned by `self`.
      Either::Left(ref mut arena) => unsafe { arena.get_bytes_mut(offset, self.len) },
      Either::Right(_) => &mut [],
    }
  }
}

impl<A: AnySegment> AsRef<[u8]> for BytesMut<A> {
  #[inline]
  fn as_ref(&self) -> &[u8] {
    self
  }
}

impl<A: AnySegment> AsMut<[u8]> for BytesMut<A> {
  #[inline]
  fn as_mut(&mut self) -> &mut [u8] {
    self
  }
}

impl_write!(BytesMut<A>);

impl<A: AnySegment> crate::segment::Buffer for BytesMut<A> {
  #[inline]
  fn capacity(&self) -> usize {
    self.allocated.ptr_size as usize
  }

  #[inline]
  fn offset(&self) -> usize {
    self.allocated.ptr_offset as usize
  }

  #[inline]
  fn buffer_offset(&self) -> usize {
    self.allocated.memory_offset as usize
  }

  #[inline]
  fn buffer_capacity(&self) -> usize {
    self.allocated.memory_size as usize
  }

  #[inline]
  unsafe fn detach(&mut self) {
    self.detach = true;
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush(&self) -> std::io::Result<()> {
    match self.arena.as_ref() {
      Either::Left(arena) => arena.flush_range(
        self.allocated.ptr_offset as usize,
        self.allocated.ptr_size as usize,
      ),
      Either::Right(_) => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush_async(&self) -> std::io::Result<()> {
    match self.arena.as_ref() {
      Either::Left(arena) => arena.flush_async_range(
        self.allocated.ptr_offset as usize,
        self.allocated.ptr_size as usize,
      ),
      Either::Right(_) => Ok(()),
    }
  }
}

impl<A: AnySegment> BytesMut<A> {
  impl_bytes_mut_utils!(8);
  impl_bytes_mut_utils!(u16, u32, u64, usize, u128, i16, i32, i64, isize, i128);
  impl_bytes_mut_utils!(leb(u16, u32, u64, u128, i16, i32, i64, i128));
  impl_bytes_mut_utils!(slice);
  impl_bytes_mut_utils!(align);

  impl_bytes_utils!(8);
  impl_bytes_utils!(u16, u32, u64, usize, u128, i16, i32, i64, isize, i128);
  impl_bytes_utils!(leb(u16, u32, u64, u128, i16, i32, i64, i128));
  impl_bytes_utils!(slice);

  /// Returns a mutable pointer to the start of the accessible buffer.
  #[inline]
  pub fn as_mut_ptr(&mut self) -> *mut u8 {
    let offset = self.offset();
    match self.arena.as_mut() {
      // SAFETY: `offset` is within the arena bounds owned by `self`.
      Either::Left(arena) => unsafe { arena.get_pointer_mut(offset) },
      Either::Right(ptr) => ptr.as_ptr(),
    }
  }

  /// Returns a const pointer to the start of the accessible buffer.
  #[inline]
  pub fn as_ptr(&self) -> *const u8 {
    match self.arena.as_ref() {
      // SAFETY: `offset` is within the arena bounds owned by `self`.
      Either::Left(arena) => unsafe { arena.get_pointer(self.offset()) },
      Either::Right(ptr) => ptr.as_ptr(),
    }
  }

  #[inline]
  pub(super) fn null(parent_ptr: *const u8) -> Self {
    Self {
      arena: Either::Right(NonNull::dangling()),
      len: 0,
      allocated: Meta::null(parent_ptr),
      detach: false,
    }
  }
}

impl<A: AnySegment> Drop for BytesMut<A> {
  #[inline]
  fn drop(&mut self) {
    match self.arena {
      Either::Left(_) if self.detach || self.allocated.memory_size == 0 => {}
      // SAFETY: `memory_offset..memory_offset + memory_size` is exclusively owned by `self`.
      Either::Left(ref mut arena) => unsafe {
        let _ = arena.dealloc(self.allocated.memory_offset, self.allocated.memory_size);
      },
      Either::Right(_) => {}
    }
  }
}

/// A borrowed mutable byte buffer allocated from an `offset` arena or [`SubBump`](super::SubBump).
pub struct BytesRefMut<'a, A: AnySegment> {
  arena: ReservationTarget<'a, A>,
  len: usize,
  pub(super) allocated: Meta,
  pub(super) detach: bool,
}

impl<A: AnySegment> core::fmt::Debug for BytesRefMut<'_, A> {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("BytesRefMut")
      .field("len", &self.len)
      .field("meta", &self.allocated)
      .finish()
  }
}

impl<A: AnySegment> ops::Deref for BytesRefMut<'_, A> {
  type Target = [u8];

  #[inline]
  fn deref(&self) -> &Self::Target {
    if self.len == 0 || self.allocated.ptr_size == 0 {
      return &[];
    }

    // SAFETY: `[offset .. offset + self.len)` is initialized and exclusively owned by `self`.
    unsafe { self.arena.arena().get_bytes(self.offset(), self.len) }
  }
}

impl<A: AnySegment> ops::DerefMut for BytesRefMut<'_, A> {
  #[inline]
  fn deref_mut(&mut self) -> &mut Self::Target {
    if self.len == 0 || self.allocated.ptr_size == 0 {
      return &mut [];
    }

    let offset = self.offset();
    // SAFETY: `[offset .. offset + self.len)` is initialized and exclusively owned by `self`.
    unsafe { self.arena.arena().get_bytes_mut(offset, self.len) }
  }
}

impl<A: AnySegment> AsRef<[u8]> for BytesRefMut<'_, A> {
  #[inline]
  fn as_ref(&self) -> &[u8] {
    self
  }
}

impl<A: AnySegment> AsMut<[u8]> for BytesRefMut<'_, A> {
  #[inline]
  fn as_mut(&mut self) -> &mut [u8] {
    self
  }
}

impl_write!(BytesRefMut<'a, A>);

impl<A: AnySegment> crate::segment::Buffer for BytesRefMut<'_, A> {
  #[inline]
  fn capacity(&self) -> usize {
    self.allocated.ptr_size as usize
  }

  #[inline]
  fn offset(&self) -> usize {
    self.allocated.ptr_offset as usize
  }

  #[inline]
  fn buffer_offset(&self) -> usize {
    self.allocated.memory_offset as usize
  }

  #[inline]
  fn buffer_capacity(&self) -> usize {
    self.allocated.memory_size as usize
  }

  #[inline]
  unsafe fn detach(&mut self) {
    self.detach = true;
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush(&self) -> std::io::Result<()> {
    self.arena.arena().flush_range(
      self.allocated.ptr_offset as usize,
      self.allocated.ptr_size as usize,
    )
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush_async(&self) -> std::io::Result<()> {
    self.arena.arena().flush_async_range(
      self.allocated.ptr_offset as usize,
      self.allocated.ptr_size as usize,
    )
  }
}

impl<'a, A: AnySegment> BytesRefMut<'a, A> {
  impl_bytes_mut_utils!(8);
  impl_bytes_mut_utils!(u16, u32, u64, usize, u128, i16, i32, i64, isize, i128);
  impl_bytes_mut_utils!(leb(u16, u32, u64, u128, i16, i32, i64, i128));
  impl_bytes_mut_utils!(slice);
  impl_bytes_mut_utils!(align);

  impl_bytes_utils!(8);
  impl_bytes_utils!(u16, u32, u64, usize, u128, i16, i32, i64, isize, i128);
  impl_bytes_utils!(leb(u16, u32, u64, u128, i16, i32, i64, i128));
  impl_bytes_utils!(slice);

  /// Returns a mutable pointer to the start of the accessible buffer.
  #[inline]
  pub fn as_mut_ptr(&mut self) -> *mut u8 {
    let offset = self.offset();
    // SAFETY: `offset` is within the arena bounds owned by `self`.
    unsafe { self.arena.arena().get_pointer_mut(offset) }
  }

  /// Returns a const pointer to the start of the accessible buffer.
  #[inline]
  pub fn as_ptr(&self) -> *const u8 {
    // SAFETY: `offset` is within the arena bounds owned by `self`.
    unsafe { self.arena.arena().get_pointer(self.offset()) }
  }

  /// Returns the initialized length of the buffer in bytes.
  #[inline]
  pub const fn len(&self) -> usize {
    self.len
  }

  /// Returns `true` if the initialized length is zero.
  #[inline]
  pub const fn is_empty(&self) -> bool {
    self.len == 0
  }

  /// Returns the remaining writable capacity (`capacity() - len()`).
  #[inline]
  pub const fn remaining(&self) -> usize {
    self.allocated.ptr_size as usize - self.len
  }

  /// # Safety
  /// `allocated` must describe an exclusively owned span inside `arena`.
  #[inline]
  pub(super) unsafe fn new(arena: &'a A, allocated: Meta, detach: bool) -> Self {
    Self {
      arena: ReservationTarget::arena_only(arena),
      len: 0,
      allocated,
      detach,
    }
  }

  /// # Safety
  /// `allocated` must describe an exclusively owned span inside `target.arena()`,
  /// and the first `len` bytes at `allocated.ptr_offset` must be initialized.
  #[inline]
  pub(super) unsafe fn from_target_with_len(
    target: ReservationTarget<'a, A>,
    allocated: Meta,
    len: usize,
    detach: bool,
  ) -> Self {
    debug_assert!(len <= allocated.ptr_size as usize);
    Self {
      arena: target,
      len,
      allocated,
      detach,
    }
  }

  #[inline]
  pub(super) fn null(arena: &'a A) -> Self {
    Self {
      allocated: Meta::null(arena.raw_ptr()),
      arena: ReservationTarget::arena_only(arena),
      len: 0,
      detach: false,
    }
  }

  #[allow(clippy::wrong_self_convention)]
  #[inline]
  pub(super) fn to_owned(&mut self) -> BytesMut<A> {
    if self.allocated.memory_size == 0 {
      return BytesMut::null(self.arena.arena().raw_ptr());
    }
    self.detach = true;

    BytesMut {
      arena: Either::Left(self.arena.arena().clone()),
      len: self.len,
      allocated: self.allocated,
      detach: false,
    }
  }
}

impl<A: AnySegment> Drop for BytesRefMut<'_, A> {
  #[inline]
  fn drop(&mut self) {
    if self.detach || self.allocated.memory_size == 0 {
      return;
    }

    self
      .arena
      .abort_release(self.allocated.memory_offset, self.allocated.memory_size);
  }
}
