use core::{
  marker::PhantomData,
  mem,
  ptr::{self, NonNull},
};

use super::*;

/// An owned reservation for a value `T` stored directly in segment memory.
#[derive(Debug)]
#[must_use = "The `T` is uninitialized, and must be initialized by `write` before it is used, if `T` is not a zero-sized type."]
pub struct Owned<T, A: AnySegment> {
  ptr: NonNull<T>,
  arena: A,
  detached: bool,
  initialized: bool,
  pub(super) allocated: Meta,
  _marker: PhantomData<T>,
}

unsafe impl<A: AnySegment + Send, T: Send> Send for Owned<T, A> {}
unsafe impl<A: AnySegment + Sync, T: Sync> Sync for Owned<T, A> {}

impl<T, A: AnySegment> crate::segment::Buffer for Owned<T, A> {
  /// Returns how many bytes `T` occupies (`0` for ZST).
  #[inline]
  fn capacity(&self) -> usize {
    self.allocated.ptr_size as usize
  }

  /// Returns the aligned offset of `T` from the start of the segment (`0` for ZST).
  #[inline]
  fn offset(&self) -> usize {
    self.allocated.ptr_offset as usize
  }

  /// Returns the total backing allocation size in bytes (`0` for ZST).
  #[inline]
  fn buffer_capacity(&self) -> usize {
    self.allocated.memory_size as usize
  }

  /// Returns the backing allocation start offset from the start of the segment (`0` for ZST).
  #[inline]
  fn buffer_offset(&self) -> usize {
    self.allocated.memory_offset as usize
  }

  #[inline]
  unsafe fn detach(&mut self) {
    self.detached = true;
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush(&self) -> std::io::Result<()> {
    self.arena.flush_range(
      self.allocated.ptr_offset as usize,
      self.allocated.ptr_size as usize,
    )
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush_async(&self) -> std::io::Result<()> {
    self.arena.flush_async_range(
      self.allocated.ptr_offset as usize,
      self.allocated.ptr_size as usize,
    )
  }
}

impl<T, A: AnySegment> Owned<T, A> {
  /// Writes `value` directly into the segment slot, dropping any previously written value first.
  #[inline]
  pub fn write(&mut self, value: T) {
    if self.initialized && mem::needs_drop::<T>() {
      self.initialized = false;
      // SAFETY: `self.ptr` holds an initialized `T` exclusively owned by `self`.
      unsafe { ptr::drop_in_place(self.ptr.as_ptr()) };
    }
    // SAFETY: `self.ptr` is aligned and valid for writes of `T` (or dangling for ZST `T`).
    unsafe { self.ptr.as_ptr().write(value) };
    self.initialized = true;
  }

  /// Marks the slot as initialized after initializing it via [`as_mut_ptr`](Self::as_mut_ptr).
  ///
  /// # Safety
  /// The caller must have written a valid `T` through [`as_mut_ptr`](Self::as_mut_ptr) before
  /// calling this method.
  #[inline]
  pub unsafe fn assume_init(&mut self) {
    self.initialized = true;
  }

  /// Returns a shared reference to the value.
  ///
  /// # Safety
  /// The value must be initialized.
  #[inline]
  pub unsafe fn as_ref(&self) -> &T {
    // SAFETY: Caller guarantees `self.ptr` points to an initialized `T`.
    unsafe { self.ptr.as_ref() }
  }

  /// Returns a mutable reference to the value.
  ///
  /// # Safety
  /// The value must be initialized.
  #[inline]
  pub unsafe fn as_mut(&mut self) -> &mut T {
    // SAFETY: Caller guarantees `self.ptr` points to an initialized `T`.
    unsafe { self.ptr.as_mut() }
  }

  /// Returns a non-null pointer to the underlying in-segment `T` storage (or [`NonNull::dangling()`]
  /// for zero-sized types).
  #[inline]
  pub fn as_mut_ptr(&mut self) -> NonNull<T> {
    self.ptr
  }
}

impl<T, A: AnySegment> Drop for Owned<T, A> {
  fn drop(&mut self) {
    if self.detached {
      return;
    }

    if self.initialized && mem::needs_drop::<T>() {
      self.initialized = false;
      // SAFETY: `self.ptr` holds an initialized `T` exclusively owned by `self`.
      unsafe { ptr::drop_in_place(self.ptr.as_ptr()) };
    }

    if self.allocated.memory_size > 0 {
      // SAFETY: `memory_offset..memory_offset + memory_size` is exclusively owned by `self`.
      unsafe {
        self
          .arena
          .dealloc(self.allocated.memory_offset, self.allocated.memory_size);
      }
    }
  }
}

/// A borrowed mutable reservation for a value `T` stored directly in segment memory.
#[derive(Debug)]
#[must_use = "The `T` is uninitialized, and must be initialized by `write` before it is used, if `T` is not a zero-sized type."]
pub struct RefMut<'a, T, A: AnySegment> {
  ptr: NonNull<T>,
  arena: &'a A,
  detached: bool,
  initialized: bool,
  pub(super) allocated: Meta,
  _marker: PhantomData<T>,
}

impl<T, A: AnySegment> crate::segment::Buffer for RefMut<'_, T, A> {
  #[inline]
  fn capacity(&self) -> usize {
    self.allocated.ptr_size as usize
  }

  #[inline]
  fn offset(&self) -> usize {
    self.allocated.ptr_offset as usize
  }

  #[inline]
  fn buffer_capacity(&self) -> usize {
    self.allocated.memory_size as usize
  }

  #[inline]
  fn buffer_offset(&self) -> usize {
    self.allocated.memory_offset as usize
  }

  /// Detaches the value from the segment so dropping this guard does not run `Drop` on `T`
  /// and does not deallocate the backing range.
  ///
  /// # Safety
  /// If `core::mem::needs_drop::<T>()` is `true`, the caller becomes responsible for dropping
  /// the value before the segment is dropped.
  #[inline]
  unsafe fn detach(&mut self) {
    self.detached = true;
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush(&self) -> std::io::Result<()> {
    self.arena.flush_range(
      self.allocated.ptr_offset as usize,
      self.allocated.ptr_size as usize,
    )
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush_async(&self) -> std::io::Result<()> {
    self.arena.flush_async_range(
      self.allocated.ptr_offset as usize,
      self.allocated.ptr_size as usize,
    )
  }
}

impl<'a, T, A: AnySegment> RefMut<'a, T, A> {
  /// Writes `value` directly into the segment slot, dropping any previously written value first.
  #[inline]
  pub fn write(&mut self, value: T) {
    if self.initialized && mem::needs_drop::<T>() {
      self.initialized = false;
      // SAFETY: `self.ptr` holds an initialized `T` exclusively owned by `self`.
      unsafe { ptr::drop_in_place(self.ptr.as_ptr()) };
    }
    // SAFETY: `self.ptr` is aligned and valid for writes of `T` (or dangling for ZST `T`).
    unsafe { self.ptr.as_ptr().write(value) };
    self.initialized = true;
  }

  /// Marks the slot as initialized after initializing it via [`as_mut_ptr`](Self::as_mut_ptr).
  ///
  /// # Safety
  /// The caller must have written a valid `T` through [`as_mut_ptr`](Self::as_mut_ptr) before
  /// calling this method.
  #[inline]
  pub unsafe fn assume_init(&mut self) {
    self.initialized = true;
  }

  /// Returns a shared reference to the value.
  ///
  /// # Safety
  /// The value must be initialized.
  #[inline]
  pub unsafe fn as_ref(&self) -> &T {
    // SAFETY: Caller guarantees `self.ptr` points to an initialized `T`.
    unsafe { self.ptr.as_ref() }
  }

  /// Returns a mutable reference to the value.
  ///
  /// # Safety
  /// The value must be initialized.
  #[inline]
  pub unsafe fn as_mut(&mut self) -> &mut T {
    // SAFETY: Caller guarantees `self.ptr` points to an initialized `T`.
    unsafe { self.ptr.as_mut() }
  }

  /// Returns a non-null pointer to the underlying in-segment `T` storage (or [`NonNull::dangling()`]
  /// for zero-sized types).
  #[inline]
  pub fn as_mut_ptr(&mut self) -> NonNull<T> {
    self.ptr
  }

  #[inline]
  pub(super) fn new_in_arena(ptr: NonNull<T>, allocated: Meta, arena: &'a A) -> Self {
    Self {
      ptr,
      arena,
      detached: false,
      initialized: false,
      allocated,
      _marker: PhantomData,
    }
  }

  #[inline]
  pub(super) fn new_zst(arena: &'a A) -> Self {
    Self {
      ptr: NonNull::dangling(),
      allocated: Meta::null(arena.raw_ptr()),
      arena,
      detached: false,
      initialized: false,
      _marker: PhantomData,
    }
  }

  #[allow(clippy::wrong_self_convention)]
  #[inline]
  pub(super) fn to_owned(&mut self) -> Owned<T, A> {
    let initialized = self.initialized;
    self.detached = true;
    self.initialized = false;

    Owned {
      ptr: self.ptr,
      arena: self.arena.clone(),
      detached: false,
      initialized,
      allocated: self.allocated,
      _marker: PhantomData,
    }
  }
}

impl<T, A: AnySegment> Drop for RefMut<'_, T, A> {
  fn drop(&mut self) {
    if self.detached {
      return;
    }

    if self.initialized && mem::needs_drop::<T>() {
      self.initialized = false;
      // SAFETY: `self.ptr` holds an initialized `T` exclusively owned by `self`.
      unsafe { ptr::drop_in_place(self.ptr.as_ptr()) };
    }

    if self.allocated.memory_size > 0 {
      // SAFETY: `memory_offset..memory_offset + memory_size` is exclusively owned by `self`.
      unsafe {
        self
          .arena
          .dealloc(self.allocated.memory_offset, self.allocated.memory_size);
      }
    }
  }
}
