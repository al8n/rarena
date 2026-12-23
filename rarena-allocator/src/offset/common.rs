use core::ptr;

#[cfg(not(all(loom, test)))]
pub(crate) use core::cell::UnsafeCell;
#[cfg(not(all(loom, test)))]
pub(crate) use std::alloc::{Layout, alloc, alloc_zeroed, dealloc};

#[cfg(all(loom, test))]
pub(crate) use loom::{
  alloc::{Layout, alloc, alloc_zeroed, dealloc},
  cell::UnsafeCell,
};

#[cfg(not(all(loom, test)))]
pub(crate) use core::sync::atomic::*;

#[cfg(all(loom, test))]
pub(crate) use loom::sync::atomic::*;

#[inline]
pub(crate) fn with_cell_mut<T, R>(cell: &UnsafeCell<T>, f: impl FnOnce(&mut T) -> R) -> R {
  #[cfg(not(all(loom, test)))]
  {
    // SAFETY: Caller guarantees exclusive access (single-threaded or guarded by FreelistGuard).
    f(unsafe { &mut *cell.get() })
  }
  #[cfg(all(loom, test))]
  {
    cell.with_mut(|ptr| {
      // SAFETY: Loom verified exclusive mutable access to the cell contents.
      f(unsafe { &mut *ptr })
    })
  }
}

pub(crate) trait UnsafeCellExt<T> {
  fn as_inner_ptr(&self) -> *const T;
  fn as_inner_mut(&self) -> *mut T;
  #[inline]
  fn as_inner_ref(&self) -> &T {
    // SAFETY: Caller upholds shared borrow discipline for the underlying cell.
    unsafe { &*self.as_inner_ptr() }
  }
  #[inline]
  #[allow(clippy::mut_from_ref)]
  fn as_inner_ref_mut(&self) -> &mut T {
    // SAFETY: Caller guarantees exclusive access to the underlying cell.
    unsafe { &mut *self.as_inner_mut() }
  }
}

impl<T> UnsafeCellExt<T> for core::cell::UnsafeCell<T> {
  #[inline]
  fn as_inner_ptr(&self) -> *const T {
    self.get()
  }

  #[inline]
  fn as_inner_mut(&self) -> *mut T {
    self.get()
  }
}

#[cfg(all(loom, test))]
impl<T> UnsafeCellExt<T> for loom::cell::UnsafeCell<T> {
  #[inline]
  fn as_inner_ptr(&self) -> *const T {
    // SAFETY: Caller holds synchronized shared access to this Loom cell.
    unsafe { self.get().deref() }
  }

  #[inline]
  fn as_inner_mut(&self) -> *mut T {
    // SAFETY: Caller holds synchronized exclusive access to this Loom cell.
    unsafe { self.get_mut().deref() }
  }
}

#[derive(Debug)]
pub(super) struct AlignedVec {
  pub(super) ptr: ptr::NonNull<u8>,
  pub(super) cap: usize,
  pub(super) align: usize,
}

impl Drop for AlignedVec {
  #[inline]
  fn drop(&mut self) {
    if self.cap != 0 {
      // SAFETY: `self.ptr` was allocated via `common::alloc` / `common::alloc_zeroed` with `self.layout()`.
      unsafe {
        dealloc(self.ptr.as_ptr(), self.layout());
      }
    }
  }
}

impl AlignedVec {
  /// The pages of the first `resident` bytes are brought into RAM.
  ///
  /// Returns `None` if there is no memory for `capacity` bytes at a multiple of `align`. That holds
  /// for every capacity above `isize::MAX`, for one that would exceed it when it is rounded up to
  /// `align`, and for 0, which the global allocator does not take.
  #[inline]
  pub(super) fn try_new(
    capacity: usize,
    align: usize,
    zeroed: bool,
    resident: usize,
  ) -> Option<Self> {
    let layout = Layout::from_size_align(capacity, align).ok()?;
    if layout.size() == 0 {
      return None;
    }
    // SAFETY: The size of `layout` is not 0.
    let ptr = unsafe {
      if zeroed {
        alloc_zeroed(layout)
      } else {
        alloc(layout)
      }
    };
    let vec = Self {
      ptr: ptr::NonNull::new(ptr)?,
      cap: capacity,
      align,
    };
    // SAFETY: These are bytes of the new block, which nobody else knows yet, and zeros stay zeros.
    unsafe { super::pages::touch(vec.ptr.as_ptr(), resident.min(capacity)) }.ok()?;
    Some(vec)
  }

  #[inline]
  pub(super) const fn layout(&self) -> Layout {
    // SAFETY: `try_new` made a `Layout` of these two.
    unsafe { Layout::from_size_align_unchecked(self.cap, self.align) }
  }

  #[inline]
  pub(super) fn as_mut_ptr(&mut self) -> *mut u8 {
    self.ptr.as_ptr()
  }
}
