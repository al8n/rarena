//! What `zero_on_free` does with the bytes that an arena gets back.

#[cfg(any(feature = "std", feature = "alloc"))]
use core::alloc::{AllocError, Allocator, Layout};
use core::{hint::black_box, ptr::NonNull};
#[cfg(any(feature = "std", feature = "alloc"))]
use std::alloc::Global;

#[cfg(any(feature = "std", feature = "alloc"))]
use super::local::Resize;

/// Overwrites bytes with zeros that nobody is going to read.
///
/// If a block goes to `Global` next, the compiler knows that nobody is, and leaves such writes out. It
/// does not know what `black_box` does with the pointer. Only a build with optimizations shows whether
/// that is enough, so CI tests one.
///
/// # Safety
/// The caller has the `len` bytes at `start` for itself.
#[cold]
#[inline(never)]
pub(crate) unsafe fn scrub(start: NonNull<u8>, len: usize) {
  // SAFETY: The caller has these bytes for itself.
  unsafe { start.as_ptr().write_bytes(0, len) };
  black_box(start);
}

/// Resizes a block of `Global`. With `zero_on_free` it always moves: `Global` would leave the bytes in
/// the memory that it takes back.
///
/// # Safety
/// `ptr` is a live block of `Global`, `old` fits it, both sizes are above zero, and `new` is as long as
/// `kind` says.
#[cfg(any(feature = "std", feature = "alloc"))]
#[inline]
pub(crate) unsafe fn resize_global(
  ptr: NonNull<u8>,
  old: Layout,
  new: Layout,
  kind: Resize,
  zero_on_free: bool,
) -> Result<NonNull<[u8]>, AllocError> {
  if !zero_on_free {
    // SAFETY: The caller promises what these methods ask for.
    return unsafe {
      match kind {
        Resize::Grow => Global.grow(ptr, old, new),
        Resize::GrowZeroed => Global.grow_zeroed(ptr, old, new),
        Resize::Shrink => Global.shrink(ptr, old, new),
      }
    };
  }
  let block = match kind {
    Resize::GrowZeroed => Global.allocate_zeroed(new)?,
    Resize::Grow | Resize::Shrink => Global.allocate(new)?,
  };
  // SAFETY: Both blocks are live, and both have as many bytes as the shorter one. The caller gives the
  // old one up, now that nothing can fail any more.
  unsafe {
    let len = old.size().min(new.size());
    block.cast::<u8>().copy_from_nonoverlapping(ptr, len);
    scrub(ptr, old.size());
    Global.deallocate(ptr, old);
  }
  Ok(block)
}
