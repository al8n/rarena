//! The epoch view of an arena, and handles without a size.

use core::{
  alloc::{AllocError, Allocator, Layout},
  ptr::NonNull,
};

#[cfg(any(feature = "std", feature = "alloc"))]
use std::rc::Rc;
#[cfg(all(any(feature = "std", feature = "alloc"), target_has_atomic = "ptr"))]
use std::sync::Arc;

use super::{local::Resize, sealed};

/// The six methods of an [`Allocator`] on three methods of `self`, or of one of its fields. They take
/// the direction of a resize, and whether new bytes are zeroed, as an argument, and the first and the
/// last of them a constant if there is one.
macro_rules! allocator_methods {
  ($(.$field:tt:)? $allocate:ident, $deallocate:ident, $resize:ident $(; $view:literal)?) => {
    #[inline(always)]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
      self$(.$field)?.$allocate$(::<$view>)?(layout, false)
    }
    #[inline(always)]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
      self$(.$field)?.$allocate$(::<$view>)?(layout, true)
    }
    #[inline(always)]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, old: Layout) {
      // SAFETY: Forwarded unchanged under the contract of `Allocator`.
      unsafe { self$(.$field)?.$deallocate(ptr, old) }
    }
    #[inline(always)]
    unsafe fn grow(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: The caller satisfies the contract of `grow`.
      unsafe { self$(.$field)?.$resize$(::<$view>)?(ptr, old, new, $crate::arena::local::Resize::Grow) }
    }
    #[inline(always)]
    unsafe fn grow_zeroed(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: The caller satisfies the contract of `grow_zeroed`.
      unsafe { self$(.$field)?.$resize$(::<$view>)?(ptr, old, new, $crate::arena::local::Resize::GrowZeroed) }
    }
    #[inline(always)]
    unsafe fn shrink(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: The caller satisfies the contract of `shrink`.
      unsafe { self$(.$field)?.$resize$(::<$view>)?(ptr, old, new, $crate::arena::local::Resize::Shrink) }
    }
  };
}
pub(super) use allocator_methods;

/// What leads to an arena with an epoch engine: the arena itself, `&`, `Rc` or `Arc` of one, and
/// [`Behind`](super::Behind) a handle.
#[diagnostic::on_unimplemented(
  message = "`{Self}` does not lead to an arena with an epoch engine",
  label = "expected an arena with `Epoch`, `TlsfEpoch`, `SlabEpoch` or `Hybrid`, or `&`, `Rc`, `Arc` or `Behind` of one"
)]
pub trait EpochAccess: sealed::Sealed {
  #[doc(hidden)]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError>;
  /// # Safety
  /// As for [`Allocator::deallocate`].
  #[doc(hidden)]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout);
  /// # Safety
  /// As for the method of [`Allocator`] that `kind` names.
  #[doc(hidden)]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError>;
}

macro_rules! epoch_through {
  ($pointer:ty) => {
    impl<A: ?Sized + EpochAccess> sealed::Sealed for $pointer {}
    impl<A: ?Sized + EpochAccess> EpochAccess for $pointer {
      #[inline(always)]
      fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
        (**self).allocate_epoch(layout, zeroed)
      }

      #[inline(always)]
      unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
        // SAFETY: Forwarded unchanged.
        unsafe { (**self).deallocate_epoch(ptr, old) }
      }

      #[inline(always)]
      unsafe fn resize_epoch(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
        kind: Resize,
      ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: Forwarded unchanged.
        unsafe { (**self).resize_epoch(ptr, old, new, kind) }
      }
    }
  };
}

epoch_through!(&A);
#[cfg(any(feature = "std", feature = "alloc"))]
epoch_through!(Rc<A>);
#[cfg(all(any(feature = "std", feature = "alloc"), target_has_atomic = "ptr"))]
epoch_through!(Arc<A>);

/// The epoch engine of the arena that `A` leads to, as an allocator of its own.
///
/// New blocks come from the epoch engine. A block can be freed or resized through the arena, or
/// through any view of it, whichever engine it came from.
///
/// ```
/// # use rarena_allocator::arena::InitError;
/// # #[cfg(any(feature = "std", feature = "alloc"))] {
/// use std::rc::Rc;
/// use rarena_allocator::arena::{EpochView, LocalHybridArena, ArenaOptions};
///
/// let arena = Rc::new(LocalHybridArena::try_new(ArenaOptions::new())?);
/// // A view that borrows the arena, and one that keeps it alive.
/// let borrowed = Vec::<u8, _>::with_capacity_in(64, arena.epoch());
/// let owned = Vec::<u8, _>::with_capacity_in(64, EpochView::new(arena.clone()));
/// # drop((borrowed, owned));
/// # }
/// # Ok::<(), InitError>(())
/// ```
#[derive(Debug, Clone, Copy)]
pub struct EpochView<A>(A);

impl<A: EpochAccess> EpochView<A> {
  /// The epoch engine of the arena that `arena` leads to.
  #[inline]
  pub const fn new(arena: A) -> Self {
    Self(arena)
  }

  /// What leads to the arena.
  #[inline]
  pub const fn arena(&self) -> &A {
    &self.0
  }

  /// Gives back what [`new`](Self::new) got.
  #[inline]
  pub fn into_arena(self) -> A {
    self.0
  }
}

impl<A> EpochView<A> {
  /// For the methods of the handles, which ask for [`EpochAccess`] themselves.
  #[doc(hidden)]
  #[inline]
  pub const fn __new(arena: A) -> Self {
    Self(arena)
  }
}

// SAFETY: The arena that `A` leads to is an allocator, and this is one of its engines. A copy or a
// clone of the view leads to the same arena, because one of `A` does.
unsafe impl<A: EpochAccess> Allocator for EpochView<A> {
  allocator_methods!(.0: allocate_epoch, deallocate_epoch, resize_epoch);
}
