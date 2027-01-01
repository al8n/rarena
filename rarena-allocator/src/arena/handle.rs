//! Handles without a size: types that stand for an arena in a thread-local or in a static.

use core::{
  alloc::{AllocError, Allocator, Layout},
  ptr::NonNull,
};
use std::alloc::Global;

use super::{
  error::{InitError, OsError},
  local::Resize,
  losses,
  options::ArenaOptions,
  sealed,
  view::{EpochAccess, EpochView, allocator_methods},
};

/// Where a handle keeps its arena.
#[doc(hidden)]
pub trait ArenaSlot {
  type Arena;

  fn init(&self, opts: ArenaOptions) -> Result<(), InitError>;

  /// The arena, for one operation of an allocator. No code of a user runs in it but `Global`.
  fn get(&self) -> Option<&Self::Arena>;

  /// Runs `f` on the arena, which nobody can drop meanwhile.
  fn with<R>(&self, f: impl FnOnce(&Self::Arena) -> R) -> Option<R>;
}

/// A type without a size that stands for one arena: `thread_local_arena!` makes one for each thread,
/// and `static_arena!` one for the whole process.
///
/// A handle is an [`Allocator`] itself, so `Vec::new_in(Scratch)` is as large as an ordinary `Vec`. The
/// macros write the methods of this trait as methods of the type too, so nobody has to import it.
///
/// # Safety
/// `reach` always leads to the one slot of this type, on this thread or in this process. It runs `f`
/// at most once, and nothing else that is a user's.
pub unsafe trait ArenaHandle: Copy + 'static {
  /// The arena that the handle stands for.
  type Arena: Allocator + 'static;
  #[doc(hidden)]
  type Slot: ArenaSlot<Arena = Self::Arena>;
  /// `None` if the thread is ending and its slot is gone.
  #[doc(hidden)]
  fn reach<R>(f: impl FnOnce(&Self::Slot) -> R) -> Option<R>;

  /// Makes the arena. Until then, the handle refuses every request.
  fn init(self, opts: ArenaOptions) -> Result<(), InitError> {
    Self::reach(|slot| slot.init(opts)).unwrap_or(Err(InitError::ThreadTeardown))
  }

  /// Runs `f` on the arena. `None` if there is none: `init` was not called here, or this thread is
  /// ending.
  #[inline]
  fn with<R>(self, f: impl FnOnce(&Self::Arena) -> R) -> Option<R> {
    Self::reach(|slot| slot.with(f)).flatten()
  }

  /// The epoch engine of the arena, as an allocator without a size.
  #[inline]
  fn epoch(self) -> EpochView<Behind<Self>>
  where
    Self::Arena: EpochAccess,
  {
    EpochView::new(Behind(self))
  }
}

/// The arena behind the handle `H`: an [`Allocator`] that has no size, and that is `Send` if `H` is.
#[derive(Debug, Clone, Copy)]
pub struct Behind<H>(H);

impl<H: ArenaHandle> Behind<H> {
  /// The arena behind `handle`.
  #[inline]
  pub const fn new(handle: H) -> Self {
    Self(handle)
  }

  /// `None` if there is no arena.
  #[inline]
  fn get<R>(f: impl FnOnce(&H::Arena) -> R) -> Option<R> {
    H::reach(|slot| slot.get().map(f)).flatten()
  }

  /// Blocks without a size need no arena, so all three functions look for them before they look for one.
  #[inline]
  fn allocate_with(
    layout: Layout,
    f: impl FnOnce(&H::Arena) -> Result<NonNull<[u8]>, AllocError>,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() == 0 {
      return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
    }
    Self::get(f).unwrap_or(Err(AllocError))
  }

  #[inline]
  fn deallocate_with(old: Layout, f: impl FnOnce(&H::Arena)) {
    if old.size() != 0 && Self::get(f).is_none() {
      late_free();
    }
  }

  /// `f` does everything else, and `allocate` and `free` are the other two ways.
  #[inline]
  fn resize_with(
    old: Layout,
    new: Layout,
    f: impl FnOnce(&H::Arena) -> Result<NonNull<[u8]>, AllocError>,
    allocate: impl FnOnce() -> Result<NonNull<[u8]>, AllocError>,
    free: impl FnOnce(),
  ) -> Result<NonNull<[u8]>, AllocError> {
    if old.size() == 0 {
      return allocate();
    }
    if new.size() == 0 {
      free();
      return Ok(NonNull::slice_from_raw_parts(new.dangling_ptr(), 0));
    }
    Self::get(f).unwrap_or(Err(AllocError))
  }

  #[inline]
  fn allocate_behind(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    Self::allocate_with(layout, |arena| {
      if zeroed {
        arena.allocate_zeroed(layout)
      } else {
        arena.allocate(layout)
      }
    })
  }

  /// # Safety
  /// As for [`Allocator::deallocate`].
  #[inline]
  unsafe fn deallocate_behind(&self, ptr: NonNull<u8>, old: Layout) {
    // SAFETY: Forwarded unchanged to the one arena of this handle.
    Self::deallocate_with(old, |arena| unsafe { arena.deallocate(ptr, old) });
  }

  /// # Safety
  /// As for the method of [`Allocator`] that `kind` names.
  #[inline]
  unsafe fn resize_behind(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    Self::resize_with(
      old,
      new,
      // SAFETY: Forwarded unchanged to the one arena of this handle.
      |arena| unsafe {
        match kind {
          Resize::Grow => arena.grow(ptr, old, new),
          Resize::GrowZeroed => arena.grow_zeroed(ptr, old, new),
          Resize::Shrink => arena.shrink(ptr, old, new),
        }
      },
      || self.allocate_behind(new, kind == Resize::GrowZeroed),
      // SAFETY: A block that shrinks to nothing is freed.
      || unsafe { self.deallocate_behind(ptr, old) },
    )
  }
}

/// Counts a free that has found no arena.
#[cold]
#[inline]
fn late_free() {
  losses::record_late_free();
}

// SAFETY: Every copy leads to the one arena of `H`. If that is gone, all of its blocks were freed or
// its memory stays for ever.
unsafe impl<H: ArenaHandle> Allocator for Behind<H> {
  allocator_methods!(allocate_behind, deallocate_behind, resize_behind);
}

impl<H: ArenaHandle> sealed::Sealed for Behind<H> {}
impl<H: ArenaHandle> EpochAccess for Behind<H>
where
  H::Arena: EpochAccess,
{
  #[inline]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    Self::allocate_with(layout, |arena| arena.allocate_epoch(layout, zeroed))
  }

  #[inline]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
    // SAFETY: Forwarded unchanged to the one arena of this handle.
    Self::deallocate_with(old, |arena| unsafe { arena.deallocate_epoch(ptr, old) });
  }

  #[inline]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    Self::resize_with(
      old,
      new,
      // SAFETY: Forwarded unchanged to the one arena of this handle.
      |arena| unsafe { arena.resize_epoch(ptr, old, new, kind) },
      || self.allocate_epoch(new, kind == Resize::GrowZeroed),
      // SAFETY: A block that shrinks to nothing is freed.
      || unsafe { self.deallocate_epoch(ptr, old) },
    )
  }
}

/// Moves `value` into memory from `Global`. A `Box` would end the process if there is none.
#[cfg_attr(
  not(target_has_atomic = "64"),
  allow(dead_code, reason = "there is neither kind of handle without them")
)]
pub(super) fn try_box<T>(value: T) -> Result<NonNull<T>, InitError> {
  let storage = Global
    .allocate(Layout::new::<T>())
    .map_err(|AllocError| InitError::AllocationFailed(OsError::UNKNOWN))?
    .cast::<T>();
  // SAFETY: The storage is unique, with precisely this size and alignment.
  unsafe { storage.write(value) };
  Ok(storage)
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
mod fixed {
  use core::{
    ptr,
    sync::atomic::{AtomicPtr, Ordering},
  };
  use std::boxed::Box;

  use super::*;
  use crate::arena::{config::Config, sync::Arena};

  /// The slot behind a static handle. Its arena is never dropped, because nobody can prove that no copy
  /// of the handle is left.
  #[doc(hidden)]
  pub struct StaticSlot<C: Config> {
    arena: AtomicPtr<Arena<'static, C>>,
  }

  #[allow(
    clippy::new_without_default,
    reason = "a part of the macro, which needs a constant"
  )]
  impl<C: Config> StaticSlot<C> {
    pub const fn new() -> Self {
      Self {
        arena: AtomicPtr::new(ptr::null_mut()),
      }
    }

    #[inline]
    pub fn get(&'static self) -> Option<&'static Arena<'static, C>> {
      // SAFETY: `init` has published a complete arena, and nobody drops it.
      unsafe { self.arena.load(Ordering::Acquire).as_ref() }
    }
  }

  impl<C: Config> ArenaSlot for StaticSlot<C> {
    type Arena = Arena<'static, C>;

    fn init(&self, opts: ArenaOptions) -> Result<(), InitError> {
      if !self.arena.load(Ordering::Relaxed).is_null() {
        return Err(InitError::AlreadyInitialized);
      }
      let arena = try_box(Arena::try_new(opts)?)?;
      self
        .arena
        .compare_exchange(
          ptr::null_mut(),
          arena.as_ptr(),
          Ordering::Release,
          Ordering::Relaxed,
        )
        .map(|_| ())
        .map_err(|_| {
          // SAFETY: Another thread was faster. Nobody else knows this arena, which `Global` has given
          // precisely this size and alignment.
          drop(unsafe { Box::from_raw(arena.as_ptr()) });
          InitError::AlreadyInitialized
        })
    }

    #[inline]
    fn get(&self) -> Option<&Self::Arena> {
      // SAFETY: `init` has published a complete arena, and nobody drops it.
      unsafe { self.arena.load(Ordering::Acquire).as_ref() }
    }

    #[inline]
    fn with<R>(&self, f: impl FnOnce(&Self::Arena) -> R) -> Option<R> {
      ArenaSlot::get(self).map(f)
    }
  }
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
pub use fixed::StaticSlot;

/// Defines a type that stands for one arena of the whole process.
///
/// It takes the name of the type and its [`Config`](crate::arena::Config). The type has no size, is `Copy`,
/// `Send` and `Sync`, and is an allocator, like `&'static Arena`. It needs an arena before it can
/// serve anything, and that one lives as long as the process.
///
/// ```
/// use rarena_allocator::{arena::{Hybrid, ArenaOptions}, static_arena};
/// # use rarena_allocator::arena::InitError;
///
/// static_arena! {
///   /// The arena for everything that threads pass to each other.
///   pub struct Shared: Hybrid;
/// }
///
/// Shared.init(ArenaOptions::new())?;
/// let mut lines = Vec::new_in(Shared);
/// lines.push(1_u8);
/// std::thread::spawn(move || assert_eq!(lines, [1])).join().unwrap();
/// assert_eq!(Shared.with(|arena| arena.stats().region_live_allocs()), Some(0));
/// # Ok::<(), InitError>(())
/// ```
///
/// A configuration has to be as visible as the type. The macro takes doc comments, and the attributes
/// `cfg`, `allow` and `expect`.
#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[macro_export]
macro_rules! static_arena {
  ($($input:tt)*) => {
    $crate::__arena_handle! { @parse shared [] [] $($input)* }
  };
}

/// Collects the attributes for the type alone, and those for all that belongs to it. So a `cfg` can
/// never hide the type and leave its implementations.
#[doc(hidden)]
#[macro_export]
macro_rules! __arena_handle {
  (@parse $kind:ident [$($own:tt)*] [$($all:tt)*] #[doc $($text:tt)*] $($rest:tt)*) => {
    $crate::__arena_handle! { @parse $kind [$($own)* #[doc $($text)*]] [$($all)*] $($rest)* }
  };
  (@parse $kind:ident [$($own:tt)*] [$($all:tt)*] #[expect($($lint:tt)*)] $($rest:tt)*) => {
    $crate::__arena_handle! { @parse $kind [$($own)* #[expect($($lint)*)]] [$($all)*] $($rest)* }
  };
  (@parse $kind:ident [$($own:tt)*] [$($all:tt)*] #[allow($($lint:tt)*)] $($rest:tt)*) => {
    $crate::__arena_handle! { @parse $kind [$($own)*] [$($all)* #[allow($($lint)*)]] $($rest)* }
  };
  (@parse $kind:ident [$($own:tt)*] [$($all:tt)*] #[cfg($cfg:meta)] $($rest:tt)*) => {
    $crate::__arena_handle! { @parse $kind [$($own)*] [$($all)* #[cfg($cfg)]] $($rest)* }
  };
  (@parse $kind:ident [$($own:tt)*] [$($all:tt)*] #[$($other:tt)*] $($rest:tt)*) => {
    ::core::compile_error!("this macro takes doc comments and the attributes `cfg`, `allow` and `expect`");
  };

  (@parse shared [$($own:tt)*] [$($all:tt)*] $vis:vis struct $name:ident: $config:ty $(;)?) => {
    $($own)*
    $($all)*
    #[derive(Debug, Clone, Copy)]
    $vis struct $name;

    $($all)*
    const _: () = {
      static SLOT: $crate::arena::__private::StaticSlot<$config> =
        $crate::arena::__private::StaticSlot::new();

      // SAFETY: The static above belongs to this type alone.
      unsafe impl $crate::arena::ArenaHandle for $name {
        type Arena = $crate::arena::Arena<'static, $config>;
        type Slot = $crate::arena::__private::StaticSlot<$config>;

        #[inline]
        fn reach<R>(f: impl ::core::ops::FnOnce(&Self::Slot) -> R) -> ::core::option::Option<R> {
          ::core::option::Option::Some(f(&SLOT))
        }
      }

      impl $name {
        /// The arena, for as long as the process lives. `None` if `init` was not called.
        #[allow(dead_code)]
        #[inline]
        $vis fn get(
          self,
        ) -> ::core::option::Option<&'static $crate::arena::Arena<'static, $config>> {
          SLOT.get()
        }
      }

      $crate::__arena_handle! { @methods $vis $name }
    };
  };

  (@parse thread [$($own:tt)*] [$($all:tt)*] $vis:vis struct $name:ident: $config:ty $(;)?) => {
    $($own)*
    $($all)*
    #[derive(Debug, Clone, Copy)]
    $vis struct $name {
      // The arena belongs to a thread, and so does the handle.
      _thread: ::core::marker::PhantomData<*mut ()>,
    }

    $($all)*
    #[allow(non_upper_case_globals, dead_code, reason = "it stands for the type, as if that had no fields")]
    $vis const $name: $name = $name {
      _thread: ::core::marker::PhantomData,
    };

    $($all)*
    const _: () = {
      $crate::arena::tls::thread_local! {
        static SLOT: $crate::arena::tls::ThreadSlot<$config> =
          const { $crate::arena::tls::ThreadSlot::new() };
      }

      // SAFETY: The key above belongs to this type alone, and making its value runs no code.
      unsafe impl $crate::arena::ArenaHandle for $name {
        type Arena = $crate::arena::LocalArena<'static, $config>;
        type Slot = $crate::arena::tls::ThreadSlot<$config>;

        #[inline]
        fn reach<R>(f: impl ::core::ops::FnOnce(&Self::Slot) -> R) -> ::core::option::Option<R> {
          // SAFETY: `SLOT` is a constant-initialized key.
          unsafe { $crate::arena::tls::with_slot(&SLOT, f) }
        }
      }

      impl $name {
        /// Destroys the arena of this thread, if nobody uses it and none of its blocks is live. After
        /// that, `init` can make another one.
        #[allow(dead_code)]
        $vis fn try_destroy(self) -> ::core::result::Result<(), $crate::arena::DestroyError> {
          <Self as $crate::arena::ArenaHandle>::reach(|slot| slot.try_destroy())
            .unwrap_or(::core::result::Result::Err($crate::arena::DestroyError::NoArena))
        }
      }

      $crate::__arena_handle! { @methods $vis $name }
    };
  };

  (@methods $vis:vis $name:ident) => {
    #[allow(dead_code)]
    impl $name {
      /// Makes the arena. Until then, the handle refuses every request.
      $vis fn init(
        self,
        opts: $crate::arena::ArenaOptions,
      ) -> ::core::result::Result<(), $crate::arena::InitError> {
        $crate::arena::ArenaHandle::init(self, opts)
      }

      /// Runs `f` on the arena. `None` if there is none.
      #[inline]
      $vis fn with<R>(
        self,
        f: impl ::core::ops::FnOnce(&<Self as $crate::arena::ArenaHandle>::Arena) -> R,
      ) -> ::core::option::Option<R> {
        $crate::arena::ArenaHandle::with(self, f)
      }

      /// The epoch engine of the arena, as an allocator without a size.
      #[inline]
      $vis fn epoch<A>(self) -> $crate::arena::EpochView<$crate::arena::Behind<Self>>
      where
        // `A` puts the question off until the method is called. A type without an epoch engine is no
        // error as long as nobody asks for one.
        Self: $crate::arena::ArenaHandle<Arena = A>,
        A: $crate::arena::EpochAccess,
      {
        $crate::arena::EpochView::__new($crate::arena::Behind::new(self))
      }
    }

    // SAFETY: Every copy leads to the one arena behind this handle.
    unsafe impl ::core::alloc::Allocator for $name {
      #[inline]
      fn allocate(
        &self,
        layout: ::core::alloc::Layout,
      ) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        ::core::alloc::Allocator::allocate(&$crate::arena::Behind::new(*self), layout)
      }

      #[inline]
      fn allocate_zeroed(
        &self,
        layout: ::core::alloc::Layout,
      ) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        ::core::alloc::Allocator::allocate_zeroed(&$crate::arena::Behind::new(*self), layout)
      }

      #[inline]
      unsafe fn deallocate(&self, ptr: ::core::ptr::NonNull<u8>, layout: ::core::alloc::Layout) {
        // SAFETY: Forwarded unchanged.
        unsafe {
          ::core::alloc::Allocator::deallocate(&$crate::arena::Behind::new(*self), ptr, layout)
        }
      }

      #[inline]
      unsafe fn grow(
        &self,
        ptr: ::core::ptr::NonNull<u8>,
        old: ::core::alloc::Layout,
        new: ::core::alloc::Layout,
      ) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        // SAFETY: Forwarded unchanged.
        unsafe { ::core::alloc::Allocator::grow(&$crate::arena::Behind::new(*self), ptr, old, new) }
      }

      #[inline]
      unsafe fn grow_zeroed(
        &self,
        ptr: ::core::ptr::NonNull<u8>,
        old: ::core::alloc::Layout,
        new: ::core::alloc::Layout,
      ) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        // SAFETY: Forwarded unchanged.
        unsafe {
          ::core::alloc::Allocator::grow_zeroed(&$crate::arena::Behind::new(*self), ptr, old, new)
        }
      }

      #[inline]
      unsafe fn shrink(
        &self,
        ptr: ::core::ptr::NonNull<u8>,
        old: ::core::alloc::Layout,
        new: ::core::alloc::Layout,
      ) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        // SAFETY: Forwarded unchanged.
        unsafe { ::core::alloc::Allocator::shrink(&$crate::arena::Behind::new(*self), ptr, old, new) }
      }
    }
  };
}
