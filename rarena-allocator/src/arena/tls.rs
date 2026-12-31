// BEGIN_TLS_TARGET_CFG
#![cfg(all(
  feature = "std",
  not(target_family = "wasm"),
  any(
    all(
      target_os = "linux",
      target_pointer_width = "64",
      any(target_env = "gnu", target_env = "musl"),
      any(
        target_arch = "x86_64",
        target_arch = "aarch64",
        target_arch = "riscv64"
      )
    ),
    all(
      target_os = "macos",
      any(target_arch = "aarch64", target_arch = "x86_64")
    ),
    all(
      target_os = "windows",
      target_env = "msvc",
      target_vendor = "pc",
      any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(
      target_os = "freebsd",
      target_pointer_width = "64",
      any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(
      target_os = "netbsd",
      target_pointer_width = "64",
      any(target_arch = "x86_64", target_arch = "aarch64")
    ),
  )
))]
// END_TLS_TARGET_CFG

use core::{cell::Cell, ptr::NonNull};
use std::{boxed::Box, thread::LocalKey};

use super::{
  config::Config,
  error::{Busy, DestroyError, InitError},
  handle::{ArenaSlot, try_box},
  local::LocalArena,
  options::ArenaOptions,
};

pub use std::thread_local;

// Set when the first slot that has held an arena is dropped at the end of its
// thread. From then on `init` refuses: nothing promises that the destructor of a
// slot born this late still runs. Every other operation asks its own slot, so an
// arena stays usable until its own slot is dropped.
// The key has no destructor, so it can be read until the thread is gone.
std::thread_local! {
  static TEARDOWN_TERMINATED: Cell<bool> = const { Cell::new(false) };
}

#[inline]
fn is_terminated() -> bool {
  !matches!(TEARDOWN_TERMINATED.try_with(Cell::get), Ok(false))
}

#[inline]
fn mark_terminated() {
  let _ = TEARDOWN_TERMINATED.try_with(|flag| flag.set(true));
}

/// The slot behind a thread-local handle.
///
/// It changes only between two complete states: with an arena, and without one. Making an arena and
/// dropping it can run code of a user, in a global allocator, and that code may use the handle.
#[doc(hidden)]
pub struct ThreadSlot<C: Config> {
  arena: Cell<Option<NonNull<LocalArena<'static, C>>>>,
  /// Whether the slot has ever held an arena.
  used: Cell<bool>,
}

#[allow(
  clippy::new_without_default,
  reason = "a part of the macro, which needs a constant"
)]
impl<C: Config> ThreadSlot<C> {
  pub const fn new() -> Self {
    Self {
      arena: Cell::new(None),
      used: Cell::new(false),
    }
  }

  /// Whether the slot takes an arena now.
  fn accepts(&self) -> Result<(), InitError> {
    if self.arena.get().is_some() {
      return Err(InitError::AlreadyInitialized);
    }
    if is_terminated() {
      return Err(InitError::ThreadTeardown);
    }
    Ok(())
  }

  pub fn try_destroy(&self) -> Result<(), DestroyError> {
    let arena = self.get().ok_or(DestroyError::NoArena)?;
    if arena.is_in_use() {
      return Err(DestroyError::InUse);
    }
    let live_allocs = arena.live_allocs();
    if live_allocs != 0 {
      return Err(DestroyError::Busy(Busy::new(live_allocs, ())));
    }
    self.release();
    Ok(())
  }

  /// Takes the arena out of the slot, and drops it only then. If one of its blocks is still live, its
  /// memory is lost.
  fn release(&self) {
    if let Some(arena) = self.arena.take() {
      // SAFETY: `try_box` wrote the arena into storage that `Global` returned for precisely this type,
      // and nobody uses it any more.
      drop(unsafe { Box::from_raw(arena.as_ptr()) });
    }
  }
}

impl<C: Config> ArenaSlot for ThreadSlot<C> {
  type Arena = LocalArena<'static, C>;

  fn init(&self, opts: ArenaOptions) -> Result<(), InitError> {
    self.accepts()?;
    let arena = try_box(LocalArena::try_new(opts)?)?;
    // `Global` can have called code that has initialized the slot.
    if let Err(err) = self.accepts() {
      // SAFETY: `try_box` has just returned the storage, and nobody else knows it.
      drop(unsafe { Box::from_raw(arena.as_ptr()) });
      return Err(err);
    }
    self.arena.set(Some(arena));
    self.used.set(true);
    Ok(())
  }

  #[inline]
  fn get(&self) -> Option<&Self::Arena> {
    // SAFETY: `init` has written the arena. Only `release` frees it: after `try_destroy` has seen that
    // nobody uses it, or when the thread ends. An operation of its allocator lets other code run only
    // while it waits for `Global`, and that counts as a use.
    self.arena.get().map(|arena| unsafe { arena.as_ref() })
  }

  #[inline]
  fn with<R>(&self, f: impl FnOnce(&Self::Arena) -> R) -> Option<R> {
    let arena = self.get()?;
    Some(arena.while_in_use(|| f(arena)))
  }
}

impl<C: Config> Drop for ThreadSlot<C> {
  /// The slots of a thread are dropped one after the other when it ends, and each
  /// releases its own arena. Like dropping any `Box` in a thread-local, that may call
  /// the global allocator.
  fn drop(&mut self) {
    // A handle that was asked but never initialized says nothing about the thread.
    if self.used.get() {
      mark_terminated();
      self.release();
    }
  }
}

// Even a const-initialized slot with Drop can call std's opaque TLS destructor
// registration routine on first access. Confine the non-unwinding ABI to that
// lookup. An unexpected unwind in std would abort here. The callback only takes
// an address, so arena operations and Box destruction remain outside this
// boundary and visible to the no-panic checks.
//
// The caller must pass a pointer derived from a &'static LocalKey<ThreadSlot<C>>
// with the same C as this invocation.
#[inline]
unsafe extern "C" fn lookup_slot<C: Config>(
  key: *const core::ffi::c_void,
) -> *const core::ffi::c_void {
  // SAFETY: The caller guarantees the original key type and static lifetime.
  let key = unsafe { &*key.cast::<LocalKey<ThreadSlot<C>>>() };
  key
    .try_with(core::ptr::from_ref)
    .unwrap_or(core::ptr::null())
    .cast()
}

/// Runs `f` on the slot of this thread. `None` if the slot is gone, because the thread is ending.
///
/// # Safety
/// The key belongs to one handle alone, and it is initialized with a constant.
#[doc(hidden)]
#[inline]
pub unsafe fn with_slot<C: Config, R>(
  key: &'static LocalKey<ThreadSlot<C>>,
  f: impl FnOnce(&ThreadSlot<C>) -> R,
) -> Option<R> {
  // SAFETY: `key` is a static reference to the slot for this exact `C`.
  // The pointer casts preserve the provenance of the key and returned slot.
  let ptr = unsafe { lookup_slot::<C>(core::ptr::from_ref(key).cast()) }.cast::<ThreadSlot<C>>();
  // SAFETY: On the supported native TLS targets, a successful lookup of our
  // private const slot points to stable storage on this thread until its TLS
  // destructor runs. That destructor cannot interleave with this synchronous
  // call on the same thread. Explicit destruction only detaches the arena,
  // never the slot. Nested calls share the slot via Cells. The pointer is
  // neither cached nor sent across threads, and `f`'s result cannot borrow
  // its short-lived argument.
  unsafe { ptr.as_ref() }.map(f)
}

/// Defines a type that stands for an arena of the calling thread.
///
/// It takes the name of the type and its [`Config`](crate::arena::Config). The type has no size, is
/// `Copy`, and is an allocator. It stays on its thread, like the
/// [`LocalArena`](crate::arena::LocalArena) behind it, and each thread has to make its own.
///
/// ```
/// use rarena_allocator::{arena::{DestroyError, Hybrid, ArenaOptions}, thread_local_arena};
/// # use rarena_allocator::arena::InitError;
///
/// thread_local_arena! {
///   /// Memory for what one request needs.
///   pub struct Scratch: Hybrid;
/// }
///
/// Scratch.init(ArenaOptions::new())?;
/// let mut words = Vec::new_in(Scratch);
/// words.push("as small as an ordinary `Vec`");
/// assert!(matches!(Scratch.try_destroy(), Err(DestroyError::Busy(_))));
/// drop(words);
/// assert_eq!(Scratch.try_destroy(), Ok(()));
/// # Ok::<(), InitError>(())
/// ```
///
/// Everything else goes through the arena: `Scratch.with(|arena| arena.stats())`.
///
/// # When the thread ends
///
/// The arena goes with its thread, if none of its blocks is alive. **With a live block, its memory
/// stays for ever,** because somebody may still read the block. Thread-locals are dropped in the
/// reverse order of their first use, so a `thread_local!` that keeps such a block must be used for the
/// first time after `init`. Once the first arena of a thread is gone, `init` returns
/// `ThreadTeardown`, and handles whose slot is gone refuse every request.
///
/// A configuration has to be as visible as the type. The macro takes doc comments, and the attributes
/// `cfg`, `allow` and `expect`.
#[macro_export]
macro_rules! thread_local_arena {
  ($($input:tt)*) => {
    $crate::__arena_handle! { @parse thread [] [] $($input)* }
  };
}

#[cfg(test)]
#[test]
fn handles_of_every_kind_reach_their_arena() {
  use core::alloc::{Allocator, Layout};

  use super::{
    Epoch, EpochOptions, Hybrid, MemoryOptions, PurgeMode, PurgeReport, Slab, Tlsf, TlsfOptions,
    options::BackingKind,
  };

  thread_local_arena! { struct TlsfSlot: Tlsf; }
  thread_local_arena! { struct EpochSlot: Epoch; }
  thread_local_arena! { struct SlabSlot: Slab; }
  thread_local_arena! { struct HybridSlot: Hybrid; }

  let heap = |capacity| {
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(capacity)
  };
  let busy = |live| Err(DestroyError::Busy(Busy::new(live, ())));

  TlsfSlot
    .init(ArenaOptions::new().with_memory(heap(16 << 10)))
    .unwrap();
  let layout = Layout::new::<u8>();
  let block = TlsfSlot.allocate_zeroed(layout).unwrap();
  assert_eq!(TlsfSlot.try_destroy(), busy(1));
  TlsfSlot
    .with(|arena| {
      let stats = arena.stats();
      assert_eq!(stats.region_live_allocs(), 1);
      assert!(stats.tlsf().is_some() && stats.epoch().is_none());
      assert_eq!(arena.purge(PurgeMode::ToPool), PurgeReport::default());
      assert_eq!(arena.take_diagnostics().purge_calls(), 1);
      // Nobody can drop the arena while this closure has it.
      assert_eq!(TlsfSlot.try_destroy(), Err(DestroyError::InUse));
    })
    .unwrap();
  // SAFETY: The refused destruction and the purge preserve this whole zeroed block, which is still
  // live with its original layout.
  unsafe {
    let last = block.cast::<u8>().byte_add(block.len() - 1);
    assert_eq!(last.as_ptr().read(), 0);
    TlsfSlot.deallocate(block.cast(), layout);
  }
  assert_eq!(TlsfSlot.try_destroy(), Ok(()));
  assert_eq!(TlsfSlot.try_destroy(), Err(DestroyError::NoArena));
  assert_eq!(TlsfSlot.with(|_| ()), None);

  EpochSlot
    .init(
      ArenaOptions::new()
        .with_memory(heap(512 << 10))
        .with_epoch(EpochOptions::new().with_chunk_size(64 << 10)),
    )
    .unwrap();
  EpochSlot
    .with(|arena| {
      arena.advance_epoch();
      arena.reset_idle_epochs();
      arena.try_reset_epochs().unwrap();
    })
    .unwrap();
  assert_eq!(EpochSlot.try_destroy(), Ok(()));

  SlabSlot
    .init(ArenaOptions::new().with_memory(heap(256 << 10)))
    .unwrap();
  let layout = Layout::from_size_align(64, 8).unwrap();
  let block = SlabSlot.allocate(layout).unwrap();
  assert_eq!(SlabSlot.try_destroy(), busy(1));
  // SAFETY: The block is live with `layout`.
  unsafe { SlabSlot.deallocate(block.cast(), layout) };
  SlabSlot
    .with(|arena| {
      assert_eq!(arena.set_slab_empty_page_cache_limit(0), 8);
      assert_eq!(arena.set_slab_empty_page_cache_limit(0), 0);
      assert_eq!(arena.stats().slab().unwrap().empty_cached_pages(), 0);
    })
    .unwrap();
  assert_eq!(SlabSlot.try_destroy(), Ok(()));

  HybridSlot
    .init(
      ArenaOptions::new()
        .with_memory(heap(2 << 20))
        .with_epoch(EpochOptions::new().with_chunk_size(64 << 10))
        .with_tlsf(
          TlsfOptions::new()
            .with_span_size(256 << 10)
            .with_huge_direct_threshold(512 << 10),
        ),
    )
    .unwrap();
  let view = HybridSlot.epoch();
  assert_eq!(size_of_val(&view), 0);
  let in_slab = HybridSlot.allocate(layout).unwrap();
  let in_epoch = view.allocate(layout).unwrap();
  let stats = HybridSlot.with(|arena| arena.stats()).unwrap();
  assert_eq!(stats.epoch().unwrap().epoch_region_live_allocs(), 1);
  assert_eq!(stats.region_live_allocs(), 2);
  // SAFETY: Both blocks are live with `layout`, and each way into the arena frees any of its blocks.
  unsafe {
    view.deallocate(in_slab.cast(), layout);
    HybridSlot.deallocate(in_epoch.cast(), layout);
  }
  assert_eq!(HybridSlot.try_destroy(), Ok(()));
}
