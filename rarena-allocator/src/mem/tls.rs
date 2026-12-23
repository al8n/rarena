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

use core::{
  alloc::{AllocError, Allocator, Layout},
  cell::Cell,
  marker::PhantomData,
  ptr::NonNull,
};
use std::{alloc::Global, thread::LocalKey};

use super::{
  error::{DestroyError, InitError, ResetError, TlsControlError, TlsResetError},
  local::{
    Access, Entry, LocalArenaBackend, LocalBorrowState, LocalEpochBackend, LocalSlabBackend,
    LocalTlsfCompositeBackend, Observers,
  },
  losses,
  options::{Options, PurgeMode},
  stats::{ArenaStats, DiagnosticsSnapshot, PurgeReport},
};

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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TlsState {
  Uninitialized,
  Initializing,
  Ready,
  Borrowed,
  PinnedExternal,
  Closing,
  Destroyed,
  Retained,
}

impl From<LocalBorrowState> for TlsState {
  #[inline]
  fn from(value: LocalBorrowState) -> Self {
    match value {
      LocalBorrowState::Ready => Self::Ready,
      LocalBorrowState::Borrowed => Self::Borrowed,
      LocalBorrowState::PinnedExternal => Self::PinnedExternal,
    }
  }
}

/// Native thread-local owner used by the generated handle.
#[doc(hidden)]
pub struct TlsSlot<A: LocalArenaBackend + 'static> {
  state: Cell<TlsState>,
  region_root_addr: Cell<usize>,
  region_usable_len: Cell<usize>,
  retained_region_frees: Cell<usize>,
  retained_fallback_frees: Cell<usize>,
  reentry_rejected_events: Cell<u64>,
  arena: Cell<Option<NonNull<A>>>,
}

#[allow(
  clippy::new_without_default,
  reason = "This constructor is a low-level helper for native TLS initialization"
)]
impl<A: LocalArenaBackend + 'static> TlsSlot<A> {
  /// Create an uninitialized slot without allocating or registering callbacks.
  ///
  /// This low-level macro helper is only for initializing a native TLS key.
  /// Dropping a slot that never held an arena has no effect on the thread. After
  /// one that did is dropped, no key can initialize a new arena on that thread.
  /// Arenas in other slots stay usable. Use the generated handle's
  /// `try_destroy()` to release an arena and allow subsequent reinitialization.
  pub const fn new() -> Self {
    Self {
      state: Cell::new(TlsState::Uninitialized),
      region_root_addr: Cell::new(0),
      region_usable_len: Cell::new(0),
      retained_region_frees: Cell::new(0),
      retained_fallback_frees: Cell::new(0),
      reentry_rejected_events: Cell::new(0),
      arena: Cell::new(None),
    }
  }

  #[inline]
  fn observers(&self) -> Observers<'_> {
    Observers {
      retained_region_frees: &self.retained_region_frees,
      retained_fallback_frees: &self.retained_fallback_frees,
      reentry_rejected_events: &self.reentry_rejected_events,
    }
  }

  #[inline]
  fn ready(&self, free: Option<NonNull<u8>>) -> Result<NonNull<A>, TlsControlError> {
    match self.state.get() {
      TlsState::Ready => self.arena.get().ok_or(TlsControlError::ThreadTeardown),
      TlsState::Uninitialized | TlsState::Destroyed => Err(Self::without_arena()),
      TlsState::Retained => Err(TlsControlError::ThreadTeardown),
      TlsState::Borrowed | TlsState::PinnedExternal => {
        self.observers().reject(
          free,
          self.region_root_addr.get(),
          self.region_usable_len.get(),
        );
        Err(TlsControlError::InFlight)
      }
      TlsState::Initializing | TlsState::Closing => {
        // No backend is attached in these states. There is no live range to classify.
        self.observers().reject(None, 0, 0);
        Err(TlsControlError::InFlight)
      }
    }
  }

  /// Why a slot without an arena refuses: the thread is ending, or `init` was not called.
  #[cold]
  fn without_arena() -> TlsControlError {
    if is_terminated() {
      TlsControlError::ThreadTeardown
    } else {
      TlsControlError::NotInitialized
    }
  }

  fn init(&self, opts: Options) -> Result<(), InitError> {
    match self.state.get() {
      TlsState::Uninitialized | TlsState::Destroyed => {}
      TlsState::Ready => return Err(InitError::AlreadyInitialized),
      TlsState::Retained => return Err(InitError::ThreadTeardown),
      _ => {
        self.observers().reject(None, 0, 0);
        return Err(InitError::InFlight);
      }
    }
    if is_terminated() {
      return Err(InitError::ThreadTeardown);
    }
    self.state.set(TlsState::Initializing);
    let result = self.install(opts);
    self.state.set(if result.is_ok() {
      TlsState::Ready
    } else {
      TlsState::Uninitialized
    });
    result
  }

  fn install(&self, opts: Options) -> Result<(), InitError> {
    let arena = A::try_owned(opts, super::local::OwnerToken(()))?;
    let (root, len) = arena.bounds();
    // Reserve the Box storage fallibly. A failed allocation drops the unpublished
    // arena while recursive calls still observe Initializing.
    let storage = Global
      .allocate(Layout::new::<A>())
      .map_err(|_| InitError::AllocationFailed)?
      .cast::<A>();
    // SAFETY: Global returned unique storage with precisely A's size and alignment.
    unsafe { storage.as_ptr().write(arena) };
    self.region_root_addr.set(root.addr().get());
    self.region_usable_len.set(len);
    self.arena.set(Some(storage));
    Ok(())
  }

  fn try_destroy(&self) -> Result<(), DestroyError> {
    let ptr = self.ready(None).map_err(|err| match err {
      TlsControlError::NotInitialized => DestroyError::NotInitialized,
      TlsControlError::InFlight => DestroyError::InFlight,
      TlsControlError::ThreadTeardown => DestroyError::ThreadTeardown,
    })?;
    // SAFETY: Ready owns an initialized, unborrowed backend. This read ends before detach.
    let live_allocs = unsafe { ptr.as_ref() }.total_live_allocs();
    if !self.observers().can_destroy(live_allocs) {
      // Retained frees remain in the live gauges. They independently veto destruction
      // but must not be added a second time to the number of live allocations.
      return Err(DestroyError::Busy { live_allocs });
    }
    self.close();
    Ok(())
  }

  fn close(&self) {
    let ptr = self.arena.take();
    self.state.set(TlsState::Closing);
    if let Some(ptr) = ptr {
      // SAFETY: the unique pointer from install was detached exactly once. Its
      // allocation used Global with Layout::new::<A>(), and no users remain.
      unsafe { drop(Box::from_raw(ptr.as_ptr())) };
    }
    self.state.set(TlsState::Destroyed);
  }

  fn retain(&self) {
    // A raw pointer has no destructor. Forget the box and everything it owns.
    if self.arena.take().is_some() {
      losses::record_region(self.region_usable_len.get());
    }
    self.state.set(TlsState::Retained);
  }
}

impl<A: LocalArenaBackend + 'static> Drop for TlsSlot<A> {
  /// The slots of a thread are dropped one after the other when it ends, and each
  /// releases its own arena, unless one of its blocks is still alive. Like dropping
  /// any `Box` in a thread-local, that may call the global allocator.
  fn drop(&mut self) {
    let state = self.state.get();
    if state == TlsState::Uninitialized {
      // A standalone slot, or a handle that was asked but never initialized.
      return;
    }
    mark_terminated();
    match state {
      TlsState::Ready => {
        if let Some(ptr) = self.arena.get()
          // SAFETY: the Ready backend is attached and unborrowed during this read.
          && self.observers().can_destroy(unsafe { ptr.as_ref() }.total_live_allocs())
        {
          self.close();
        } else {
          self.retain();
        }
      }
      TlsState::Initializing | TlsState::Borrowed | TlsState::PinnedExternal => self.retain(),
      TlsState::Uninitialized | TlsState::Closing | TlsState::Destroyed | TlsState::Retained => {}
    }
  }
}

/// Implementation detail of the macro. The macro owns one static key per tag.
#[doc(hidden)]
pub struct TlsKey<A: LocalArenaBackend + 'static> {
  slot: &'static LocalKey<TlsSlot<A>>,
  _marker: PhantomData<*mut A>,
}

// Even a const-initialized slot with Drop can call std's opaque TLS destructor
// registration routine on first access. Confine the non-unwinding ABI to that
// lookup. An unexpected unwind in std would abort here. The callback only takes
// an address, so admission, arena operations and Box destruction all remain
// outside this boundary and visible to the no-panic checks.
//
// The caller must pass a pointer derived from a &'static LocalKey<TlsSlot<A>>
// with the same A as this invocation.
#[inline]
unsafe extern "C" fn lookup_slot<A: LocalArenaBackend + 'static>(
  key: *const core::ffi::c_void,
) -> *const core::ffi::c_void {
  // SAFETY: The caller guarantees the original key type and static lifetime.
  let key = unsafe { &*key.cast::<LocalKey<TlsSlot<A>>>() };
  key
    .try_with(core::ptr::from_ref)
    .unwrap_or(core::ptr::null())
    .cast()
}

/// Counts the call if it was a free that found no arena. A free that came while the arena was in use
/// is counted by the arena.
#[cold]
#[inline]
fn refused(err: TlsControlError, free: Option<NonNull<u8>>) -> TlsControlError {
  if free.is_some() && err != TlsControlError::InFlight {
    losses::record_late_free();
  }
  err
}

#[inline]
fn with_tls_slot<A: LocalArenaBackend + 'static, U>(
  key: &'static LocalKey<TlsSlot<A>>,
  f: impl FnOnce(&TlsSlot<A>) -> U,
) -> Result<U, TlsControlError> {
  // SAFETY: `key` is a static reference to the slot for this exact `A`.
  // The pointer casts preserve the provenance of the key and returned slot.
  let ptr = unsafe { lookup_slot::<A>(core::ptr::from_ref(key).cast()) }.cast::<TlsSlot<A>>();
  // SAFETY: On the supported native TLS targets, a successful lookup of our
  // private const slot points to stable storage on this thread until its TLS
  // destructor runs. That destructor cannot interleave with this synchronous
  // call on the same thread. Explicit destruction only detaches the backend,
  // never the slot. Reentry shares the slot via Cells and must still pass
  // admission to access the backend. The pointer is neither cached nor sent
  // across threads, and `f`'s result cannot borrow its short-lived argument.
  let slot = unsafe { ptr.as_ref() }.ok_or(TlsControlError::ThreadTeardown)?;
  Ok(f(slot))
}

impl<A: LocalArenaBackend + 'static> TlsKey<A> {
  /// Bind a generated handle to its private native TLS key.
  ///
  /// # Safety
  /// The key must be the private, const-initialized slot of a unique handle
  /// definition. Initialization must neither call arbitrary code nor unwind.
  pub const unsafe fn new(slot: &'static LocalKey<TlsSlot<A>>) -> Self {
    Self {
      slot,
      _marker: PhantomData,
    }
  }

  #[inline]
  fn slot<U>(&self, f: impl FnOnce(&TlsSlot<A>) -> U) -> Result<U, TlsControlError> {
    with_tls_slot(self.slot, f)
  }

  /// Initialize this thread's slot with a new owned arena.
  #[inline]
  pub fn init(&self, opts: Options) -> Result<(), InitError> {
    self
      .slot(|slot| slot.init(opts))
      .map_err(|_| InitError::ThreadTeardown)?
  }

  /// Release the arena if no live or retained allocations remain, permitting reinitialization.
  #[inline]
  pub fn try_destroy(&self) -> Result<(), DestroyError> {
    self
      .slot(TlsSlot::try_destroy)
      .map_err(|_| DestroyError::ThreadTeardown)?
  }

  /// Snapshot the calling thread's capacity, ownership gauges and optional metrics.
  #[inline]
  pub fn stats(&self) -> Result<ArenaStats, TlsControlError> {
    self.with_access(None, |access| access.stats())
  }

  /// Drain diagnostic events while preserving ownership gauges and cumulative metrics.
  #[inline]
  pub fn take_diagnostics(&self) -> Result<DiagnosticsSnapshot, TlsControlError> {
    self.with_access(None, |access| access.take_diagnostics())
  }

  /// Return cached chunks to the pool and optionally release free physical pages.
  #[inline]
  pub fn purge(&self, mode: PurgeMode) -> Result<PurgeReport, TlsControlError> {
    self.with_access(None, |access| access.backend().purge(mode))
  }
}

impl<A: LocalEpochBackend + 'static> TlsKey<A> {
  /// Return the epoch-view key bound to this same native TLS slot.
  #[inline]
  pub const fn epoch_key(&self) -> TlsEpochKey<A> {
    TlsEpochKey {
      slot: self.slot,
      _marker: PhantomData,
    }
  }

  /// Seal the active epoch while preserving all live blocks.
  #[inline]
  pub fn advance_epoch(&self) -> Result<(), TlsControlError> {
    self.with_access(None, |access| access.backend().advance_epoch())
  }

  /// Recycle epoch chunks that have no live allocations.
  #[inline]
  pub fn reset_idle(&self) -> Result<(), TlsControlError> {
    self.with_access(None, |access| access.backend().reset_idle())
  }

  /// Reset every epoch chunk, failing without mutation if any epoch block remains live.
  #[inline]
  pub fn try_reset_all(&self) -> Result<(), TlsResetError> {
    self
      .with_access(None, |access| access.backend().try_reset_all())
      .map_err(|err| match err {
        TlsControlError::NotInitialized => TlsResetError::NotInitialized,
        TlsControlError::InFlight => TlsResetError::InFlight,
        TlsControlError::ThreadTeardown => TlsResetError::ThreadTeardown,
      })?
      .map_err(|err| match err {
        ResetError::InFlight => TlsResetError::InFlight,
        ResetError::Busy { live_allocs } => TlsResetError::Busy { live_allocs },
      })
  }
}

impl<A: LocalSlabBackend + 'static> TlsKey<A> {
  /// Update the per-class cached empty-page limit and immediately retire any excess cached pages.
  #[inline]
  pub fn set_slab_empty_page_cache_limit(&self, limit: usize) -> Result<(), TlsControlError> {
    self.with_access(None, |access| {
      access.backend().set_slab_empty_page_cache_limit(limit)
    })
  }
}

impl<A: LocalTlsfCompositeBackend + 'static> TlsKey<A> {
  /// Update the composite TLSF cached empty-span limit and immediately retire any excess cached
  /// spans back to `GranulePool`.
  #[inline]
  pub fn set_tlsf_empty_span_cache_limit(&self, limit: usize) -> Result<(), TlsControlError> {
    self.with_access(None, |access| {
      access.backend().set_tlsf_empty_span_cache_limit(limit)
    })
  }
}

impl<A: LocalArenaBackend + 'static> Entry for TlsKey<A> {
  const NEED_STATE_GUARD: bool = A::FALLBACK_GLOBAL;
  const EPOCH_VIEW: bool = false;
  type Arena = A;
  type State = TlsState;
  type Error = TlsControlError;
  type Owner<'a>
    = ()
  where
    Self: 'a;

  #[inline]
  fn with_access<U>(
    &self,
    free: Option<NonNull<u8>>,
    f: impl FnOnce(&mut Access<'_, Self>) -> U,
  ) -> Result<U, TlsControlError> {
    self
      .slot(|slot| {
        let ptr = slot.ready(free)?;
        // SAFETY: Ready guarantees the unique initialized box remains attached
        // until admission ends. There is no callback between ready() and borrow().
        // FallbackGlobal enters Borrowed before it may call Global. With ReturnError
        // no operation calls Global or user code, as for the direct owners (`Entry`
        // in local.rs), so no second access can begin and none has to be refused.
        let mut access = unsafe { Access::<Self>::borrow(ptr, &slot.state, slot.observers(), ()) };
        Ok(f(&mut access))
      })
      .flatten()
      .map_err(|err| refused(err, free))
  }
}

// SAFETY: each key is thread-confined. Destruction refuses live allocations, and
// thread exit retains their storage. One guard mediates every nonzero operation
// that may call out of the arena.
unsafe impl<A: LocalArenaBackend + 'static> Allocator for TlsKey<A> {
  super::local::allocator_methods!();
}

/// Epoch-view key sharing the exact same native `TlsSlot` as its primary `TlsKey`.
#[doc(hidden)]
pub struct TlsEpochKey<A: LocalEpochBackend + 'static> {
  slot: &'static LocalKey<TlsSlot<A>>,
  _marker: PhantomData<*mut A>,
}

impl<A: LocalEpochBackend + 'static> Entry for TlsEpochKey<A> {
  const NEED_STATE_GUARD: bool = A::FALLBACK_GLOBAL;
  const EPOCH_VIEW: bool = true;
  type Arena = A;
  type State = TlsState;
  type Error = TlsControlError;
  type Owner<'a>
    = ()
  where
    Self: 'a;

  #[inline]
  fn with_access<U>(
    &self,
    free: Option<NonNull<u8>>,
    f: impl FnOnce(&mut Access<'_, Self>) -> U,
  ) -> Result<U, TlsControlError> {
    with_tls_slot(self.slot, |slot| {
      let ptr = slot.ready(free)?;
      // SAFETY: Ready guarantees the unique initialized box remains attached
      // until admission ends. There is no callback between ready() and borrow().
      // FallbackGlobal enters Borrowed before it may call Global. With ReturnError
      // no operation calls Global or user code, as for the direct owners (`Entry`
      // in local.rs), so no second access can begin and none has to be refused.
      let mut access = unsafe { Access::<Self>::borrow(ptr, &slot.state, slot.observers(), ()) };
      Ok(f(&mut access))
    })
    .flatten()
    .map_err(|err| refused(err, free))
  }
}

// SAFETY: `TlsEpochKey` is thread-confined and shares the exact same `TlsSlot` admission,
// retention, and destruction state machine as its primary `TlsKey`.
unsafe impl<A: LocalEpochBackend + 'static> Allocator for TlsEpochKey<A> {
  super::local::allocator_methods!();
}

/// Private capability token gating [`TlsSlotOwner::__rarena_tls_key`] to this module.
#[doc(hidden)]
pub struct TlsKeyToken(());

/// Macro implementation detail binding a generated TLS handle type to its private `TlsKey`.
///
/// # Safety
/// Implementations must deterministically return the unique static [`TlsKey`] bound to `Self`'s
/// own private thread-local slot without side effects, callbacks, or unwinding.
#[doc(hidden)]
pub unsafe trait TlsSlotOwner: Copy + 'static {
  /// Concrete arena backend owned by this thread-local slot.
  type Backend: LocalArenaBackend + 'static;

  /// Returns the private [`TlsKey`] bound to `Self`'s thread-local slot.
  fn __rarena_tls_key(token: TlsKeyToken) -> TlsKey<Self::Backend>;
}

/// Thread-confined, zero-sized epoch view sharing its primary TLS handle's native slot.
///
/// Allocations and cross-view relocations performed through this handle target the arena's epoch
/// engine, while deallocations dispatch uniformly across every engine in the shared arena.
/// `TlsEpochHandle` is `Copy`, `!Send`, `!Sync`, and invariant in the owning handle tag `H`.
pub struct TlsEpochHandle<H> {
  _tag: PhantomData<*mut H>,
}

impl<H> Copy for TlsEpochHandle<H> {}

impl<H> Clone for TlsEpochHandle<H> {
  #[inline]
  fn clone(&self) -> Self {
    *self
  }
}

impl<H> TlsEpochHandle<H> {
  /// Constructs a zero-sized epoch view for macro-generated `.epoch()` methods.
  ///
  /// # Safety
  /// Only the macro-generated `define_tls_arena!` handle type `H` may construct its epoch view,
  /// and `H::Backend` must implement [`LocalEpochBackend`].
  #[doc(hidden)]
  #[inline]
  pub const unsafe fn __new() -> Self {
    Self { _tag: PhantomData }
  }
}

impl<H: TlsSlotOwner> TlsEpochHandle<H>
where
  H::Backend: LocalEpochBackend,
{
  /// Snapshot the calling thread's arena, including any retained frees.
  #[inline]
  pub fn stats(&self) -> Result<ArenaStats, TlsControlError> {
    H::__rarena_tls_key(TlsKeyToken(())).stats()
  }

  /// Drain diagnostic events without changing ownership or lifetime metrics.
  #[inline]
  pub fn take_diagnostics(&self) -> Result<DiagnosticsSnapshot, TlsControlError> {
    H::__rarena_tls_key(TlsKeyToken(())).take_diagnostics()
  }

  /// Drain caches across all engines and optionally release free physical pages.
  #[inline]
  pub fn purge(&self, mode: PurgeMode) -> Result<PurgeReport, TlsControlError> {
    H::__rarena_tls_key(TlsKeyToken(())).purge(mode)
  }

  /// Seal the current epoch without invalidating live blocks.
  #[inline]
  pub fn advance_epoch(&self) -> Result<(), TlsControlError> {
    H::__rarena_tls_key(TlsKeyToken(())).advance_epoch()
  }

  /// Recycle idle chunks in this thread's epoch engine.
  #[inline]
  pub fn reset_idle(&self) -> Result<(), TlsControlError> {
    H::__rarena_tls_key(TlsKeyToken(())).reset_idle()
  }

  /// Reset all epoch chunks if no epoch allocations remain live.
  #[inline]
  pub fn try_reset_all(&self) -> Result<(), TlsResetError> {
    H::__rarena_tls_key(TlsKeyToken(())).try_reset_all()
  }
}

// SAFETY: `TlsSlotOwner`'s safety contract guarantees `H::__rarena_tls_key` deterministically
// returns the unique thread-confined `TlsKey` for `H`'s single `TlsSlot` without side effects or
// unwinding, sharing its admission guard, retention counters, and destruction protocol.
unsafe impl<H: TlsSlotOwner> Allocator for TlsEpochHandle<H>
where
  H::Backend: LocalEpochBackend,
{
  #[inline]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    Allocator::allocate(&H::__rarena_tls_key(TlsKeyToken(())).epoch_key(), layout)
  }

  #[inline]
  fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    Allocator::allocate_zeroed(&H::__rarena_tls_key(TlsKeyToken(())).epoch_key(), layout)
  }

  #[inline]
  unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to the shared slot's epoch view.
    unsafe {
      Allocator::deallocate(
        &H::__rarena_tls_key(TlsKeyToken(())).epoch_key(),
        ptr,
        layout,
      )
    }
  }

  #[inline]
  unsafe fn grow(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: the caller guarantees the grow contract.
    unsafe {
      Allocator::grow(
        &H::__rarena_tls_key(TlsKeyToken(())).epoch_key(),
        ptr,
        old,
        new,
      )
    }
  }

  #[inline]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: the caller guarantees the grow_zeroed contract.
    unsafe {
      Allocator::grow_zeroed(
        &H::__rarena_tls_key(TlsKeyToken(())).epoch_key(),
        ptr,
        old,
        new,
      )
    }
  }

  #[inline]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: the caller guarantees the shrink contract.
    unsafe {
      Allocator::shrink(
        &H::__rarena_tls_key(TlsKeyToken(())).epoch_key(),
        ptr,
        old,
        new,
      )
    }
  }
}

#[doc(hidden)]
pub use std::thread_local as __thread_local;

/// Define a thread-confined, zero-sized allocator handle with its own native TLS slot.
///
/// Call the handle type's `init` before allocating on each thread. Clones share
/// the same allocator on that thread. A successful explicit destruction permits
/// reinitialization.
///
/// # When the thread ends
///
/// Each handle's arena is released with its thread, if none of its blocks is alive.
/// **An arena with a live block is leaked,** because somebody may still read the
/// block. Thread-locals are dropped in the reverse order of their first use, so a
/// `thread_local!` that keeps such a block must be used for the first time after the
/// handle's `init`. Once the first arena of a thread is gone, `init` returns
/// `ThreadTeardown`, and handles whose slot is gone refuse to allocate.
///
/// The declaration accepts only doc comments or `#[doc = ...]` on the handle and
/// `#[cfg(...)]`, `#[allow(...)]`, and `#[expect(...)]` on the handle and all its
/// implementations. Each of the latter attributes takes one meta item.
///
/// ```
/// use core::alloc::{Allocator, Layout};
/// use rarena_allocator::mem::{
///   BackingKind, EpochOptions, LocalEpochInner, MemoryOptions, Options,
///   tls::define_tls_arena,
/// };
///
/// define_tls_arena!(struct Scratch: LocalEpochInner<'static>;);
/// let opts = Options::new()
///   .with_memory(
///     MemoryOptions::new()
///       .with_backing(BackingKind::AlignedHeap)
///       .with_virtual_capacity(256 * 1024),
///   )
///   .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
/// Scratch::init(opts)?;
/// let arena = Scratch::new();
/// let layout = Layout::new::<u64>();
/// let block = arena.allocate(layout)?;
/// // SAFETY: block is still live and layout is the one used to allocate it.
/// unsafe { arena.deallocate(block.cast(), layout) };
/// Scratch::try_destroy()?;
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[macro_export]
macro_rules! define_tls_arena {
  ($(#[$($attr:tt)*])* $vis:vis struct $name:ident : $backend:ty;) => {
    $crate::define_tls_arena! {
      @parse [] [] [] [] $(#[$($attr)*])* $vis struct $name: $backend;
    }
  };

  // Callers can invoke these arms directly. Collect only typed arguments and
  // reconstruct each attribute so a cfg can never gate just the handle.
  (@parse
    [$($docs:expr,)*] [$($cfgs:meta,)*] [$($allows:meta,)*] [$($expects:meta,)*]
    #[doc = $doc:expr] $($rest:tt)*
  ) => {
    $crate::define_tls_arena! {
      @parse [$($docs,)* $doc,] [$($cfgs,)*] [$($allows,)*] [$($expects,)*] $($rest)*
    }
  };
  (@parse
    [$($docs:expr,)*] [$($cfgs:meta,)*] [$($allows:meta,)*] [$($expects:meta,)*]
    #[cfg($cfg:meta)] $($rest:tt)*
  ) => {
    $crate::define_tls_arena! {
      @parse [$($docs,)*] [$($cfgs,)* $cfg,] [$($allows,)*] [$($expects,)*] $($rest)*
    }
  };
  (@parse
    [$($docs:expr,)*] [$($cfgs:meta,)*] [$($allows:meta,)*] [$($expects:meta,)*]
    #[allow($allow:meta)] $($rest:tt)*
  ) => {
    $crate::define_tls_arena! {
      @parse [$($docs,)*] [$($cfgs,)*] [$($allows,)* $allow,] [$($expects,)*] $($rest)*
    }
  };
  (@parse
    [$($docs:expr,)*] [$($cfgs:meta,)*] [$($allows:meta,)*] [$($expects:meta,)*]
    #[expect($expect:meta)] $($rest:tt)*
  ) => {
    $crate::define_tls_arena! {
      @parse [$($docs,)*] [$($cfgs,)*] [$($allows,)*] [$($expects,)* $expect,] $($rest)*
    }
  };
  (@parse
    [$($docs:expr,)*] [$($cfgs:meta,)*] [$($allows:meta,)*] [$($expects:meta,)*]
    #[$($unsupported:tt)*] $($rest:tt)*
  ) => {
    ::core::compile_error!("define_tls_arena! accepts only #[doc = ...], #[cfg(...)], #[allow(...)], and #[expect(...)]");
  };
  (@parse
    [$($doc:expr,)*] [$($cfg:meta,)*] [$($allow:meta,)*] [$($expect:meta,)*]
    $vis:vis struct $name:ident : $backend:ty;
  ) => {
    $(#[cfg($cfg)])*
    $(#[allow($allow)])*
    $(#[expect($expect)])*
    /// A handle to this thread's arena slot.
    $(#[doc = $doc])*
    $vis struct $name {
      // The handle type itself is the unique invariant tag of its slot.
      _tag: ::core::marker::PhantomData<*mut Self>,
    }

    $(#[cfg($cfg)])*
    $(#[allow($allow)])*
    $(#[expect($expect)])*
    impl ::core::clone::Clone for $name {
      #[inline]
      fn clone(&self) -> Self {
        *self
      }
    }

    $(#[cfg($cfg)])*
    $(#[allow($allow)])*
    $(#[expect($expect)])*
    impl ::core::marker::Copy for $name {}

    $(#[cfg($cfg)])*
    $(#[allow($allow)])*
    $(#[expect($expect)])*
    impl ::core::default::Default for $name {
      #[inline]
      fn default() -> Self {
        Self::new()
      }
    }

    $(#[cfg($cfg)])*
    $(#[allow($allow)])*
    $(#[expect($expect)])*
    // SAFETY: Each expansion binds `$name` deterministically to its own private static slot
    // without side effects, callbacks, or unwinding.
    unsafe impl $crate::mem::tls::TlsSlotOwner for $name {
      type Backend = $backend;

      #[inline]
      fn __rarena_tls_key(
        _: $crate::mem::tls::TlsKeyToken,
      ) -> $crate::mem::tls::TlsKey<$backend> {
        Self::__rarena_key()
      }
    }

    $(#[cfg($cfg)])*
    $(#[allow($allow)])*
    $(#[expect($expect)])*
    impl $name {
      /// Construct a handle without touching TLS or initializing any backing.
      pub const fn new() -> Self {
        Self { _tag: ::core::marker::PhantomData }
      }

      /// Return the thread-confined epoch view sharing this handle's TLS slot (epoch backends only).
      #[inline]
      pub const fn epoch<__RarenaEpoch>(&self) -> $crate::mem::tls::TlsEpochHandle<Self>
      where
        __RarenaEpoch: $crate::mem::LocalEpochBackend + 'static,
        $crate::mem::tls::TlsKey<$backend>: ::core::borrow::Borrow<$crate::mem::tls::TlsKey<__RarenaEpoch>>,
      {
        let _ = self;
        // SAFETY: `Self` is this macro-generated handle and the `Borrow` bound enforces an epoch backend.
        unsafe { $crate::mem::tls::TlsEpochHandle::__new() }
      }

      #[inline]
      fn __rarena_key() -> $crate::mem::tls::TlsKey<$backend> {
        $crate::mem::tls::__thread_local! {
          static SLOT: $crate::mem::tls::TlsSlot<$backend> =
            const { $crate::mem::tls::TlsSlot::new() };
        }
        // SAFETY: each expansion defines its own private, const-initialized slot.
        unsafe { $crate::mem::tls::TlsKey::new(&SLOT) }
      }

      /// Initialize the calling thread's slot with an owned backing.
      pub fn init(opts: $crate::mem::Options) -> ::core::result::Result<(), $crate::mem::InitError> {
        Self::__rarena_key().init(opts)
      }

      /// Destroy this thread's arena only if no live or retained allocations remain.
      pub fn try_destroy() -> ::core::result::Result<(), $crate::mem::DestroyError> {
        Self::__rarena_key().try_destroy()
      }

      /// Snapshot this thread's arena, including any retained frees.
      pub fn stats() -> ::core::result::Result<$crate::mem::ArenaStats, $crate::mem::TlsControlError> {
        Self::__rarena_key().stats()
      }

      /// Drain diagnostic events without changing ownership or lifetime metrics.
      pub fn take_diagnostics() -> ::core::result::Result<$crate::mem::DiagnosticsSnapshot, $crate::mem::TlsControlError> {
        Self::__rarena_key().take_diagnostics()
      }

      /// Drain caches and optionally release pages. Standalone TLSF returns an empty report.
      pub fn purge(mode: $crate::mem::PurgeMode) -> ::core::result::Result<$crate::mem::PurgeReport, $crate::mem::TlsControlError> {
        Self::__rarena_key().purge(mode)
      }

      // A concrete `$backend: LocalEpochBackend` would reject a TLSF handle
      // at declaration time. The identity Borrow<T> for T infers the backend
      // at each call and defers the capability check until then. Downstream
      // crates cannot implement Borrow between two of our TlsKey types.
      /// Seal the current epoch without invalidating live blocks (epoch backends only).
      pub fn advance_epoch<__RarenaEpoch>() -> ::core::result::Result<(), $crate::mem::TlsControlError>
      where
        __RarenaEpoch: $crate::mem::LocalEpochBackend + 'static,
        $crate::mem::tls::TlsKey<$backend>: ::core::borrow::Borrow<$crate::mem::tls::TlsKey<__RarenaEpoch>>,
      {
        ::core::borrow::Borrow::<$crate::mem::tls::TlsKey<__RarenaEpoch>>::borrow(&Self::__rarena_key()).advance_epoch()
      }

      /// Recycle idle chunks in this thread's epoch engine (epoch backends only).
      pub fn reset_idle<__RarenaEpoch>() -> ::core::result::Result<(), $crate::mem::TlsControlError>
      where
        __RarenaEpoch: $crate::mem::LocalEpochBackend + 'static,
        $crate::mem::tls::TlsKey<$backend>: ::core::borrow::Borrow<$crate::mem::tls::TlsKey<__RarenaEpoch>>,
      {
        ::core::borrow::Borrow::<$crate::mem::tls::TlsKey<__RarenaEpoch>>::borrow(&Self::__rarena_key()).reset_idle()
      }

      /// Reset all epoch chunks if none are live (epoch backends only).
      pub fn try_reset_all<__RarenaEpoch>() -> ::core::result::Result<(), $crate::mem::TlsResetError>
      where
        __RarenaEpoch: $crate::mem::LocalEpochBackend + 'static,
        $crate::mem::tls::TlsKey<$backend>: ::core::borrow::Borrow<$crate::mem::tls::TlsKey<__RarenaEpoch>>,
      {
        ::core::borrow::Borrow::<$crate::mem::tls::TlsKey<__RarenaEpoch>>::borrow(&Self::__rarena_key()).try_reset_all()
      }

      /// Update the per-class slab empty-page cache limit and trim excess pages (slab backends only).
      pub fn set_slab_empty_page_cache_limit<__RarenaSlab>(limit: usize) -> ::core::result::Result<(), $crate::mem::TlsControlError>
      where
        __RarenaSlab: $crate::mem::LocalSlabBackend + 'static,
        $crate::mem::tls::TlsKey<$backend>: ::core::borrow::Borrow<$crate::mem::tls::TlsKey<__RarenaSlab>>,
      {
        ::core::borrow::Borrow::<$crate::mem::tls::TlsKey<__RarenaSlab>>::borrow(&Self::__rarena_key()).set_slab_empty_page_cache_limit(limit)
      }

      /// Update the composite TLSF empty-span cache limit and trim excess spans (composite TLSF backends only).
      pub fn set_tlsf_empty_span_cache_limit<__RarenaTlsf>(limit: usize) -> ::core::result::Result<(), $crate::mem::TlsControlError>
      where
        __RarenaTlsf: $crate::mem::LocalTlsfCompositeBackend + 'static,
        $crate::mem::tls::TlsKey<$backend>: ::core::borrow::Borrow<$crate::mem::tls::TlsKey<__RarenaTlsf>>,
      {
        ::core::borrow::Borrow::<$crate::mem::tls::TlsKey<__RarenaTlsf>>::borrow(&Self::__rarena_key()).set_tlsf_empty_span_cache_limit(limit)
      }
    }

    // SAFETY: each handle is bound to the same unique thread-local allocator
    // and shares its admission, retention, and destruction protocol.
    $(#[cfg($cfg)])*
    $(#[allow($allow)])*
    $(#[expect($expect)])*
    unsafe impl ::core::alloc::Allocator for $name {
      #[inline]
      fn allocate(&self, layout: ::core::alloc::Layout) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        ::core::alloc::Allocator::allocate(&Self::__rarena_key(), layout)
      }

      #[inline]
      fn allocate_zeroed(&self, layout: ::core::alloc::Layout) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        ::core::alloc::Allocator::allocate_zeroed(&Self::__rarena_key(), layout)
      }

      #[inline]
      unsafe fn deallocate(&self, ptr: ::core::ptr::NonNull<u8>, layout: ::core::alloc::Layout) {
        // SAFETY: forwarded unchanged to the handle's own slot.
        unsafe { ::core::alloc::Allocator::deallocate(&Self::__rarena_key(), ptr, layout) }
      }

      #[inline]
      unsafe fn grow(&self, ptr: ::core::ptr::NonNull<u8>, old: ::core::alloc::Layout, new: ::core::alloc::Layout) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        // SAFETY: the caller guarantees the grow contract.
        unsafe { ::core::alloc::Allocator::grow(&Self::__rarena_key(), ptr, old, new) }
      }

      #[inline]
      unsafe fn grow_zeroed(&self, ptr: ::core::ptr::NonNull<u8>, old: ::core::alloc::Layout, new: ::core::alloc::Layout) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        // SAFETY: the caller guarantees the grow_zeroed contract.
        unsafe { ::core::alloc::Allocator::grow_zeroed(&Self::__rarena_key(), ptr, old, new) }
      }

      #[inline]
      unsafe fn shrink(&self, ptr: ::core::ptr::NonNull<u8>, old: ::core::alloc::Layout, new: ::core::alloc::Layout) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        // SAFETY: the caller guarantees the shrink contract.
        unsafe { ::core::alloc::Allocator::shrink(&Self::__rarena_key(), ptr, old, new) }
      }
    }
  };
}

pub use crate::define_tls_arena;

#[cfg(test)]
#[test]
fn tlsf_slot_keeps_live_blocks_and_epoch_methods_infer_their_backend() {
  use super::{
    BackingKind, EpochOptions, LocalEpochInner, LocalSlabInner, LocalTlsfInner, MemoryOptions,
  };

  define_tls_arena!(
    #[allow(dead_code)]
    struct TlsfSlot: LocalTlsfInner<'static>;
  );
  define_tls_arena!(
    #[allow(dead_code)]
    struct EpochSlot: LocalEpochInner<'static, 12>;
  );
  define_tls_arena!(
    #[allow(dead_code)]
    struct SlabSlot: LocalSlabInner<'static>;
  );
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096));
  TlsfSlot::init(opts).unwrap();
  let handle = TlsfSlot::new();
  let layout = Layout::new::<u8>();
  let block = handle.allocate_zeroed(layout).unwrap();
  assert_eq!(
    TlsfSlot::try_destroy(),
    Err(DestroyError::Busy { live_allocs: 1 })
  );
  let stats = TlsfSlot::stats().unwrap();
  assert_eq!(stats.region_live_allocs, 1);
  assert!(stats.tlsf.is_some() && stats.epoch.is_none());
  assert_eq!(
    TlsfSlot::purge(PurgeMode::ToPool),
    Ok(PurgeReport::default())
  );
  assert_eq!(TlsfSlot::take_diagnostics().unwrap().purge_calls, 1);
  // SAFETY: the refused destruction and no-op purge preserve this whole
  // zeroed block, which is still live with its original layout.
  unsafe {
    let last = block.cast::<u8>().byte_add(block.len() - 1);
    assert_eq!(last.as_ptr().read(), 0);
    handle.deallocate(block.cast(), layout);
  }
  TlsfSlot::try_destroy().unwrap();

  EpochSlot::init(opts).unwrap();
  EpochSlot::advance_epoch().unwrap();
  EpochSlot::reset_idle().unwrap();
  EpochSlot::try_reset_all().unwrap();
  EpochSlot::try_destroy().unwrap();

  let slab_opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(256 * 1024),
  );
  SlabSlot::init(slab_opts).unwrap();
  let slab = SlabSlot::new();
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let p = slab.allocate(l64).unwrap();
  assert_eq!(
    SlabSlot::try_destroy(),
    Err(DestroyError::Busy { live_allocs: 1 })
  );
  assert!(SlabSlot::stats().unwrap().slab().is_some());
  // SAFETY: `p` is live with `l64`.
  unsafe { slab.deallocate(p.cast(), l64) };
  SlabSlot::set_slab_empty_page_cache_limit(0).unwrap();
  assert_eq!(
    SlabSlot::stats()
      .unwrap()
      .slab()
      .unwrap()
      .empty_cached_pages(),
    0
  );
  SlabSlot::try_destroy().unwrap();

  use super::{LocalHybridInner, TlsfOptions};
  define_tls_arena!(
    #[allow(dead_code)]
    struct HybridSlot: LocalHybridInner<'static>;
  );
  let hybrid_opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(2 * 1024 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(256 * 1024)
        .with_huge_direct_threshold(512 * 1024),
    );
  HybridSlot::init(hybrid_opts).unwrap();
  let primary = HybridSlot::new();
  let epoch_view = primary.epoch();
  assert_eq!(core::mem::size_of_val(&epoch_view), 0);
  let p_slab = primary.allocate(l64).unwrap();
  let p_epoch = epoch_view.allocate(l64).unwrap();
  assert_eq!(
    HybridSlot::stats()
      .unwrap()
      .epoch()
      .unwrap()
      .epoch_region_live_allocs(),
    1
  );
  assert_eq!(HybridSlot::stats().unwrap().region_live_allocs(), 2);
  // SAFETY: Both allocations are live with `l64` and share the same arena domain.
  unsafe {
    epoch_view.deallocate(p_slab.cast(), l64);
    primary.deallocate(p_epoch.cast(), l64);
  }
  HybridSlot::set_slab_empty_page_cache_limit(0).unwrap();
  HybridSlot::set_tlsf_empty_span_cache_limit(0).unwrap();
  epoch_view.advance_epoch().unwrap();
  epoch_view.reset_idle().unwrap();
  epoch_view.try_reset_all().unwrap();
  HybridSlot::try_destroy().unwrap();
}
