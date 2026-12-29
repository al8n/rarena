//! The arena that threads share: its interface, its shards, and the passes over them.

mod engine;
mod lock;
mod pool;
mod shards;

use core::{
  alloc::{AllocError, Allocator, Layout},
  marker::PhantomData,
  mem::{MaybeUninit, align_of, size_of},
  ops::Range,
  panic::{RefUnwindSafe, UnwindSafe},
  ptr::{self, NonNull},
};
use std::alloc::Global;

use super::{
  config::{Config, assert_config},
  engine::{
    Engine, Epoch, EpochOf, HasEpoch, HasSlab, HasTlsf, Hybrid, Slab, SlabEpoch, SlabOf, SlabTlsf,
    SpansOf, Tlsf, TlsfEpoch,
  },
  epoch::shorten_in_chunk,
  error::{Busy, InitError, OsError},
  footprint::Footprint,
  granule::is_found_at_once,
  local::Resize,
  math::{bytes_to_granules_ceil, checked_align_up, granule_size, granules_to_bytes},
  options::{Metrics, Options, PurgeMode},
  region::Region,
  scrub::{resize_global, scrub},
  sealed,
  stats::{
    ArenaStats, DiagnosticsSnapshot, EpochStats, MetricsSnapshot, MetricsTracker, PoolStats,
    PurgeReport, SlabStats, SyncStats, TlsfStats,
  },
  view::{EpochAccess, EpochView, allocator_methods},
};
use engine::Shard;
use lock::{CachePad128, SyncLock};
use pool::{
  AtomicBool, AtomicPageMapEntry, AtomicPtr, AtomicU64, AtomicUsize, Ordering, SyncDescriptorPool,
  SyncMetadataLayout, SyncPageOwner, fence, lookup_dir_slot,
};
use shards::{Place, PoolState, ShardAllocErr, SyncChunkMeta, chunk_remote_frees};

pub(super) use self::{
  engine::ShardEngine,
  shards::{SyncEpochShard, SyncSlabShard, SyncTlsfShard},
};

// The blocks that other threads have freed are named by their offsets. Every live allocation lies at
// an offset >= metadata_bytes >= 4096 that is a multiple of a word, which leaves 0 and bit 0.
const REMOTE_NONE: usize = 0;
const REMOTE_REALLOC_FLAG: usize = 1usize;

// 64-bit ShardPresenceWord encoding: [wrap_epoch: 42b | pagemap_gen: 19b | state: 3b].
const SHARD_STATE_FREE: u64 = 0;
const SHARD_STATE_ACTIVE: u64 = 1;
const SHARD_STATE_ABANDONED: u64 = 2;
const SHARD_STATE_REAPING: u64 = 3;
const SHARD_STATE_EXHAUSTED: u64 = 5;
const SHARD_STATE_MASK: u64 = 0b111;
const PAGEMAP_GEN_SHIFT: u32 = 3;
const PAGEMAP_GEN_MASK: u64 = (1u64 << 19) - 1;
const WRAP_EPOCH_SHIFT: u32 = 22;
const PROD_GEN_MAX: u32 = (1u32 << 19) - 1;
const PROD_WRAP_EPOCH_MAX: u64 = (1u64 << 42) - 1;

#[inline]
const fn pack_presence_word(state: u64, pagemap_gen: u32, wrap_epoch: u64) -> u64 {
  (wrap_epoch << WRAP_EPOCH_SHIFT)
    | (((pagemap_gen as u64) & PAGEMAP_GEN_MASK) << PAGEMAP_GEN_SHIFT)
    | (state & SHARD_STATE_MASK)
}

#[inline]
const fn unpack_presence_state(word: u64) -> u64 {
  word & SHARD_STATE_MASK
}

#[inline]
const fn unpack_presence_gen(word: u64) -> u32 {
  ((word >> PAGEMAP_GEN_SHIFT) & PAGEMAP_GEN_MASK) as u32
}

#[inline]
const fn unpack_presence_wrap_epoch(word: u64) -> u64 {
  word >> WRAP_EPOCH_SHIFT
}

#[inline]
fn alloc_raw(layout: Layout) -> Option<NonNull<u8>> {
  #[cfg(all(loom, test))]
  {
    // SAFETY: Caller passes a valid non-zero layout.
    NonNull::new(unsafe { loom::alloc::alloc(layout) })
  }
  #[cfg(not(all(loom, test)))]
  {
    Global.allocate(layout).ok().map(NonNull::cast)
  }
}

/// # Safety
/// `ptr` must have been allocated by [`alloc_raw`] with the exact same `layout`.
#[inline]
unsafe fn dealloc_raw(ptr: NonNull<u8>, layout: Layout) {
  #[cfg(all(loom, test))]
  {
    // SAFETY: Matches `loom::alloc::alloc(layout)`.
    unsafe { loom::alloc::dealloc(ptr.as_ptr(), layout) };
  }
  #[cfg(not(all(loom, test)))]
  {
    // SAFETY: Matches `Global.allocate(layout)`.
    unsafe { Global.deallocate(ptr, layout) };
  }
}

#[cfg(not(all(loom, test)))]
static NEXT_ARENA_ID: AtomicU64 = AtomicU64::new(1);

#[cfg(all(loom, test))]
loom::lazy_static! {
  static ref NEXT_ARENA_ID: AtomicU64 = AtomicU64::new(1);
}

fn alloc_arena_id_from(counter: &AtomicU64) -> Result<u64, InitError> {
  let mut cur = counter.load(Ordering::Relaxed);
  loop {
    if cur == u64::MAX {
      return Err(InitError::AllocationFailed(OsError::UNKNOWN));
    }
    match counter.compare_exchange_weak(cur, cur + 1, Ordering::Relaxed, Ordering::Relaxed) {
      Ok(id) => return Ok(id),
      Err(actual) => cur = actual,
    }
  }
}

#[inline]
fn alloc_arena_id() -> Result<u64, InitError> {
  alloc_arena_id_from(&NEXT_ARENA_ID)
}

/// Fallibly-allocated `'static` refcounted shard-presence block.
///
/// Header occupies the first 128-byte cache line, followed immediately at byte offset `128` by
/// `[CachePad128<AtomicU64>; max_shards]`. Contains zero references or pointers into `SyncCell`
/// or `Region`, so thread-local caches may retain a `PresenceRef` safely past arena drop.
#[repr(C, align(128))]
struct ShardPresenceHeader {
  arena_alive: AtomicBool,
  ref_count: AtomicUsize,
  /// How many times a thread has given its shard up.
  given_up: AtomicUsize,
  max_shards: u16,
  layout_size: usize,
  #[cfg(test)]
  gen_max: u32,
  #[cfg(test)]
  wrap_epoch_max: u64,
}

const _: () = {
  assert!(size_of::<ShardPresenceHeader>() == 128 && align_of::<ShardPresenceHeader>() == 128);
  assert!(
    size_of::<CachePad128<AtomicU64>>() == 128 && align_of::<CachePad128<AtomicU64>>() == 128
  );
};

struct PresenceRef {
  ptr: NonNull<ShardPresenceHeader>,
}

// SAFETY: All fields inside `ShardPresenceHeader` and trailing states are atomics or immutable.
unsafe impl Send for PresenceRef {}
// SAFETY: All fields inside `ShardPresenceHeader` and trailing states are atomics or immutable.
unsafe impl Sync for PresenceRef {}

impl PresenceRef {
  /// One line of the header, and one for the state of each shard.
  fn layout(max_shards: u16) -> Result<Layout, InitError> {
    (usize::from(max_shards) + 1)
      .checked_mul(128)
      .and_then(|size| Layout::from_size_align(size, 128).ok())
      .ok_or(InitError::AllocationFailed(OsError::UNKNOWN))
  }

  fn try_new(max_shards: u16) -> Result<Self, InitError> {
    let count = max_shards as usize;
    let layout = Self::layout(max_shards)?;
    let total_size = layout.size();
    let raw = alloc_raw(layout).ok_or(InitError::AllocationFailed(OsError::UNKNOWN))?;
    let header_ptr = raw.cast::<ShardPresenceHeader>();
    // SAFETY: `raw` is freshly allocated with 128-byte alignment and `total_size` bytes.
    unsafe {
      ptr::write(
        header_ptr.as_ptr(),
        ShardPresenceHeader {
          arena_alive: AtomicBool::new(true),
          ref_count: AtomicUsize::new(1),
          given_up: AtomicUsize::new(0),
          max_shards,
          layout_size: total_size,
          #[cfg(test)]
          gen_max: PROD_GEN_MAX,
          #[cfg(test)]
          wrap_epoch_max: PROD_WRAP_EPOCH_MAX,
        },
      );
      let init_word = pack_presence_word(SHARD_STATE_FREE, 1, 0);
      for i in 0..count {
        let slot = raw.byte_add(128 + i * 128).cast::<CachePad128<AtomicU64>>();
        ptr::write(slot.as_ptr(), CachePad128::new(AtomicU64::new(init_word)));
      }
    }
    Ok(Self { ptr: header_ptr })
  }

  #[inline]
  fn header(&self) -> &ShardPresenceHeader {
    // SAFETY: `self` holds a live reference count keeping the header initialized and valid.
    unsafe { self.ptr.as_ref() }
  }

  #[inline]
  fn state(&self, shard_idx: u16) -> Option<&AtomicU64> {
    let header = self.header();
    if shard_idx >= header.max_shards {
      return None;
    }
    // SAFETY: `shard_idx < max_shards` indexes an initialized trailing `CachePad128<AtomicU64>`.
    let slot = unsafe {
      self
        .ptr
        .cast::<u8>()
        .byte_add(128 + (shard_idx as usize) * 128)
        .cast::<CachePad128<AtomicU64>>()
        .as_ref()
    };
    Some(&slot.0)
  }

  #[inline]
  fn next_free_or_exhausted(&self, pagemap_gen: u32, wrap_epoch: u64) -> u64 {
    #[cfg(test)]
    let (gen_max, wrap_max) = (self.header().gen_max, self.header().wrap_epoch_max);
    #[cfg(not(test))]
    let (gen_max, wrap_max) = (PROD_GEN_MAX, PROD_WRAP_EPOCH_MAX);

    if pagemap_gen < gen_max {
      pack_presence_word(SHARD_STATE_FREE, pagemap_gen + 1, wrap_epoch)
    } else if wrap_epoch < wrap_max {
      pack_presence_word(SHARD_STATE_FREE, 1, wrap_epoch + 1)
    } else {
      pack_presence_word(SHARD_STATE_EXHAUSTED, gen_max, wrap_max)
    }
  }

  #[cfg(test)]
  fn set_wrap_limits_for_test(&self, gen_max: u32, wrap_epoch_max: u64) {
    // SAFETY: Invoked exclusively during single-thread test setup before spawning threads.
    unsafe {
      let ptr = self.ptr.as_ptr();
      (&raw mut (*ptr).gen_max).write(gen_max);
      (&raw mut (*ptr).wrap_epoch_max).write(wrap_epoch_max);
    }
  }
}

impl Drop for PresenceRef {
  fn drop(&mut self) {
    let prev = self.header().ref_count.fetch_sub(1, Ordering::AcqRel);
    if prev == 1 {
      let max_shards = self.header().max_shards as usize;
      let layout_size = self.header().layout_size;
      let base = self.ptr.cast::<u8>();
      // SAFETY: `prev == 1` with `AcqRel` establishes happens-before from every prior handle;
      // this is the final owner of the `ShardPresenceBlock`.
      unsafe {
        for i in 0..max_shards {
          ptr::drop_in_place(
            base
              .byte_add(128 + i * 128)
              .cast::<CachePad128<AtomicU64>>()
              .as_ptr(),
          );
        }
        ptr::drop_in_place(self.ptr.as_ptr());
        if let Ok(layout) = Layout::from_size_align(layout_size, 128) {
          dealloc_raw(base, layout);
        }
      }
    }
  }
}

// Native-TLS shard cache is compiled ONLY on verified `target_thread_local` targets (plus Loom).
// Non-native-TLS `std` targets and `no_std + alloc` targets route directly to `OVERFLOW_SHARD`
// without allocating OS TLS keys or risking multi-pass pthread teardown reinitialization.
// BEGIN_SYNC_TLS_TARGET_CFG
#[cfg(all(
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
      target_os = "linux",
      target_pointer_width = "32",
      any(target_env = "gnu", target_env = "musl"),
      target_arch = "x86"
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
// END_SYNC_TLS_TARGET_CFG
mod tls_binding {
  use core::{cell::Cell, ptr::NonNull};

  use super::{
    AtomicU64, Ordering, PresenceRef, SHARD_STATE_ABANDONED, SHARD_STATE_ACTIVE, SHARD_STATE_FREE,
    ShardPresenceHeader, pack_presence_word, unpack_presence_gen, unpack_presence_state,
    unpack_presence_wrap_epoch,
  };

  const TLS_CACHE_SLOTS: usize = 8;

  struct TlsShardSlot {
    arena_id: Cell<u64>,
    shard_idx: Cell<u16>,
    pagemap_gen: Cell<u32>,
    wrap_epoch: Cell<u64>,
    last_use: Cell<u32>,
    /// `None` if the slot is empty, or if the thread has found no shard in this arena.
    presence: Cell<Option<NonNull<ShardPresenceHeader>>>,
  }

  impl TlsShardSlot {
    const fn empty() -> Self {
      Self {
        arena_id: Cell::new(0),
        shard_idx: Cell::new(0),
        pagemap_gen: Cell::new(0),
        wrap_epoch: Cell::new(0),
        last_use: Cell::new(0),
        presence: Cell::new(None),
      }
    }
  }

  struct TlsShardCache {
    clock: Cell<u32>,
    slots: [TlsShardSlot; TLS_CACHE_SLOTS],
  }

  impl TlsShardCache {
    const fn new() -> Self {
      Self {
        clock: Cell::new(0),
        slots: [const { TlsShardSlot::empty() }; TLS_CACHE_SLOTS],
      }
    }

    /// A slot that can be overwritten without giving a shard up: an empty one, or one that only
    /// remembers the overflow shard.
    #[inline]
    fn vacant(&self) -> Option<&TlsShardSlot> {
      let empty = self.slots.iter().find(|slot| slot.arena_id.get() == 0);
      empty.or_else(|| self.slots.iter().find(|slot| slot.presence.get().is_none()))
    }
  }

  #[inline]
  fn abandon_slot(ptr: NonNull<ShardPresenceHeader>, shard_idx: u16, pagemap_gen: u32, wrap: u64) {
    let pref = PresenceRef { ptr };
    if pref.header().arena_alive.load(Ordering::Acquire)
      && let Some(state_word) = pref.state(shard_idx)
    {
      let cur = pack_presence_word(SHARD_STATE_ACTIVE, pagemap_gen, wrap);
      let next = pack_presence_word(SHARD_STATE_ABANDONED, pagemap_gen, wrap);
      let _ = state_word.compare_exchange(cur, next, Ordering::Release, Ordering::Relaxed);
      // Whoever sees this count finds the shard abandoned.
      pref.header().given_up.fetch_add(1, Ordering::Release);
    }
    drop(pref);
  }

  /// The binding for the arena that the thread used last.
  #[derive(Clone, Copy)]
  struct FastTlsHint {
    arena_id: u64,
    shard_idx: u16,
    pagemap_gen: u32,
  }

  impl FastTlsHint {
    const EMPTY: Self = Self {
      arena_id: 0,
      shard_idx: 0,
      pagemap_gen: 0,
    };
  }

  impl Drop for TlsShardCache {
    fn drop(&mut self) {
      let _ = SYNC_FAST_HINT.try_with(|hint| hint.set(FastTlsHint::EMPTY));
      let _ = SYNC_TEARDOWN_TERMINATED.try_with(|flag| flag.set(true));
      for slot in &self.slots {
        // Move evicted metadata onto the stack before releasing the `PresenceRef` so reentrant
        // deallocator hooks never observe half-updated TLS slot fields.
        let old_ptr = slot.presence.replace(None);
        let old_shard = slot.shard_idx.get();
        let old_gen = slot.pagemap_gen.get();
        let old_wrap = slot.wrap_epoch.get();
        slot.arena_id.set(0);
        if let Some(ptr) = old_ptr {
          abandon_slot(ptr, old_shard, old_gen, old_wrap);
        }
      }
    }
  }

  #[cfg(not(all(loom, test)))]
  std::thread_local! {
    static SYNC_TEARDOWN_TERMINATED: Cell<bool> = const { Cell::new(false) };
    static SYNC_FAST_HINT: Cell<FastTlsHint> = const { Cell::new(FastTlsHint::EMPTY) };
    static SYNC_TLS_CACHE: TlsShardCache = const { TlsShardCache::new() };
  }

  #[cfg(all(loom, test))]
  loom::thread_local! {
    static SYNC_TEARDOWN_TERMINATED: Cell<bool> = Cell::new(false);
    static SYNC_FAST_HINT: Cell<FastTlsHint> = Cell::new(FastTlsHint::EMPTY);
    static SYNC_TLS_CACHE: TlsShardCache = TlsShardCache::new();
  }

  /// Explicitly runs TLS cache teardown on the current Loom thread before `thread::join`.
  ///
  /// Loom runs `loom::thread_local!` destructors at model end rather than on individual thread
  /// exit, so models testing thread-exit abandonment invoke this right before returning.
  #[cfg(all(loom, test))]
  pub(super) fn flush_current_thread_for_loom() {
    let _ = SYNC_FAST_HINT.try_with(|hint| hint.set(FastTlsHint::EMPTY));
    let _ = SYNC_TEARDOWN_TERMINATED.try_with(|flag| flag.set(true));
    let _ = SYNC_TLS_CACHE.try_with(|cache| {
      for slot in &cache.slots {
        let old_ptr = slot.presence.replace(None);
        let old_shard = slot.shard_idx.get();
        let old_gen = slot.pagemap_gen.get();
        let old_wrap = slot.wrap_epoch.get();
        slot.arena_id.set(0);
        if let Some(ptr) = old_ptr {
          abandon_slot(ptr, old_shard, old_gen, old_wrap);
        }
      }
    });
  }

  #[inline]
  fn is_terminated() -> bool {
    !matches!(SYNC_TEARDOWN_TERMINATED.try_with(Cell::get), Ok(false))
  }

  // Confine `std`'s opaque TLS destructor registration lookup behind a non-unwinding boundary so
  // all arena allocation logic stays visible to `no-panic` checks under `panic = "unwind"`.
  #[cfg(not(all(loom, test)))]
  #[inline(never)]
  unsafe extern "C" fn lookup_cache() -> *const core::ffi::c_void {
    SYNC_TLS_CACHE
      .try_with(core::ptr::from_ref)
      .unwrap_or(core::ptr::null())
      .cast()
  }

  #[inline]
  fn with_cache<R>(f: impl FnOnce(&TlsShardCache) -> R) -> Option<R> {
    if is_terminated() {
      return None;
    }
    #[cfg(not(all(loom, test)))]
    {
      // SAFETY: On verified native-TLS targets, `SYNC_TLS_CACHE` points to stable thread-local
      // storage for the duration of this synchronous call on the current thread.
      let cache = unsafe { lookup_cache().cast::<TlsShardCache>().as_ref() }?;
      Some(f(cache))
    }
    #[cfg(all(loom, test))]
    {
      SYNC_TLS_CACHE.try_with(f).ok()
    }
  }

  /// Non-panicking refcount increment returning `None` if saturated.
  #[inline]
  fn try_retain_presence(pref: &PresenceRef) -> Option<PresenceRef> {
    let rc = &pref.header().ref_count;
    let mut cur = rc.load(Ordering::Relaxed);
    loop {
      if cur == 0 || cur >= isize::MAX as usize {
        return None;
      }
      match rc.compare_exchange_weak(cur, cur + 1, Ordering::Relaxed, Ordering::Relaxed) {
        Ok(_) => return Some(PresenceRef { ptr: pref.ptr }),
        Err(actual) => cur = actual,
      }
    }
  }

  /// Read-only cache lookup used by `deallocate`: never binds or adopts a dynamic shard on miss.
  #[inline]
  pub(super) fn peek_matches(
    arena_id: u64,
    owner_shard: u16,
    pagemap_gen: u32,
    _max_shards: u16,
  ) -> bool {
    if let Ok(hint) = SYNC_FAST_HINT.try_with(Cell::get)
      && hint.arena_id == arena_id
    {
      return hint.shard_idx == owner_shard && hint.pagemap_gen == pagemap_gen;
    }
    with_cache(|cache| {
      for slot in &cache.slots {
        if slot.arena_id.get() == arena_id {
          let shard = slot.shard_idx.get();
          let pm_gen = slot.pagemap_gen.get();
          return shard == owner_shard && pm_gen == pagemap_gen;
        }
      }
      false
    })
    .unwrap_or(false)
  }

  /// Binds the calling thread to a dynamic shard on `allocate`/`resize`, preferring `Abandoned`
  /// adoption over `Free` acquisition, or falls back to `OVERFLOW_SHARD` (`max_shards`).
  ///
  /// If `remember`, a thread that finds no shard does not look for one again until it calls
  /// [`forget_overflow`].
  #[inline]
  pub(super) fn bind_or_overflow(
    arena_id: u64,
    presence: &PresenceRef,
    max_shards: u16,
    remember: bool,
    overflow_counter: &AtomicU64,
  ) -> (u16, u32) {
    if let Ok(hint) = SYNC_FAST_HINT.try_with(Cell::get)
      && hint.arena_id == arena_id
    {
      return (hint.shard_idx, hint.pagemap_gen);
    }

    // Fast hit check without retaining or touching any atomic state word.
    let fast_hit = with_cache(|cache| {
      for slot in &cache.slots {
        if slot.arena_id.get() == arena_id {
          let cur_clock = cache.clock.get();
          if slot.last_use.get() != cur_clock {
            let tick = cur_clock.wrapping_add(1);
            cache.clock.set(tick);
            slot.last_use.set(tick);
          }
          let shard_idx = slot.shard_idx.get();
          let pagemap_gen = slot.pagemap_gen.get();
          let _ = SYNC_FAST_HINT.try_with(|h| {
            h.set(FastTlsHint {
              arena_id,
              shard_idx,
              pagemap_gen,
            });
          });
          return Some((shard_idx, pagemap_gen));
        }
      }
      None
    });
    match fast_hit {
      Some(Some(hit)) => return hit,
      None => return (max_shards, 1),
      Some(None) => {}
    }

    bind_slow(arena_id, presence, max_shards, remember, overflow_counter)
  }

  /// Keeps the overflow shard as the binding of the calling thread.
  ///
  /// No shard of another arena is given up for that. If all slots name one, only the hint remembers,
  /// until the thread uses another arena.
  fn remember_overflow(arena_id: u64, max_shards: u16) {
    let _ = SYNC_FAST_HINT.try_with(|h| {
      h.set(FastTlsHint {
        arena_id,
        shard_idx: max_shards,
        pagemap_gen: 1,
      });
    });
    with_cache(|cache| {
      if let Some(slot) = cache.vacant() {
        slot.shard_idx.set(max_shards);
        slot.pagemap_gen.set(1);
        slot.arena_id.set(arena_id);
      }
    });
  }

  /// Lets the calling thread look for a shard before its next block, if it has none in this arena.
  #[cold]
  #[inline(never)]
  pub(super) fn forget_overflow(arena_id: u64) {
    with_cache(|cache| {
      for slot in &cache.slots {
        if slot.arena_id.get() == arena_id && slot.presence.get().is_none() {
          slot.arena_id.set(0);
        }
      }
    });
    let _ = SYNC_FAST_HINT.try_with(|h| {
      if h.get().arena_id == arena_id {
        h.set(FastTlsHint::EMPTY);
      }
    });
  }

  #[cold]
  #[inline(never)]
  fn bind_slow(
    arena_id: u64,
    presence: &PresenceRef,
    max_shards: u16,
    remember: bool,
    overflow_counter: &AtomicU64,
  ) -> (u16, u32) {
    let Some(retained) = try_retain_presence(presence) else {
      return (max_shards, 1);
    };

    let mut claimed: Option<(u16, u32, u64)> = None;

    // Pass 1: adopt an existing `Abandoned` shard to reuse its caches and drain its remote frees.
    for i in 0..max_shards {
      let Some(state_word) = presence.state(i) else {
        break;
      };
      let w = state_word.load(Ordering::Acquire);
      if unpack_presence_state(w) == SHARD_STATE_ABANDONED {
        let pm_gen = unpack_presence_gen(w);
        let wrap = unpack_presence_wrap_epoch(w);
        let active = pack_presence_word(SHARD_STATE_ACTIVE, pm_gen, wrap);
        if state_word
          .compare_exchange(w, active, Ordering::AcqRel, Ordering::Acquire)
          .is_ok()
        {
          claimed = Some((i, pm_gen, wrap));
          break;
        }
      }
    }

    // Pass 2: claim a fresh `Free` shard.
    if claimed.is_none() {
      for i in 0..max_shards {
        let Some(state_word) = presence.state(i) else {
          break;
        };
        let w = state_word.load(Ordering::Acquire);
        if unpack_presence_state(w) == SHARD_STATE_FREE {
          let pm_gen = unpack_presence_gen(w);
          let wrap = unpack_presence_wrap_epoch(w);
          let active = pack_presence_word(SHARD_STATE_ACTIVE, pm_gen, wrap);
          if state_word
            .compare_exchange(w, active, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
          {
            claimed = Some((i, pm_gen, wrap));
            break;
          }
        }
      }
    }

    let Some((shard_idx, pagemap_gen, wrap_epoch)) = claimed else {
      drop(retained);
      overflow_counter.fetch_add(1, Ordering::Relaxed);
      if remember {
        remember_overflow(arena_id, max_shards);
      }
      return (max_shards, 1);
    };

    // Transfer `retained` into the TLS cache slot, moving any evicted entry onto the stack
    // before abandoning/dropping it outside TLS state.
    let new_ptr = retained.ptr;
    core::mem::forget(retained);

    let evicted = with_cache(|cache| {
      let tick = cache.clock.get().wrapping_add(1);
      cache.clock.set(tick);

      let age = |slot: &&TlsShardSlot| tick.wrapping_sub(slot.last_use.get());
      let Some(slot) = cache
        .vacant()
        .or_else(|| cache.slots.iter().max_by_key(age))
      else {
        return Some((new_ptr, shard_idx, pagemap_gen, wrap_epoch));
      };
      let old_ptr = slot.presence.replace(Some(new_ptr));
      let old_shard = slot.shard_idx.replace(shard_idx);
      let old_gen = slot.pagemap_gen.replace(pagemap_gen);
      let old_wrap = slot.wrap_epoch.replace(wrap_epoch);
      slot.arena_id.set(arena_id);
      slot.last_use.set(tick);
      let _ = SYNC_FAST_HINT.try_with(|h| {
        h.set(FastTlsHint {
          arena_id,
          shard_idx,
          pagemap_gen,
        });
      });
      old_ptr.map(|p| (p, old_shard, old_gen, old_wrap))
    });

    match evicted {
      None => {
        // Thread entered teardown before installing into TLS; abandon the newly claimed shard.
        let _ = SYNC_FAST_HINT.try_with(|h| h.set(FastTlsHint::EMPTY));
        abandon_slot(new_ptr, shard_idx, pagemap_gen, wrap_epoch);
        (max_shards, 1)
      }
      Some(Some((old_ptr, old_shard, old_gen, old_wrap))) => {
        abandon_slot(old_ptr, old_shard, old_gen, old_wrap);
        (shard_idx, pagemap_gen)
      }
      Some(None) => (shard_idx, pagemap_gen),
    }
  }
}

#[cfg(not(all(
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
      target_os = "linux",
      target_pointer_width = "32",
      any(target_env = "gnu", target_env = "musl"),
      target_arch = "x86"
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
)))]
mod tls_binding {
  use super::{AtomicU64, PresenceRef};

  #[inline]
  pub(super) fn peek_matches(
    _arena_id: u64,
    owner_shard: u16,
    pagemap_gen: u32,
    max_shards: u16,
  ) -> bool {
    owner_shard == max_shards && pagemap_gen == 1
  }

  #[inline]
  pub(super) fn bind_or_overflow(
    _arena_id: u64,
    _presence: &PresenceRef,
    max_shards: u16,
    _remember: bool,
    _overflow_counter: &AtomicU64,
  ) -> (u16, u32) {
    (max_shards, 1)
  }

  /// Every thread uses the overflow shard here.
  #[inline(always)]
  pub(super) fn forget_overflow(_arena_id: u64) {}

  #[cfg(all(loom, test))]
  pub(super) fn flush_current_thread_for_loom() {}
}

/// Owner-exclusive shard payload guarded by `ShardSlot::lock`.
struct ShardInner<S, M> {
  /// The blocks that were taken from `ShardSlot::freed` and are not recycled yet.
  taken: usize,
  drain_countdown: u16,
  engine: S,
  metrics: M,
}

/// A shard, and the stack of blocks that other threads have freed.
///
/// The threads that free contend for the head of the stack, so it does not share a cache line with the
/// lock. Only read-modify-write operations change it, and `reset`, which is alone in the arena. So
/// whoever takes the stack has synchronized with every push in it.
#[repr(C, align(128))]
struct ShardSlot<S, M> {
  freed: CachePad128<AtomicUsize>,
  lock: SyncLock<ShardInner<S, M>>,
}

impl<S, M: Default> ShardSlot<S, M> {
  fn new(engine: S) -> Self {
    Self {
      freed: CachePad128::new(AtomicUsize::new(REMOTE_NONE)),
      lock: SyncLock::new(ShardInner {
        taken: REMOTE_NONE,
        drain_countdown: 0,
        engine,
        metrics: M::default(),
      }),
    }
  }
}

/// Fallibly allocated heap array of `max_shards + 1` `ShardSlot`s.
struct OwnedShards<S, M> {
  ptr: NonNull<ShardSlot<S, M>>,
  len: usize,
}

// SAFETY: `OwnedShards` owns a unique allocation of `Sync` `ShardSlot` elements.
unsafe impl<S: Send, M: Send> Send for OwnedShards<S, M> {}
// SAFETY: Shared references expose `&[ShardSlot<S, M>]`, whose elements synchronize internally.
unsafe impl<S: Send, M: Send> Sync for OwnedShards<S, M> {}

impl<S, M: Default> OwnedShards<S, M> {
  fn layout(len: usize) -> Result<Layout, InitError> {
    Layout::array::<ShardSlot<S, M>>(len).map_err(|_| InitError::AllocationFailed(OsError::UNKNOWN))
  }

  /// Not inlined: a shard with a TLSF engine has more than 7 KiB, and each step that passes it on can keep
  /// a copy on the stack. This way the caller does not have them for as long as it runs.
  #[inline(never)]
  fn try_new(
    len: usize,
    mut make_engine: impl FnMut() -> Result<S, InitError>,
  ) -> Result<Self, InitError> {
    let layout = Self::layout(len)?;
    let raw = alloc_raw(layout).ok_or(InitError::AllocationFailed(OsError::UNKNOWN))?;
    let base = raw.cast::<ShardSlot<S, M>>();
    let mut initialized = 0usize;
    for i in 0..len {
      match make_engine() {
        Ok(engine) => {
          // SAFETY: `i < len` lies inside the freshly allocated aligned array.
          unsafe { ptr::write(base.as_ptr().add(i), ShardSlot::new(engine)) };
          initialized += 1;
        }
        Err(err) => {
          // SAFETY: Drop only the `0..initialized` elements constructed before the error.
          unsafe {
            for j in 0..initialized {
              ptr::drop_in_place(base.as_ptr().add(j));
            }
            dealloc_raw(raw, layout);
          }
          return Err(err);
        }
      }
    }
    Ok(Self { ptr: base, len })
  }

  #[inline]
  fn as_slice(&self) -> &[ShardSlot<S, M>] {
    // SAFETY: All `self.len` elements are initialized and live for `&self`.
    unsafe { core::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
  }
}

impl<S, M> Drop for OwnedShards<S, M> {
  fn drop(&mut self) {
    if let Ok(layout) = Layout::array::<ShardSlot<S, M>>(self.len) {
      // SAFETY: All `self.len` slots were initialized by `try_new` and no threads remain.
      unsafe {
        for i in 0..self.len {
          ptr::drop_in_place(self.ptr.as_ptr().add(i));
        }
        dealloc_raw(self.ptr.cast::<u8>(), layout);
      }
    }
  }
}

/// The shards of an arena while [`Self::with`] holds all their locks, for `try_reset_epochs()`.
#[cfg(not(all(loom, test)))]
struct LockedShards<'a, S, M> {
  shards: &'a [ShardSlot<S, M>],
}

#[cfg(not(all(loom, test)))]
impl<S, M> LockedShards<'_, S, M> {
  /// Runs `f` while holding every lock. As in [`SyncLock::with`], `f` must not unwind.
  fn with<R>(shards: &[ShardSlot<S, M>], f: impl FnOnce(&mut LockedShards<'_, S, M>) -> R) -> R {
    for slot in shards {
      // SAFETY: Acquiring `shard[0..=max_shards]` in strictly ascending index order obeys the
      // global lock hierarchy; every lock is released below, in reverse order.
      unsafe { slot.lock.raw_lock() };
    }
    let result = f(&mut LockedShards { shards });
    for slot in shards.iter().rev() {
      // SAFETY: Matches the `raw_lock` above, and `f` cannot keep a reference to a payload.
      unsafe { slot.lock.raw_unlock() };
    }
    result
  }

  #[inline]
  fn get(&self, idx: usize) -> Option<&ShardInner<S, M>> {
    let slot = self.shards.get(idx)?;
    // SAFETY: `with` is the only constructor and holds `slot.lock` for the life of `self`.
    Some(unsafe { &*slot.lock.data_ptr() })
  }

  #[inline]
  fn get_mut(&mut self, idx: usize) -> Option<&mut ShardInner<S, M>> {
    let slot = self.shards.get(idx)?;
    // SAFETY: As in `get`, and `&mut self` rules out a second reference.
    Some(unsafe { &mut *slot.lock.data_ptr() })
  }
}

#[cfg(all(loom, test))]
struct LockedShards<'a, S, M> {
  guards: std::vec::Vec<lock::SyncLockGuard<'a, ShardInner<S, M>>>,
}

#[cfg(all(loom, test))]
impl<S, M> LockedShards<'_, S, M> {
  fn with<R>(shards: &[ShardSlot<S, M>], f: impl FnOnce(&mut LockedShards<'_, S, M>) -> R) -> R {
    let mut locked = LockedShards {
      guards: shards.iter().map(|slot| slot.lock.lock()).collect(),
    };
    let result = f(&mut locked);
    while locked.guards.pop().is_some() {}
    result
  }

  #[inline]
  fn get(&self, idx: usize) -> Option<&ShardInner<S, M>> {
    self.guards.get(idx).map(|g| &**g)
  }

  #[inline]
  fn get_mut(&mut self, idx: usize) -> Option<&mut ShardInner<S, M>> {
    self.guards.get_mut(idx).map(|g| &mut **g)
  }
}

/// The first word of a freed block. It names the block below it in the stack.
#[cfg(not(all(loom, test)))]
#[repr(transparent)]
struct RemoteLink(usize);

/// The model checks that a link is read only after it was written.
///
/// Here it is two words long, so a model frees no block under 16 bytes from another thread.
#[cfg(all(loom, test))]
struct RemoteLink(loom::cell::UnsafeCell<usize>);

impl RemoteLink {
  /// Where the link of a block lies.
  ///
  /// # Safety
  /// `raw_off` must name a Slab or TLSF block in the region at `root`.
  #[inline(always)]
  unsafe fn of(root: NonNull<u8>, raw_off: usize) -> NonNull<Self> {
    // SAFETY: Such a block has size >= size_of::<usize>(), alignment >= align_of::<usize>(), and lies
    // strictly inside `[metadata_bytes..usable_len)`.
    unsafe { root.byte_add(raw_off & !REMOTE_REALLOC_FLAG) }.cast()
  }

  #[inline(always)]
  fn new(below: usize) -> Self {
    #[cfg(all(loom, test))]
    let below = loom::cell::UnsafeCell::new(below);
    Self(below)
  }

  #[inline(always)]
  fn below(self) -> usize {
    #[cfg(not(all(loom, test)))]
    {
      self.0
    }
    #[cfg(all(loom, test))]
    {
      // SAFETY: The model has checked the access, and nothing writes to a link that was read out.
      self.0.with(|below| unsafe { *below })
    }
  }
}

/// Gives a block back to its shard, from any thread and without a lock.
///
/// The free is finished when the exchange succeeds. From then on nothing hides it from the owner,
/// whatever other threads are in the middle of.
///
/// # Safety
/// `raw_off` must name a Slab or TLSF block of the shard in the region at `root`, and the caller gives
/// it up.
#[inline]
unsafe fn push_remote<S, M>(slot: &ShardSlot<S, M>, root: NonNull<u8>, raw_off: usize) {
  // SAFETY: As the caller guarantees.
  let link = unsafe { RemoteLink::of(root, raw_off) };
  let mut head = slot.freed.0.load(Ordering::Relaxed);
  loop {
    // SAFETY: Until the exchange succeeds, the block belongs to this thread alone.
    unsafe { link.write(RemoteLink::new(head)) };
    match slot
      .freed
      .0
      .compare_exchange_weak(head, raw_off, Ordering::AcqRel, Ordering::Relaxed)
    {
      Ok(_) => return,
      // This value is fresh, and the failure has brought its cache line here.
      Err(now) => head = now,
    }
    core::hint::spin_loop();
  }
}

/// Takes one of the blocks that other threads have freed. The caller holds the lock of the shard.
#[inline]
fn pop_remote<S, M>(
  slot: &ShardSlot<S, M>,
  inner: &mut ShardInner<S, M>,
  root: NonNull<u8>,
) -> Option<usize> {
  if inner.taken == REMOTE_NONE {
    // An exchange would take the cache line from the threads that free, so look first.
    if slot.freed.0.load(Ordering::Relaxed) == REMOTE_NONE {
      return None;
    }
    // Only the holder of the lock takes blocks out, so there is still one.
    inner.taken = slot.freed.0.swap(REMOTE_NONE, Ordering::Acquire);
  }
  let raw_off = inner.taken;
  // SAFETY: The block came out of the stack. So its push has written the link, and nobody else has it.
  inner.taken = unsafe { RemoteLink::of(root, raw_off).read() }.below();
  Some(raw_off)
}

/// Resettable atomic diagnostic event counters for concurrent arenas.
struct SyncDiagnostics {
  oom_events: AtomicU64,
  fallback_events: AtomicU64,
  hugepage_fallback_events: AtomicU64,
  purge_calls: AtomicU64,
  scavenge_calls: AtomicU64,
  shard_overflow_events: AtomicU64,
  ignored_frees: AtomicU64,
}

impl SyncDiagnostics {
  fn new(hugepage_fallback: bool) -> Self {
    Self {
      oom_events: AtomicU64::new(0),
      fallback_events: AtomicU64::new(0),
      hugepage_fallback_events: AtomicU64::new(u64::from(hugepage_fallback)),
      purge_calls: AtomicU64::new(0),
      scavenge_calls: AtomicU64::new(0),
      shard_overflow_events: AtomicU64::new(0),
      ignored_frees: AtomicU64::new(0),
    }
  }

  #[inline]
  fn record_oom(&self) {
    self.oom_events.fetch_add(1, Ordering::Relaxed);
  }

  #[inline]
  fn record_fallback(&self) {
    self.fallback_events.fetch_add(1, Ordering::Relaxed);
  }

  #[inline]
  fn record_purge(&self) {
    self.purge_calls.fetch_add(1, Ordering::Relaxed);
  }

  #[inline]
  fn record_scavenge(&self) {
    self.scavenge_calls.fetch_add(1, Ordering::Relaxed);
  }

  #[cold]
  #[inline]
  fn record_ignored_free(&self) {
    self.ignored_frees.fetch_add(1, Ordering::Relaxed);
  }

  fn take(&self) -> DiagnosticsSnapshot {
    DiagnosticsSnapshot {
      oom_events: self.oom_events.swap(0, Ordering::AcqRel),
      fallback_events: self.fallback_events.swap(0, Ordering::AcqRel),
      hugepage_fallback_events: self.hugepage_fallback_events.swap(0, Ordering::AcqRel),
      purge_calls: self.purge_calls.swap(0, Ordering::AcqRel),
      scavenge_calls: self.scavenge_calls.swap(0, Ordering::AcqRel),
      shard_overflow_events: self.shard_overflow_events.swap(0, Ordering::AcqRel),
      ignored_frees: self.ignored_frees.swap(0, Ordering::AcqRel),
    }
  }
}

/// Global atomic metrics storage for concurrent arenas (`0` bytes under `NoMetrics`).
pub trait SyncMetricsTracker: Sized + Send + Sync {
  fn new() -> Self;
  fn add_live(&self, bytes: usize);
  fn sub_live(&self, bytes: usize);
  fn apply_net_delta(&self, prev_phys: usize, new_returned: usize);
  fn record_global_region_alloc(&self, requested: usize, returned: usize);
  fn record_global_fallback_alloc(&self, requested: usize);
  fn record_global_fallback_dealloc(&self);
  fn record_global_region_dealloc(&self, prev_phys: usize);
  fn record_global_region_to_region_realloc(
    &self,
    prev_phys: usize,
    new_requested: usize,
    new_returned: usize,
    in_place_grow: bool,
  );
  fn record_global_region_to_global_realloc(&self, prev_phys: usize, new_requested: usize);
  fn record_global_to_global_realloc(&self, new_requested: usize);
  fn record_foreign_to_region_realloc_queued(&self, new_requested: usize, new_returned: usize);
  fn record_foreign_to_global_realloc_queued(&self, new_requested: usize);
  fn record_global_failed_alloc(&self);
  /// All blocks of the region are gone.
  fn record_reset(&self) {}
  fn finalize_snapshot(&self, shard_sum: Option<MetricsSnapshot>) -> Option<MetricsSnapshot>;
}

/// Zero-sized concurrent metrics tracker for [`NoMetrics`].
pub struct NoSyncMetricsStorage;

impl SyncMetricsTracker for NoSyncMetricsStorage {
  #[inline(always)]
  fn new() -> Self {
    Self
  }
  #[inline(always)]
  fn add_live(&self, _bytes: usize) {}
  #[inline(always)]
  fn sub_live(&self, _bytes: usize) {}
  #[inline(always)]
  fn apply_net_delta(&self, _prev_phys: usize, _new_returned: usize) {}
  #[inline(always)]
  fn record_global_region_alloc(&self, _requested: usize, _returned: usize) {}
  #[inline(always)]
  fn record_global_fallback_alloc(&self, _requested: usize) {}
  #[inline(always)]
  fn record_global_fallback_dealloc(&self) {}
  #[inline(always)]
  fn record_global_region_dealloc(&self, _prev_phys: usize) {}
  #[inline(always)]
  fn record_global_region_to_region_realloc(
    &self,
    _prev_phys: usize,
    _new_requested: usize,
    _new_returned: usize,
    _in_place_grow: bool,
  ) {
  }
  #[inline(always)]
  fn record_global_region_to_global_realloc(&self, _prev_phys: usize, _new_requested: usize) {}
  #[inline(always)]
  fn record_global_to_global_realloc(&self, _new_requested: usize) {}
  #[inline(always)]
  fn record_foreign_to_region_realloc_queued(&self, _new_requested: usize, _new_returned: usize) {}
  #[inline(always)]
  fn record_foreign_to_global_realloc_queued(&self, _new_requested: usize) {}
  #[inline(always)]
  fn record_global_failed_alloc(&self) {}
  #[inline(always)]
  fn finalize_snapshot(&self, _shard_sum: Option<MetricsSnapshot>) -> Option<MetricsSnapshot> {
    None
  }
}

/// Detailed concurrent metrics tracker for [`DetailedMetrics`](super::options::DetailedMetrics).
pub struct DetailedSyncMetricsStorage {
  global_live_returned_bytes: AtomicUsize,
  global_peak_live_returned_bytes: AtomicUsize,
  alloc_count: AtomicU64,
  dealloc_count: AtomicU64,
  realloc_count: AtomicU64,
  fallback_alloc_count: AtomicU64,
  fallback_dealloc_count: AtomicU64,
  failed_alloc_count: AtomicU64,
  bytes_requested_total: AtomicU64,
  in_place_grow_hits: AtomicU64,
}

impl SyncMetricsTracker for DetailedSyncMetricsStorage {
  fn new() -> Self {
    Self {
      global_live_returned_bytes: AtomicUsize::new(0),
      global_peak_live_returned_bytes: AtomicUsize::new(0),
      alloc_count: AtomicU64::new(0),
      dealloc_count: AtomicU64::new(0),
      realloc_count: AtomicU64::new(0),
      fallback_alloc_count: AtomicU64::new(0),
      fallback_dealloc_count: AtomicU64::new(0),
      failed_alloc_count: AtomicU64::new(0),
      bytes_requested_total: AtomicU64::new(0),
      in_place_grow_hits: AtomicU64::new(0),
    }
  }

  fn record_reset(&self) {
    self.global_live_returned_bytes.store(0, Ordering::Relaxed);
  }

  #[inline]
  fn add_live(&self, bytes: usize) {
    let new_live = self
      .global_live_returned_bytes
      .fetch_add(bytes, Ordering::Relaxed)
      .wrapping_add(bytes);
    self
      .global_peak_live_returned_bytes
      .fetch_max(new_live, Ordering::Relaxed);
  }

  #[inline]
  fn sub_live(&self, bytes: usize) {
    self
      .global_live_returned_bytes
      .fetch_sub(bytes, Ordering::Relaxed);
  }

  #[inline]
  fn apply_net_delta(&self, prev_phys: usize, new_returned: usize) {
    if new_returned > prev_phys {
      self.add_live(new_returned - prev_phys);
    } else if prev_phys > new_returned {
      self.sub_live(prev_phys - new_returned);
    }
  }

  #[inline]
  fn record_global_region_alloc(&self, requested: usize, returned: usize) {
    self.add_live(returned);
    self.alloc_count.fetch_add(1, Ordering::Relaxed);
    self
      .bytes_requested_total
      .fetch_add(requested as u64, Ordering::Relaxed);
  }

  #[inline]
  fn record_global_fallback_alloc(&self, requested: usize) {
    self.alloc_count.fetch_add(1, Ordering::Relaxed);
    self.fallback_alloc_count.fetch_add(1, Ordering::Relaxed);
    self
      .bytes_requested_total
      .fetch_add(requested as u64, Ordering::Relaxed);
  }

  #[inline]
  fn record_global_fallback_dealloc(&self) {
    self.dealloc_count.fetch_add(1, Ordering::Relaxed);
    self.fallback_dealloc_count.fetch_add(1, Ordering::Relaxed);
  }

  #[inline]
  fn record_global_region_dealloc(&self, prev_phys: usize) {
    self.sub_live(prev_phys);
    self.dealloc_count.fetch_add(1, Ordering::Relaxed);
  }

  #[inline]
  fn record_global_region_to_region_realloc(
    &self,
    prev_phys: usize,
    new_requested: usize,
    new_returned: usize,
    in_place_grow: bool,
  ) {
    self.apply_net_delta(prev_phys, new_returned);
    self.realloc_count.fetch_add(1, Ordering::Relaxed);
    self
      .bytes_requested_total
      .fetch_add(new_requested as u64, Ordering::Relaxed);
    if in_place_grow {
      self.in_place_grow_hits.fetch_add(1, Ordering::Relaxed);
    }
  }

  #[inline]
  fn record_global_region_to_global_realloc(&self, prev_phys: usize, new_requested: usize) {
    self.sub_live(prev_phys);
    self.realloc_count.fetch_add(1, Ordering::Relaxed);
    self.fallback_alloc_count.fetch_add(1, Ordering::Relaxed);
    self
      .bytes_requested_total
      .fetch_add(new_requested as u64, Ordering::Relaxed);
  }

  #[inline]
  fn record_global_to_global_realloc(&self, new_requested: usize) {
    self.realloc_count.fetch_add(1, Ordering::Relaxed);
    self
      .bytes_requested_total
      .fetch_add(new_requested as u64, Ordering::Relaxed);
  }

  #[inline]
  fn record_foreign_to_region_realloc_queued(&self, new_requested: usize, new_returned: usize) {
    self.add_live(new_returned);
    self.realloc_count.fetch_add(1, Ordering::Relaxed);
    self
      .bytes_requested_total
      .fetch_add(new_requested as u64, Ordering::Relaxed);
  }

  #[inline]
  fn record_foreign_to_global_realloc_queued(&self, new_requested: usize) {
    self.realloc_count.fetch_add(1, Ordering::Relaxed);
    self.fallback_alloc_count.fetch_add(1, Ordering::Relaxed);
    self
      .bytes_requested_total
      .fetch_add(new_requested as u64, Ordering::Relaxed);
  }

  #[inline]
  fn record_global_failed_alloc(&self) {
    self.failed_alloc_count.fetch_add(1, Ordering::Relaxed);
  }

  fn finalize_snapshot(&self, shard_sum: Option<MetricsSnapshot>) -> Option<MetricsSnapshot> {
    let base = shard_sum.unwrap_or_default();
    Some(MetricsSnapshot {
      live_returned_bytes: self.global_live_returned_bytes.load(Ordering::Relaxed),
      peak_live_returned_bytes: self.global_peak_live_returned_bytes.load(Ordering::Relaxed),
      alloc_count: base
        .alloc_count()
        .saturating_add(self.alloc_count.load(Ordering::Relaxed)),
      dealloc_count: base
        .dealloc_count()
        .saturating_add(self.dealloc_count.load(Ordering::Relaxed)),
      realloc_count: base
        .realloc_count()
        .saturating_add(self.realloc_count.load(Ordering::Relaxed)),
      fallback_alloc_count: base
        .fallback_alloc_count()
        .saturating_add(self.fallback_alloc_count.load(Ordering::Relaxed)),
      fallback_dealloc_count: base
        .fallback_dealloc_count()
        .saturating_add(self.fallback_dealloc_count.load(Ordering::Relaxed)),
      failed_alloc_count: base
        .failed_alloc_count()
        .saturating_add(self.failed_alloc_count.load(Ordering::Relaxed)),
      bytes_requested_total: base
        .bytes_requested_total()
        .saturating_add(self.bytes_requested_total.load(Ordering::Relaxed)),
      tail_lifo_hits: base.tail_lifo_hits(),
      in_place_grow_hits: base
        .in_place_grow_hits()
        .saturating_add(self.in_place_grow_hits.load(Ordering::Relaxed)),
    })
  }
}

/// After a pass that did not help, so many misses go to `Global` without one.
const MISSES_AFTER_A_VAIN_PASS: u32 = 63;

/// The passes over all shards that follow a miss, one at a time.
struct Passes {
  /// The pass that began last.
  started: AtomicU64,
  /// The pass that ended last. Its lock keeps two passes apart.
  finished: SyncLock<u64>,
  /// The misses that need no pass, and above bit 32 what [`ShardPresenceHeader::given_up`] was before
  /// the pass that did not help.
  vain: AtomicU64,
}

impl Passes {
  fn new() -> Self {
    Self {
      started: AtomicU64::new(0),
      finished: SyncLock::new(0),
      vain: AtomicU64::new(0),
    }
  }

  /// Whether a pass has just been in vain, and no thread has given a shard up since. Each call uses up
  /// one of the misses that this holds for.
  #[inline]
  fn would_be_vain(&self, given_up: u32) -> bool {
    let mut vain = self.vain.load(Ordering::Relaxed);
    while (vain >> 32) as u32 == given_up && vain as u32 != 0 {
      match self
        .vain
        .compare_exchange_weak(vain, vain - 1, Ordering::Relaxed, Ordering::Relaxed)
      {
        Ok(_) => return true,
        Err(now) => vain = now,
      }
    }
    false
  }

  /// `given_up` is from before the pass.
  #[inline]
  fn was_vain(&self, given_up: u32) {
    let vain = (u64::from(given_up) << 32) | u64::from(MISSES_AFTER_A_VAIN_PASS);
    self.vain.store(vain, Ordering::Relaxed);
  }

  /// A pass that has found no new place for a block was not in vain if the block can grow where it is.
  #[inline]
  fn has_helped(&self) {
    self.vain.store(0, Ordering::Relaxed);
  }
}

/// The blocks that `Global` has lent out for an arena. The two counts change together.
struct FallbackLive {
  allocs: AtomicUsize,
  bytes: AtomicUsize,
}

type StorageOf<C> = <<C as Config>::Metrics as Metrics>::Storage;
type SlotOf<C> = ShardSlot<Shard<C>, StorageOf<C>>;
type InnerOf<C> = ShardInner<Shard<C>, StorageOf<C>>;

/// Shared concurrent arena core holding the backing region, atomic `PageMap`, per-shard slots,
/// passes over them, shared granule pool, and optional metrics.
///
/// It is strictly invariant in `'a`.
pub struct SyncCell<'a, C: Config> {
  arena_id: u64,
  region_root_addr: usize,
  region_usable_len: usize,
  usable_base: NonNull<u8>,
  metadata_bytes: usize,
  num_data_granules: u32,
  /// The most that one block can have.
  num_span_granules: u32,
  max_shards: u16,
  remote_drain_batch: u16,
  scavenge_on_oom: bool,
  zero_on_free: bool,
  huge_direct_threshold: usize,
  pagemap: NonNull<AtomicU64>,
  epoch_dir: Option<NonNull<AtomicPtr<u8>>>,
  presence: PresenceRef,
  shards: OwnedShards<Shard<C>, StorageOf<C>>,
  passes: CachePad128<Passes>,
  pool: CachePad128<SyncLock<PoolState<C>>>,
  slab_empty_page_cache_limit: AtomicUsize,
  tlsf_empty_span_cache_limit: AtomicUsize,
  next_epoch_generation: AtomicU64,
  huge_live_allocs: CachePad128<AtomicUsize>,
  fallback_live: CachePad128<FallbackLive>,
  global_metrics: <StorageOf<C> as MetricsTracker>::GlobalSync,
  diagnostics: SyncDiagnostics,
  /// What the shards are made of. The limits of the caches stand in two fields of their own.
  opts: Options,
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
}

// SAFETY: Every field of `SyncCell` synchronizes access internally via atomics or locks in strict
// global lock order (`passes.finished < shard[0..=max_shards].lock < pool.lock`). The region belongs
// to the cell, and nothing changes it before the last owner drops the cell.
unsafe impl<C: Config> Send for SyncCell<'_, C> {}
// SAFETY: Every shared operation on `&SyncCell` is thread-safe and lock-order sound.
unsafe impl<C: Config> Sync for SyncCell<'_, C> {}
// All operations on `SyncCell` are non-unwinding and never hold locks across external calls.
impl<C: Config> UnwindSafe for SyncCell<'_, C> {}
impl<C: Config> RefUnwindSafe for SyncCell<'_, C> {}

impl<C: Config> Drop for SyncCell<'_, C> {
  fn drop(&mut self) {
    let live_allocs = self.drain_and_count_live();
    self
      .presence
      .header()
      .arena_alive
      .store(false, Ordering::Release);

    if live_allocs == 0 {
      #[cfg(rarena_asan_poison)]
      if self.region.is_owned() {
        // SAFETY: Exclusive last-owner teardown with zero live allocations restores accessibility
        // before `Region::drop` checks shadow state and releases the backing.
        unsafe { super::granule::restore(self.usable_base, self.region_usable_len) };
      }

      #[cfg(all(loom, test))]
      // SAFETY: Exclusive last-owner teardown with zero live allocations drops Loom atomics before
      // `Region::drop` frees the backing storage.
      unsafe {
        self.pool.0.get_mut().granules.drop_loom_atomics();
      }
    } else {
      self.region.leak_backing();
    }
  }
}

#[cfg(rarena_asan_poison)]
#[inline]
fn unpoison_owned_on_sync_init_err(region: &Region<'_>) {
  if region.is_owned() {
    // SAFETY: Initialization failed prior to publication; unpoison before `Region::drop`.
    unsafe { super::granule::restore(region.usable_base, region.usable_len) };
  }
}

impl<'a, C: Config> SyncCell<'a, C> {
  const METRICS_ENABLED: bool = <C::Metrics as Metrics>::ENABLED;
  const FALLBACK_GLOBAL: bool = C::ON_EXHAUSTED.falls_back();
  const SLAB: bool = <SlabOf<C> as Engine<C>>::PRESENT;
  const SPANS: bool = <SpansOf<C> as Engine<C>>::PRESENT;
  const EPOCH: bool = <EpochOf<C> as Engine<C>>::PRESENT;

  /// Checks everything that does not depend on the memory.
  fn validate(opts: &Options, owned: bool) -> Result<(), InitError> {
    opts.validate_sync()?;
    opts.validate_config(C::GRANULE_SHIFT, owned, Self::EPOCH)?;
    Shard::<C>::min_granules(opts)?;
    Ok(())
  }

  /// How a window of this length is divided, if it is long enough.
  fn layout(usable_len: usize, opts: &Options) -> Result<SyncMetadataLayout, InitError> {
    let directories = Self::SLAB as usize + Self::SPANS as usize + Self::EPOCH as usize;
    let layout = SyncMetadataLayout::new(C::GRANULE_SHIFT, usable_len, directories)?;
    if (layout.num_span_granules() as usize) < Shard::<C>::min_granules(opts)? {
      return Err(InitError::CapacityTooSmall);
    }
    Ok(layout)
  }

  fn footprint(opts: &Options, control: usize) -> Result<Footprint, InitError> {
    Self::validate(opts, true)?;
    let region = Region::plan(opts.memory(), granule_size(C::GRANULE_SHIFT))?;
    let layout = Self::layout(region.usable_len, opts)?;
    let data = granules_to_bytes(layout.num_span_granules(), C::GRANULE_SHIFT)
      .ok_or(InitError::ExceedsMaxGranules)?;
    let max_shards = opts.sync().max_shards();
    let shards = OwnedShards::<Shard<C>, StorageOf<C>>::layout(usize::from(max_shards) + 1)?;
    let heap = shards.size() + PresenceRef::layout(max_shards)?.size();
    let metadata = layout.metadata_bytes;
    Ok(Footprint::new(region, opts, metadata, data, control, heap))
  }

  /// What every shard knows about the region.
  fn place(region: &Region<'_>, layout: &SyncMetadataLayout, pool: &PoolState<C>) -> Place {
    Place {
      root: region.usable_base,
      usable_len: region.usable_len,
      metadata_bytes: layout.metadata_bytes,
      num_data_granules: layout.num_data_granules(),
      pagemap: pool.granules.pagemap_ptr(),
      #[cfg(rarena_asan_poison)]
      poison: region.is_owned(),
    }
  }

  /// Begins again with an empty region. The threads keep their shards, and the counts of events, the
  /// limits of the caches and the blocks from `Global` stay.
  ///
  /// # Safety
  /// Nobody uses a block of the region any more.
  unsafe fn reset(&mut self) {
    let layout = self.pool.0.with(|pool| pool.granules.layout());
    // Whoever forgets a block leaves its bytes behind.
    let every_byte = self.zero_on_free
      && self.drain_and_count_live() != self.fallback_live.0.allocs.load(Ordering::Relaxed);
    #[cfg(all(loom, test))]
    // SAFETY: Nobody uses the page map, and it is written anew below.
    unsafe {
      self.pool.0.get_mut().granules.drop_loom_atomics();
    }
    // SAFETY: The caller has the whole region for itself. The pool and the engines, which are the last
    // to refer to it, are replaced below.
    let pool = unsafe {
      self.region.clear(layout.metadata_bytes, every_byte);
      PoolState::new(
        self.region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        self.region.is_owned(),
      )
    };
    let Ok(pool) = pool else {
      unreachable!("the same steps have succeeded when the arena was made")
    };
    let place = Self::place(&self.region, &layout, &pool);
    for slot in self.shards.as_slice() {
      let Ok(engine) = Shard::new(&pool, place, &self.opts) else {
        unreachable!("the same steps have succeeded when the arena was made")
      };
      // `&mut self` has synchronized with every thread that has pushed here.
      slot.freed.0.store(REMOTE_NONE, Ordering::Relaxed);
      slot.lock.with(|inner| {
        inner.taken = REMOTE_NONE;
        inner.drain_countdown = 0;
        inner.engine = engine;
      });
    }
    self.pool.0.with(|old| *old = pool);
    self.huge_live_allocs.0.store(0, Ordering::Relaxed);
    self.passes.0.vain.store(0, Ordering::Relaxed);
    self.global_metrics.record_reset();
  }

  /// `opts` has passed [`Self::validate`].
  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let layout = Self::layout(region.usable_len, &opts)?;
    region.initialize(layout.metadata_bytes, opts.memory())?;

    // SAFETY: Capacity was validated and `[0..metadata_bytes)` was just zeroed.
    let pool = unsafe {
      PoolState::new(
        region.usable_base,
        layout,
        #[cfg(rarena_asan_poison)]
        region.is_owned(),
      )
    };
    let pool = match pool {
      Ok(pool) => pool,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_sync_init_err(&region);
        return Err(err);
      }
    };
    let place = Self::place(&region, &layout, &pool);
    let max_shards = opts.sync().max_shards();
    let parts = || -> Result<_, InitError> {
      Ok((
        alloc_arena_id()?,
        PresenceRef::try_new(max_shards)?,
        OwnedShards::try_new(max_shards as usize + 1, || Shard::new(&pool, place, &opts))?,
      ))
    };
    let (arena_id, presence, shards) = match parts() {
      Ok(parts) => parts,
      Err(err) => {
        #[cfg(all(loom, test))]
        {
          let mut pool = pool;
          // SAFETY: Initialization rollback prior to publication.
          unsafe { pool.granules.drop_loom_atomics() };
        }
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_sync_init_err(&region);
        return Err(err);
      }
    };

    Ok(Self {
      arena_id,
      region_root_addr: region.usable_base.addr().get(),
      region_usable_len: region.usable_len,
      usable_base: region.usable_base,
      metadata_bytes: layout.metadata_bytes,
      num_data_granules: layout.num_data_granules(),
      num_span_granules: layout.num_span_granules(),
      max_shards,
      remote_drain_batch: opts.sync().remote_drain_batch(),
      scavenge_on_oom: opts.sync().scavenge_on_oom(),
      zero_on_free: opts.memory().zero_on_free(),
      huge_direct_threshold: checked_align_up(
        opts.tlsf().huge_direct_threshold(),
        granule_size(C::GRANULE_SHIFT),
      )
      .unwrap_or(usize::MAX),
      pagemap: place.pagemap,
      epoch_dir: pool.epoch_descs.as_ref().map(SyncDescriptorPool::directory),
      presence,
      shards,
      passes: CachePad128::new(Passes::new()),
      pool: CachePad128::new(SyncLock::new(pool)),
      slab_empty_page_cache_limit: AtomicUsize::new(opts.slab().empty_page_cache_limit()),
      tlsf_empty_span_cache_limit: AtomicUsize::new(opts.tlsf().empty_span_cache_limit()),
      next_epoch_generation: AtomicU64::new(1),
      huge_live_allocs: CachePad128::new(AtomicUsize::new(0)),
      fallback_live: CachePad128::new(FallbackLive {
        allocs: AtomicUsize::new(0),
        bytes: AtomicUsize::new(0),
      }),
      global_metrics: <StorageOf<C> as MetricsTracker>::GlobalSync::new(),
      diagnostics: SyncDiagnostics::new(region.hugepage_fallback),
      opts,
      region,
      _invariant: PhantomData,
    })
  }

  #[inline(always)]
  fn in_region(&self, addr: usize) -> bool {
    addr.wrapping_sub(self.region_root_addr) < self.region_usable_len
  }

  #[inline(always)]
  fn load_pagemap_for_off(&self, off: usize) -> Option<(u32, AtomicPageMapEntry)> {
    let g = off.checked_sub(self.metadata_bytes)? >> C::GRANULE_SHIFT;
    if g >= self.num_data_granules as usize {
      return None;
    }
    // SAFETY: `g < num_data_granules` indexes an initialized operational `AtomicU64`.
    let raw = unsafe { &*self.pagemap.as_ptr().add(g) }.load(Ordering::Acquire);
    Some((g as u32, AtomicPageMapEntry(raw)))
  }

  /// Whether a shard looks at its stack after so many of its own allocations.
  #[inline(always)]
  fn drains_by_count(&self) -> bool {
    (Self::SLAB || Self::SPANS) && self.remote_drain_batch != 0
  }

  #[inline(always)]
  fn bind_shard(&self) -> (u16, u32) {
    tls_binding::bind_or_overflow(
      self.arena_id,
      &self.presence,
      self.max_shards,
      self.drains_by_count(),
      &self.diagnostics.shard_overflow_events,
    )
  }

  #[inline(always)]
  fn tls_peek_matches(&self, owner_shard: u16, pagemap_gen: u32) -> bool {
    tls_binding::peek_matches(self.arena_id, owner_shard, pagemap_gen, self.max_shards)
  }

  #[inline]
  fn recycle_remote_node(&self, inner: &mut InnerOf<C>, raw_off: usize) {
    let is_realloc = Self::METRICS_ENABLED && (raw_off & REMOTE_REALLOC_FLAG) != 0;
    let off = if Self::METRICS_ENABLED {
      raw_off & !REMOTE_REALLOC_FLAG
    } else {
      raw_off
    };
    let Some((g, entry)) = self.load_pagemap_for_off(off) else {
      return;
    };
    let addr = self.region_root_addr.wrapping_add(off);
    let prev_phys = match entry.decode(g) {
      Some(SyncPageOwner::SmallSlab { desc_id, .. }) if Self::SLAB => {
        // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by this shard.
        unsafe {
          inner.engine.slab.deallocate(
            &self.pool.0,
            &self.slab_empty_page_cache_limit,
            desc_id,
            addr,
          )
        }
      }
      Some(SyncPageOwner::TlsfSpan { desc_id, .. }) if Self::SPANS => {
        // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by this shard.
        unsafe {
          inner.engine.spans.deallocate(
            &self.pool.0,
            &self.tlsf_empty_span_cache_limit,
            desc_id,
            addr,
          )
        }
      }
      _ => 0,
    };
    if Self::METRICS_ENABLED {
      self.global_metrics.sub_live(prev_phys);
      if !is_realloc {
        inner.metrics.record_region_dealloc(prev_phys);
      }
    }
  }

  /// Recycles up to `limit` of the blocks that other threads have freed.
  ///
  /// It also ends without a limit while others go on freeing: the shard is locked, so it hands out no
  /// block meanwhile.
  #[inline(never)]
  fn drain_remote(&self, slot: &SlotOf<C>, inner: &mut InnerOf<C>, limit: usize) {
    if !(Self::SLAB || Self::SPANS) {
      return;
    }
    for _ in 0..limit {
      let Some(raw_off) = pop_remote(slot, inner, self.usable_base) else {
        return;
      };
      self.recycle_remote_node(inner, raw_off);
    }
  }

  /// Gives everything back that no block needs, in every shard. The caller holds no lock.
  ///
  /// The pass of another thread does as well, if its number is greater than the one that this call
  /// reads in `started`. Such a pass has found every free that happened before this call:
  ///
  /// - A free under the lock of its shard. If the pass had left the shard by then, its store to
  ///   `started` happened before the free, and this call would have read its number.
  /// - A free from another thread, which exchanges the head of the shard's stack or adds to the counter
  ///   of a chunk. If a load of the pass had missed that, fence (2) would come before fence (1) in the
  ///   order of all `SeqCst` fences, and again this call would have read its number. This holds for a
  ///   relaxed load as well.
  #[cold]
  #[inline(never)]
  fn pass_after_miss(&self) {
    let passes = &self.passes.0;
    // (1)
    fence(Ordering::SeqCst);
    let seen = passes.started.load(Ordering::Relaxed);
    passes.finished.with(|finished| {
      if *finished > seen {
        return;
      }
      let pass = finished.wrapping_add(1);
      passes.started.store(pass, Ordering::Relaxed);
      // (2)
      fence(Ordering::SeqCst);
      self.diagnostics.record_scavenge();
      for (i, slot) in self.shards.as_slice().iter().enumerate() {
        slot.lock.with(|inner| self.scavenge_shard(i, slot, inner));
      }
      *finished = pass;
    });
  }

  /// Gives everything back that no block of the locked shard `i` needs.
  fn scavenge_shard(&self, i: usize, slot: &SlotOf<C>, inner: &mut InnerOf<C>) {
    if self.reap_shard(i, slot, inner).is_none() {
      self.drain_remote(slot, inner, usize::MAX);
      inner.engine.flush(&self.pool.0);
    }
  }

  /// Flushes the locked shard `i` if its thread has gone, and frees its slot if that leaves it empty.
  ///
  /// Returns the bytes that went back to the pool, and `None` if a thread still uses the shard.
  fn reap_shard(&self, i: usize, slot: &SlotOf<C>, inner: &mut InnerOf<C>) -> Option<usize> {
    if i >= self.max_shards as usize {
      return None;
    }
    let state_word = self.presence.state(i as u16)?;
    let cur = state_word.load(Ordering::Acquire);
    if unpack_presence_state(cur) != SHARD_STATE_ABANDONED {
      return None;
    }
    let pm_gen = unpack_presence_gen(cur);
    let wrap = unpack_presence_wrap_epoch(cur);
    let reaping = pack_presence_word(SHARD_STATE_REAPING, pm_gen, wrap);
    state_word
      .compare_exchange(cur, reaping, Ordering::AcqRel, Ordering::Acquire)
      .ok()?;
    self.drain_remote(slot, inner, usize::MAX);
    let returned = inner.engine.flush(&self.pool.0);
    // A block that is not recycled yet is still live in its engine.
    let next_word = if inner.engine.is_empty() {
      self.presence.next_free_or_exhausted(pm_gen, wrap)
    } else {
      pack_presence_word(SHARD_STATE_ABANDONED, pm_gen, wrap)
    };
    state_word.store(next_word, Ordering::Release);
    Some(returned)
  }

  /// Internal raw allocation helper. When `RECORD_ALLOC` is `true`, updates per-shard or global
  /// region allocation metrics atomically with the allocation; when `false` (relocations), leaves
  /// metrics to the relocation site so net byte deltas avoid double-counting peak bytes.
  #[inline]
  fn allocate_raw_region<const EPOCH_VIEW: bool, const RECORD_ALLOC: bool>(
    &self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self.allocate_raw_region_with_shard::<EPOCH_VIEW, RECORD_ALLOC>(layout, zeroed, None)
  }

  #[inline]
  fn allocate_raw_region_with_shard<const EPOCH_VIEW: bool, const RECORD_ALLOC: bool>(
    &self,
    layout: Layout,
    zeroed: bool,
    bound_shard: Option<(u16, u32)>,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if !EPOCH_VIEW
      && layout.size() >= self.huge_direct_threshold
      && let Ok(block) = self.allocate_alone::<RECORD_ALLOC>(layout, zeroed)
    {
      return Ok(block);
    }
    let shard = match bound_shard {
      Some(shard) => shard,
      None => self.bind_shard(),
    };
    match self.allocate_from_shard::<EPOCH_VIEW, RECORD_ALLOC, false>(shard, layout, zeroed) {
      Ok(block) => Ok(block),
      Err(miss) => self.after_miss::<EPOCH_VIEW, RECORD_ALLOC>(shard, layout, zeroed, miss),
    }
  }

  /// What is left when the shard has refused a block: granules for the block alone, and then
  /// everything once more after a pass over all shards.
  #[cold]
  #[inline(never)]
  fn after_miss<const EPOCH_VIEW: bool, const RECORD_ALLOC: bool>(
    &self,
    shard: (u16, u32),
    layout: Layout,
    zeroed: bool,
    miss: ShardAllocErr,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let alone = || {
      if EPOCH_VIEW {
        return Err(AllocError);
      }
      self.allocate_alone::<RECORD_ALLOC>(layout, zeroed)
    };
    if let Ok(block) = alone() {
      return Ok(block);
    }
    // A pass is no use to a block if the arena does not have as many granules when it is empty.
    let granules = bytes_to_granules_ceil(layout.size(), C::GRANULE_SHIFT)
      .filter(|&granules| {
        miss == ShardAllocErr::PoolExhausted && granules <= self.num_span_granules
      })
      .ok_or(AllocError)?;
    if !self.scavenge_on_oom {
      return Err(AllocError);
    }
    let given_up = self.presence.header().given_up.load(Ordering::Acquire) as u32;
    if Self::FALLBACK_GLOBAL && self.passes.0.would_be_vain(given_up) {
      return Err(AllocError);
    }
    self.pass_after_miss();
    let block = self.with_whole_bins(granules, layout.align(), || {
      if layout.size() >= self.huge_direct_threshold
        && let Ok(block) = alone()
      {
        return Ok(block);
      }
      self
        .allocate_from_shard::<EPOCH_VIEW, RECORD_ALLOC, false>(shard, layout, zeroed)
        .or_else(|_| alone())
        .or_else(|_| {
          if EPOCH_VIEW || !Self::SPANS {
            return Err(AllocError);
          }
          self
            .allocate_from_shard::<false, RECORD_ALLOC, true>(shard, layout, zeroed)
            .map_err(|_| AllocError)
        })
    });
    if Self::FALLBACK_GLOBAL && block.is_err() {
      self.passes.0.was_vain(given_up);
    }
    block
  }

  /// Runs `f`, and a search for so many granules at this alignment finds them meanwhile wherever they are.
  #[inline]
  fn with_whole_bins<R>(&self, granules: u32, align: usize, f: impl FnOnce() -> R) -> R {
    let whole_bins = !is_found_at_once(granules, align, C::GRANULE_SHIFT);
    if whole_bins {
      self.pool.0.with(|pool| pool.granules.whole_bins += 1);
    }
    let result = f();
    if whole_bins {
      self.pool.0.with(|pool| pool.granules.whole_bins -= 1);
    }
    result
  }

  /// Serves a block with granules of its own, whatever its size, if the arena has a TLSF engine.
  #[inline]
  fn allocate_alone<const RECORD_ALLOC: bool>(
    &self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if !Self::SPANS {
      return Err(AllocError);
    }
    let block = self.pool.0.with(|pool| pool.granules.alloc_huge(layout))?;
    if zeroed {
      // SAFETY: The block belongs to this thread alone, and it lies in the region.
      unsafe { block.cast::<u8>().as_ptr().write_bytes(0, block.len()) };
    }
    self.huge_live_allocs.0.fetch_add(1, Ordering::Relaxed);
    if RECORD_ALLOC && Self::METRICS_ENABLED {
      self
        .global_metrics
        .record_global_region_alloc(layout.size(), block.len());
    }
    Ok(block)
  }

  /// Makes one attempt in a shard. The `LAST` one looks at every free block of its spans, and nowhere else.
  #[inline(always)]
  fn allocate_from_shard<const EPOCH_VIEW: bool, const RECORD_ALLOC: bool, const LAST: bool>(
    &self,
    shard: (u16, u32),
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    let Some(slot) = self.shards.as_slice().get(shard.0 as usize) else {
      return Err(ShardAllocErr::NotEligible);
    };
    slot.lock.with(
      #[inline(always)]
      |inner| -> Result<NonNull<[u8]>, ShardAllocErr> {
        let block = if LAST {
          inner.engine.spans.allocate_anywhere(layout, zeroed)?
        } else {
          self.allocate_in_shard::<EPOCH_VIEW>(slot, inner, shard, layout, zeroed)?
        };
        if RECORD_ALLOC && Self::METRICS_ENABLED {
          inner
            .metrics
            .record_region_alloc(layout.size(), block.len());
          self.global_metrics.add_live(block.len());
        }
        Ok(block)
      },
    )
  }

  #[inline(always)]
  fn allocate_in_shard<const EPOCH_VIEW: bool>(
    &self,
    slot: &SlotOf<C>,
    inner: &mut InnerOf<C>,
    (shard_idx, pagemap_gen): (u16, u32),
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    if self.drains_by_count() {
      if inner.drain_countdown == 0 {
        // A drain after a miss leaves the count alone. Otherwise a thread that only grows would never
        // forget the overflow shard.
        inner.drain_countdown = self.remote_drain_batch.saturating_sub(1);
        self.drain_remote(slot, inner, self.remote_drain_batch as usize);
        if shard_idx == self.max_shards {
          tls_binding::forget_overflow(self.arena_id);
        }
      } else {
        inner.drain_countdown -= 1;
      }
    }

    if EPOCH_VIEW || !(Self::SLAB || Self::SPANS) {
      return inner.engine.epoch.allocate_epoch(
        &self.pool.0,
        &self.next_epoch_generation,
        pagemap_gen,
        shard_idx,
        layout,
        zeroed,
      );
    }

    let mut miss = ShardAllocErr::NotEligible;
    if Self::SLAB {
      match inner.engine.slab.allocate_cached(layout, zeroed) {
        Ok(block) => return Ok(block),
        Err(err) => miss = err,
      }
      if miss == ShardAllocErr::PoolExhausted {
        self.drain_remote(slot, inner, usize::MAX);
        if let Ok(block) = inner.engine.slab.allocate_cached(layout, zeroed) {
          return Ok(block);
        }
        let slab = &mut inner.engine.slab;
        match slab.allocate_fresh(&self.pool.0, pagemap_gen, shard_idx, layout, zeroed) {
          Ok(block) => return Ok(block),
          Err(err) => miss = err,
        }
      }
    }
    if !Self::SPANS {
      return Err(miss);
    }
    if let Ok(block) = inner.engine.spans.allocate_cached(layout, zeroed) {
      return Ok(block);
    }
    self.drain_remote(slot, inner, usize::MAX);
    if let Ok(block) = inner.engine.spans.allocate_cached(layout, zeroed) {
      return Ok(block);
    }
    let spans = &mut inner.engine.spans;
    spans.allocate_fresh(&self.pool.0, pagemap_gen, shard_idx, layout, zeroed)
  }

  /// The new place of a block that moves: what the region has given, or else one from `Global`, which the flag
  /// says. No lock is held.
  #[inline]
  fn or_from_global(
    region: Result<NonNull<[u8]>, AllocError>,
    layout: Layout,
  ) -> Result<(NonNull<[u8]>, bool), AllocError> {
    match region {
      Ok(block) => Ok((block, false)),
      Err(AllocError) if Self::FALLBACK_GLOBAL => {
        Global.allocate(layout).map(|block| (block, true))
      }
      Err(AllocError) => Err(AllocError),
    }
  }

  #[inline]
  fn allocate_impl<const EPOCH_VIEW: bool>(
    &self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() == 0 {
      return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
    }
    if let Ok(block) = self.allocate_raw_region::<EPOCH_VIEW, true>(layout, zeroed) {
      return Ok(block);
    }
    if Self::FALLBACK_GLOBAL {
      let res = if zeroed {
        Global.allocate_zeroed(layout)
      } else {
        Global.allocate(layout)
      };
      if let Ok(block) = res {
        if zeroed {
          // SAFETY: Newly returned `Global` slice belongs exclusively to the caller.
          unsafe { block.cast::<u8>().as_ptr().write_bytes(0, block.len()) };
        }
        self.add_fallback(layout.size());
        if Self::METRICS_ENABLED {
          self
            .global_metrics
            .record_global_fallback_alloc(layout.size());
        }
        return Ok(block);
      }
    }
    self.diagnostics.record_oom();
    if Self::METRICS_ENABLED {
      self.global_metrics.record_global_failed_alloc();
    }
    Err(AllocError)
  }

  /// Counts a block that `Global` has served.
  #[inline]
  fn add_fallback(&self, bytes: usize) {
    let live = &self.fallback_live.0;
    live.allocs.fetch_add(1, Ordering::Relaxed);
    live.bytes.fetch_add(bytes, Ordering::Relaxed);
    self.diagnostics.record_fallback();
  }

  /// # Safety
  /// Caller upholds the `Allocator::deallocate` contract for `ptr` and `old`.
  #[inline]
  unsafe fn deallocate_impl(&self, ptr: NonNull<u8>, old: Layout) {
    if old.size() == 0 {
      return;
    }
    let addr = ptr.addr().get();
    if Self::FALLBACK_GLOBAL && !self.in_region(addr) {
      if self.zero_on_free {
        // SAFETY: Caller relinquished `0..old.size()` on this `Global` allocation.
        unsafe { scrub(ptr, old.size()) };
      }
      // SAFETY: Original `Global` pointer forwarded verbatim with zero locks held.
      unsafe { Global.deallocate(ptr, old) };
      if Self::METRICS_ENABLED {
        self.global_metrics.record_global_fallback_dealloc();
      }
      let live = &self.fallback_live.0;
      live.bytes.fetch_sub(old.size(), Ordering::Relaxed);
      live.allocs.fetch_sub(1, Ordering::Release);
      return;
    }

    let off = addr.wrapping_sub(self.region_root_addr);
    let Some((g, entry)) = self.load_pagemap_for_off(off) else {
      self.diagnostics.record_ignored_free();
      return;
    };
    let Some(owner) = entry.decode(g) else {
      self.diagnostics.record_ignored_free();
      return;
    };

    match owner {
      SyncPageOwner::HugeSpan { start, count } => {
        let Some(old_bytes) = granules_to_bytes(count, C::GRANULE_SHIFT) else {
          return;
        };
        if self.zero_on_free {
          // Scrub large `HugeSpan` payload BEFORE acquiring `pool.lock`.
          // SAFETY: Caller exclusively owns `[off .. off + old_bytes)`.
          unsafe { scrub(self.usable_base.byte_add(off), old_bytes) };
        }
        if Self::METRICS_ENABLED {
          self.global_metrics.record_global_region_dealloc(old_bytes);
        }
        self
          .pool
          .0
          .with(|pool| pool.granules.deallocate_huge_after_scrub(start, count));
        self.huge_live_allocs.0.fetch_sub(1, Ordering::Release);
      }
      SyncPageOwner::SmallSlab {
        pagemap_gen,
        owner_shard,
        desc_id,
      } => {
        if self.tls_peek_matches(owner_shard, pagemap_gen) {
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            slot.lock.with(
              #[inline(always)]
              |inner| {
                // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by
                // `owner_shard`.
                let prev_phys = unsafe {
                  inner.engine.slab.deallocate(
                    &self.pool.0,
                    &self.slab_empty_page_cache_limit,
                    desc_id,
                    addr,
                  )
                };
                if Self::METRICS_ENABLED {
                  self.global_metrics.sub_live(prev_phys);
                  inner.metrics.record_region_dealloc(prev_phys);
                }
              },
            );
          }
        } else {
          if self.zero_on_free {
            // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to the push.
            unsafe { scrub(self.usable_base.byte_add(off), old.size()) };
          }
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            // SAFETY: The page map says that `off` names such a block, and the caller frees it.
            unsafe { push_remote(slot, self.usable_base, off) };
          }
        }
      }
      SyncPageOwner::TlsfSpan {
        pagemap_gen,
        owner_shard,
        desc_id,
      } => {
        if self.tls_peek_matches(owner_shard, pagemap_gen) {
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            slot.lock.with(
              #[inline(always)]
              |inner| {
                // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by
                // `owner_shard`.
                let prev_phys = unsafe {
                  inner.engine.spans.deallocate(
                    &self.pool.0,
                    &self.tlsf_empty_span_cache_limit,
                    desc_id,
                    addr,
                  )
                };
                if Self::METRICS_ENABLED {
                  self.global_metrics.sub_live(prev_phys);
                  inner.metrics.record_region_dealloc(prev_phys);
                }
              },
            );
          }
        } else {
          if self.zero_on_free {
            // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to the push.
            unsafe { scrub(self.usable_base.byte_add(off), old.size()) };
          }
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            // SAFETY: The page map says that `off` names such a block, and the caller frees it.
            unsafe { push_remote(slot, self.usable_base, off) };
          }
        }
      }
      SyncPageOwner::BumpEpoch {
        pagemap_gen,
        owner_shard,
        desc_id,
      } => {
        if self.tls_peek_matches(owner_shard, pagemap_gen) {
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            slot.lock.with(
              #[inline(always)]
              |inner| {
                // SAFETY: Live epoch allocation owned by `owner_shard`.
                let tail_lifo_hit =
                  match unsafe { inner.engine.epoch.try_deallocate_active(addr, old) } {
                    Some(hit) => hit,
                    None => {
                      // SAFETY: Live inactive epoch allocation owned by `owner_shard`.
                      unsafe {
                        inner
                          .engine
                          .epoch
                          .deallocate_inactive(&self.pool.0, desc_id, addr, old);
                      }
                      false
                    }
                  };
                if Self::METRICS_ENABLED {
                  self.global_metrics.sub_live(old.size());
                  inner.metrics.record_region_dealloc(old.size());
                  if tail_lifo_hit {
                    inner.metrics.record_tail_lifo_hit();
                  }
                }
              },
            );
          }
        } else if let Some(epoch_dir) = self.epoch_dir {
          // SAFETY: The page map names `desc_id` for the chunk of this live block.
          let chunk_ptr = unsafe {
            lookup_dir_slot::<SyncChunkMeta>(C::GRANULE_SHIFT, epoch_dir, desc_id).as_ptr()
          };
          if self.zero_on_free {
            // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to `Release` RMW.
            unsafe { scrub(self.usable_base.byte_add(off), old.size()) };
          }
          if Self::METRICS_ENABLED {
            self.global_metrics.record_global_region_dealloc(old.size());
          }
          // SAFETY: Raw-projected atomic field avoids forming `&SyncChunkMeta` over owner fields.
          unsafe { chunk_remote_frees(chunk_ptr) }.fetch_add(1, Ordering::Release);
        }
      }
    }
  }

  /// Whether the page map names the generation that a shard has now. For a live block it does: only a shard without
  /// a block gets another one. The shard that threads share has only one.
  #[inline]
  fn has_generation(&self, shard: u16, pagemap_gen: u32) -> bool {
    self
      .presence
      .state(shard)
      .is_none_or(|state| unpack_presence_gen(state.load(Ordering::Acquire)) == pagemap_gen)
  }

  /// Resizes a block where it is, under the lock of its shard and no other. `None` leaves it as it was.
  ///
  /// # Safety
  /// `owner` is what the page map says of the live block at `addr`, which belongs to `shard` and fits `old`. The
  /// layouts are nonempty and satisfy the allocator contract for `kind`.
  #[inline(always)]
  unsafe fn try_in_place(
    &self,
    shard: u16,
    owner: SyncPageOwner,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    self.shards.as_slice().get(shard as usize)?.lock.with(
      #[inline(always)]
      |inner| {
        let prev_phys = if Self::METRICS_ENABLED {
          match owner {
            // SAFETY: Live allocation owned by `shard`.
            SyncPageOwner::SmallSlab { desc_id, .. } => unsafe {
              inner.engine.slab.usable_len(desc_id, addr)
            },
            // SAFETY: Live allocation owned by `shard`.
            SyncPageOwner::TlsfSpan { desc_id, .. } => unsafe {
              inner.engine.spans.usable_len(desc_id, addr)
            },
            SyncPageOwner::BumpEpoch { .. } => old.size(),
            SyncPageOwner::HugeSpan { .. } => 0,
          }
        } else {
          0
        };
        let in_place = match owner {
          SyncPageOwner::SmallSlab { desc_id, .. } => {
            // SAFETY: Live slab slot owned by `shard` fitting `old`.
            unsafe {
              inner
                .engine
                .slab
                .resize_in_place(desc_id, addr, old, new, kind)
            }
            .map(|b| (b, false))
          }
          SyncPageOwner::TlsfSpan { desc_id, .. } => {
            // SAFETY: Live TLSF block owned by `shard` fitting `old`.
            unsafe {
              inner
                .engine
                .spans
                .resize_in_place(desc_id, addr, old, new, kind)
            }
            .map(|b| (b, false))
          }
          SyncPageOwner::BumpEpoch { desc_id, .. } => {
            // SAFETY: Live epoch block owned by `shard` fitting `old`.
            unsafe {
              inner
                .engine
                .epoch
                .resize_in_place(desc_id, addr, old, new, kind)
            }
            .map(|b| (b, true))
          }
          SyncPageOwner::HugeSpan { .. } => None,
        };
        let (block, tail_lifo_hit) = in_place?;
        if Self::METRICS_ENABLED {
          self.global_metrics.apply_net_delta(prev_phys, block.len());
          inner
            .metrics
            .record_region_to_region_realloc(prev_phys, new.size(), block.len());
          if tail_lifo_hit {
            inner.metrics.record_tail_lifo_hit();
          }
          if new.size() > old.size() {
            inner.metrics.record_in_place_grow_hit();
          }
        }
        Some(block)
      },
    )
  }

  /// Makes a block in a chunk shorter where it is. `None` leaves it as it was, and so does any other block. The `last`
  /// attempt is for one that should have left its chunk, and has found no other place.
  ///
  /// The chunk counts its blocks and not their bytes. So this takes no lock, whichever shard has the chunk.
  ///
  /// # Safety
  /// As for `try_in_place`, whatever the shard.
  #[inline]
  unsafe fn shorten_in_place(
    &self,
    owner: SyncPageOwner,
    addr: usize,
    old: Layout,
    new: Layout,
    last: bool,
  ) -> Option<NonNull<[u8]>> {
    if !matches!(owner, SyncPageOwner::BumpEpoch { .. }) {
      return None;
    }
    // SAFETY: The page map says that the live block at `addr` lies in a chunk, and the caller has it for itself.
    let block = unsafe {
      let block = self.usable_base.byte_add(addr - self.region_root_addr);
      shorten_in_chunk::<C>(block, old, new, &self.opts, last)
    }?;
    if Self::METRICS_ENABLED {
      self.global_metrics.record_global_region_to_region_realloc(
        old.size(),
        new.size(),
        block.len(),
        false,
      );
    }
    Some(block)
  }

  /// `try_in_place` for a block that has found no other place either. One that should have left its chunk becomes
  /// shorter there. For the others, the pass over the shards has given back what they kept and what other threads had
  /// freed, and that can lie behind the block.
  ///
  /// # Safety
  /// As for `try_in_place`.
  #[cold]
  #[inline(never)]
  unsafe fn try_in_place_again(
    &self,
    shard: u16,
    owner: SyncPageOwner,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Forwarded unchanged.
    if let Some(block) = unsafe { self.shorten_in_place(owner, addr, old, new, true) } {
      return Some(block);
    }
    // SAFETY: Forwarded unchanged.
    let block = unsafe { self.try_in_place(shard, owner, addr, old, new, kind) }?;
    self.passes.0.has_helped();
    Some(block)
  }

  /// # Safety
  /// Caller upholds the `Allocator::{grow, grow_zeroed, shrink}` contract for `ptr`, `old`, `new`.
  #[inline]
  unsafe fn resize_impl<const EPOCH_VIEW: bool>(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if old.size() == 0 {
      return self.allocate_impl::<EPOCH_VIEW>(new, kind == Resize::GrowZeroed);
    }
    if new.size() == 0 {
      // SAFETY: Caller transferred ownership of live `(ptr, old)`.
      unsafe { self.deallocate_impl(ptr, old) };
      return Ok(NonNull::slice_from_raw_parts(new.dangling_ptr(), 0));
    }

    let addr = ptr.addr().get();
    if Self::FALLBACK_GLOBAL && !self.in_region(addr) {
      // SAFETY: Incoming `Global` pointer forwarded verbatim with zero locks held.
      let res = unsafe { resize_global(ptr, old, new, kind, self.zero_on_free) };
      if let Ok(block) = res {
        // The sum is right whatever other threads do between the two.
        let live = &self.fallback_live.0;
        live.bytes.fetch_add(new.size(), Ordering::Relaxed);
        live.bytes.fetch_sub(old.size(), Ordering::Relaxed);
        if Self::METRICS_ENABLED {
          self
            .global_metrics
            .record_global_to_global_realloc(new.size());
        }
        return Ok(block);
      }
      self.diagnostics.record_oom();
      if Self::METRICS_ENABLED {
        self.global_metrics.record_global_failed_alloc();
      }
      return Err(AllocError);
    }

    let off = addr.wrapping_sub(self.region_root_addr);
    let Some((g, entry)) = self.load_pagemap_for_off(off) else {
      return Err(AllocError);
    };
    let Some(owner) = entry.decode(g) else {
      return Err(AllocError);
    };

    let (owner_shard, pagemap_gen) = match owner {
      SyncPageOwner::HugeSpan { start, count } => {
        // SAFETY: `start` and `count` came from `PageMap` for live `HugeSpan` at `off`.
        return unsafe { self.resize_huge::<EPOCH_VIEW>(off, start, count, old, new, kind) };
      }
      SyncPageOwner::SmallSlab {
        owner_shard,
        pagemap_gen,
        ..
      }
      | SyncPageOwner::TlsfSpan {
        owner_shard,
        pagemap_gen,
        ..
      }
      | SyncPageOwner::BumpEpoch {
        owner_shard,
        pagemap_gen,
        ..
      } => (owner_shard, pagemap_gen),
    };
    let (my_shard, my_gen) = self.bind_shard();
    let is_own = owner_shard == my_shard && pagemap_gen == my_gen;

    if is_own
      // SAFETY: The page map says that the live block at `addr` belongs to `my_shard`.
      && let Some(block) = unsafe { self.try_in_place(my_shard, owner, addr, old, new, kind) }
    {
      return Ok(block);
    }
    // SAFETY: The page map names `owner` for the live block at `addr`, which the caller has for itself.
    if let Some(block) = unsafe { self.shorten_in_place(owner, addr, old, new, false) } {
      return Ok(block);
    }

    if is_own {
      // Local relocation: release `shard.lock` BEFORE allocating destination so `scavenge` and
      // `Global` run with zero locks held, then re-acquire `owner_shard` to free old locally.
      let shard = Some((my_shard, my_gen));
      let region = self.allocate_raw_region_with_shard::<EPOCH_VIEW, false>(new, false, shard);
      if region.is_err()
        // SAFETY: As above. A refused allocation leaves every live block where it is.
        && let Some(block) =
          unsafe { self.try_in_place_again(my_shard, owner, addr, old, new, kind) }
      {
        return Ok(block);
      }
      let (new_block, fallback) = match Self::or_from_global(region, new) {
        Ok(v) => v,
        Err(err) => {
          self.diagnostics.record_oom();
          if Self::METRICS_ENABLED {
            self.global_metrics.record_global_failed_alloc();
          }
          return Err(err);
        }
      };
      // SAFETY: Source and destination are live disjoint allocations; source uses root provenance.
      unsafe {
        let src = self.usable_base.byte_add(off);
        let dst = new_block.cast::<u8>();
        ptr::copy_nonoverlapping(src.as_ptr(), dst.as_ptr(), old.size().min(new.size()));
        if kind == Resize::GrowZeroed {
          dst
            .byte_add(old.size())
            .as_ptr()
            .write_bytes(0, new_block.len() - old.size());
        }
      }
      if fallback {
        self.add_fallback(new.size());
      }
      if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
        slot.lock.with(
          #[inline(always)]
          |inner| {
            let (prev_phys, tail_lifo_hit) = match owner {
              SyncPageOwner::SmallSlab { desc_id, .. } => {
                // SAFETY: Old block remained live and pinned to `owner_shard` throughout copy.
                let p = unsafe {
                  inner.engine.slab.deallocate(
                    &self.pool.0,
                    &self.slab_empty_page_cache_limit,
                    desc_id,
                    addr,
                  )
                };
                (p, false)
              }
              SyncPageOwner::TlsfSpan { desc_id, .. } => {
                // SAFETY: Old block remained live and pinned to `owner_shard` throughout copy.
                let p = unsafe {
                  inner.engine.spans.deallocate(
                    &self.pool.0,
                    &self.tlsf_empty_span_cache_limit,
                    desc_id,
                    addr,
                  )
                };
                (p, false)
              }
              SyncPageOwner::BumpEpoch { desc_id, .. } => {
                // SAFETY: Old block remained live and pinned to `owner_shard` throughout copy.
                let hit = match unsafe { inner.engine.epoch.try_deallocate_active(addr, old) } {
                  Some(h) => h,
                  None => {
                    // SAFETY: Inactive epoch chunk owned by `owner_shard`.
                    unsafe {
                      inner
                        .engine
                        .epoch
                        .deallocate_inactive(&self.pool.0, desc_id, addr, old);
                    }
                    false
                  }
                };
                (old.size(), hit)
              }
              SyncPageOwner::HugeSpan { .. } => (0, false),
            };
            if Self::METRICS_ENABLED {
              if fallback {
                self.global_metrics.sub_live(prev_phys);
                inner
                  .metrics
                  .record_region_to_global_realloc(prev_phys, new.size());
              } else {
                self
                  .global_metrics
                  .apply_net_delta(prev_phys, new_block.len());
                inner.metrics.record_region_to_region_realloc(
                  prev_phys,
                  new.size(),
                  new_block.len(),
                );
              }
              if tail_lifo_hit {
                inner.metrics.record_tail_lifo_hit();
              }
            }
          },
        );
      }
      return Ok(new_block);
    }

    // Foreign shard resize. Only the last attempt inspects or mutates `owner_shard`'s metadata, and takes its lock as
    // the pass before it has done. Until then, the block moves without a wait for the other thread.
    let shard = Some((my_shard, my_gen));
    let region = self.allocate_raw_region_with_shard::<EPOCH_VIEW, false>(new, false, shard);
    if region.is_err()
      && self.has_generation(owner_shard, pagemap_gen)
      // SAFETY: The page map says that the live block at `addr` belongs to `owner_shard`. A refused allocation leaves
      // every live block where it is.
      && let Some(block) =
        unsafe { self.try_in_place_again(owner_shard, owner, addr, old, new, kind) }
    {
      return Ok(block);
    }
    let (new_block, fallback) = match Self::or_from_global(region, new) {
      Ok(v) => v,
      Err(err) => {
        self.diagnostics.record_oom();
        if Self::METRICS_ENABLED {
          self.global_metrics.record_global_failed_alloc();
        }
        return Err(err);
      }
    };
    // SAFETY: Source and destination are live disjoint allocations; source uses root provenance.
    unsafe {
      let src = self.usable_base.byte_add(off);
      let dst = new_block.cast::<u8>();
      ptr::copy_nonoverlapping(src.as_ptr(), dst.as_ptr(), old.size().min(new.size()));
      if kind == Resize::GrowZeroed {
        dst
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, new_block.len() - old.size());
      }
    }
    if fallback {
      self.add_fallback(new.size());
    }
    match owner {
      SyncPageOwner::BumpEpoch { desc_id, .. } => {
        if let Some(epoch_dir) = self.epoch_dir {
          // SAFETY: The page map names `desc_id` for the chunk of this live block.
          let chunk_ptr = unsafe {
            lookup_dir_slot::<SyncChunkMeta>(C::GRANULE_SHIFT, epoch_dir, desc_id).as_ptr()
          };
          if self.zero_on_free {
            // SAFETY: Source is relinquished before `remote_frees.fetch_add(1, Release)`.
            unsafe { scrub(self.usable_base.byte_add(off), old.size()) };
          }
          if Self::METRICS_ENABLED {
            if fallback {
              self
                .global_metrics
                .record_global_region_to_global_realloc(old.size(), new.size());
            } else {
              self.global_metrics.record_global_region_to_region_realloc(
                old.size(),
                new.size(),
                new_block.len(),
                false,
              );
            }
          }
          // SAFETY: Raw-projected atomic field avoids forming `&SyncChunkMeta` over owner fields.
          unsafe { chunk_remote_frees(chunk_ptr) }.fetch_add(1, Ordering::Release);
        }
      }
      SyncPageOwner::SmallSlab { owner_shard, .. }
      | SyncPageOwner::TlsfSpan { owner_shard, .. } => {
        if self.zero_on_free {
          // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to the push.
          unsafe { scrub(self.usable_base.byte_add(off), old.size()) };
        }
        if Self::METRICS_ENABLED {
          if fallback {
            self
              .global_metrics
              .record_foreign_to_global_realloc_queued(new.size());
          } else {
            self
              .global_metrics
              .record_foreign_to_region_realloc_queued(new.size(), new_block.len());
          }
        }
        let raw_off = if Self::METRICS_ENABLED {
          off | REMOTE_REALLOC_FLAG
        } else {
          off
        };
        if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
          // SAFETY: The page map says that `off` names such a block. Its bytes have moved, and the
          // caller gives it up.
          unsafe { push_remote(slot, self.usable_base, raw_off) };
        }
      }
      SyncPageOwner::HugeSpan { .. } => {}
    }
    Ok(new_block)
  }

  #[cold]
  #[inline(never)]
  unsafe fn resize_huge<const EPOCH_VIEW: bool>(
    &self,
    off: usize,
    start: u32,
    old_g: u32,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let old_bytes = granules_to_bytes(old_g, C::GRANULE_SHIFT).ok_or(AllocError)?;
    let addr = self.region_root_addr.wrapping_add(off);
    let aligned = (addr & (new.align() - 1)) == 0;
    let grow = || {
      let (block, prev_bytes) = self.pool.0.with(|pool| {
        // SAFETY: Live `HugeSpan` owned exclusively by caller.
        unsafe {
          pool
            .granules
            .grow_or_same_huge_in_place(start, old, new, kind == Resize::GrowZeroed)
        }
      })?;
      if Self::METRICS_ENABLED {
        self.global_metrics.record_global_region_to_region_realloc(
          prev_bytes,
          new.size(),
          block.len(),
          new.size() > old.size(),
        );
      }
      Some(block)
    };

    if aligned && let Some(new_g) = bytes_to_granules_ceil(new.size(), C::GRANULE_SHIFT) {
      if kind == Resize::Shrink && new_g < old_g {
        let new_bytes = granules_to_bytes(new_g, C::GRANULE_SHIFT).ok_or(AllocError)?;
        if self.zero_on_free {
          // Scrub discarded tail BEFORE acquiring `pool.lock`.
          // SAFETY: Caller exclusively owns `[off + new_bytes .. off + old_bytes)`.
          unsafe {
            scrub(
              self.usable_base.byte_add(off + new_bytes),
              old_bytes - new_bytes,
            )
          };
        }
        let shrunk = self
          .pool
          .0
          .with(|pool| pool.granules.shrink_huge_after_scrub(start, old_g, new_g));
        if let Some(block) = shrunk {
          if Self::METRICS_ENABLED {
            self.global_metrics.record_global_region_to_region_realloc(
              old_bytes,
              new.size(),
              block.len(),
              false,
            );
          }
          return Ok(block);
        }
      } else if new_g >= old_g
        && let Some(block) = grow()
      {
        return Ok(block);
      }
    }

    // Path 4: Relocate with zero locks held.
    let region = self.allocate_raw_region::<EPOCH_VIEW, false>(new, false);
    // The pass over the shards has given back what they kept, and that can lie behind the block.
    if region.is_err()
      && let Some(block) = grow()
    {
      self.passes.0.has_helped();
      return Ok(block);
    }
    let (new_block, fallback) = match Self::or_from_global(region, new) {
      Ok(v) => v,
      Err(err) => {
        self.diagnostics.record_oom();
        if Self::METRICS_ENABLED {
          self.global_metrics.record_global_failed_alloc();
        }
        return Err(err);
      }
    };
    // SAFETY: Live disjoint source and destination; source uses root provenance.
    unsafe {
      let src = self.usable_base.byte_add(off);
      let dst = new_block.cast::<u8>();
      ptr::copy_nonoverlapping(src.as_ptr(), dst.as_ptr(), old.size().min(new.size()));
      if kind == Resize::GrowZeroed {
        dst
          .byte_add(old.size())
          .as_ptr()
          .write_bytes(0, new_block.len() - old.size());
      }
      if self.zero_on_free {
        scrub(src, old_bytes);
      }
    }
    self
      .pool
      .0
      .with(|pool| pool.granules.deallocate_huge_after_scrub(start, old_g));
    if fallback {
      self.add_fallback(new.size());
    }
    if Self::METRICS_ENABLED {
      if fallback {
        self
          .global_metrics
          .record_global_region_to_global_realloc(old_bytes, new.size());
      } else {
        self.global_metrics.record_global_region_to_region_realloc(
          old_bytes,
          new.size(),
          new_block.len(),
          false,
        );
      }
    }
    self.huge_live_allocs.0.fetch_sub(1, Ordering::Release);
    Ok(new_block)
  }

  /// Exclusive drain and live count used by `try_destroy` and `Drop`.
  fn drain_and_count_live(&mut self) -> usize {
    let mut live = 0usize;
    for slot in self.shards.as_slice() {
      slot.lock.with(|inner| {
        self.drain_remote(slot, inner, usize::MAX);
        inner.engine.epoch.sweep(&self.pool.0);
        live = live.saturating_add(inner.engine.live_allocs());
      });
    }
    live
      .saturating_add(self.huge_live_allocs.0.load(Ordering::Acquire))
      .saturating_add(self.fallback_live.0.allocs.load(Ordering::Acquire))
  }

  pub(crate) fn stats(&self) -> ArenaStats {
    let mut stats = ArenaStats {
      slab: Self::SLAB.then(|| SlabStats {
        class_count: C::SIZE_CLASSES.len(),
        empty_page_cache_limit: self.slab_empty_page_cache_limit.load(Ordering::Acquire),
        ..SlabStats::default()
      }),
      tlsf: Self::SPANS.then(|| TlsfStats {
        empty_span_cache_limit: self.tlsf_empty_span_cache_limit.load(Ordering::Acquire),
        ..TlsfStats::default()
      }),
      epoch: Self::EPOCH.then(|| EpochStats {
        next_generation: self.next_epoch_generation.load(Ordering::Relaxed),
        ..EpochStats::default()
      }),
      ..ArenaStats::default()
    };

    let mut shard_metrics = if Self::METRICS_ENABLED {
      Some(MetricsSnapshot::default())
    } else {
      None
    };

    let mut region_live = 0usize;
    let mut overflow_live = 0usize;

    let shards = self.shards.as_slice();
    for (i, slot) in shards.iter().enumerate() {
      slot.lock.with(|inner| {
        self.drain_remote(slot, inner, usize::MAX);
        let this_live = inner.engine.add_stats(&mut stats);
        region_live = region_live.saturating_add(this_live);
        if i == self.max_shards as usize {
          overflow_live = this_live;
        }
        if Self::METRICS_ENABLED
          && let (Some(acc), Some(snap)) = (shard_metrics.as_mut(), inner.metrics.snapshot())
        {
          acc.alloc_count = acc.alloc_count.saturating_add(snap.alloc_count());
          acc.dealloc_count = acc.dealloc_count.saturating_add(snap.dealloc_count());
          acc.realloc_count = acc.realloc_count.saturating_add(snap.realloc_count());
          acc.fallback_alloc_count = acc
            .fallback_alloc_count
            .saturating_add(snap.fallback_alloc_count());
          acc.fallback_dealloc_count = acc
            .fallback_dealloc_count
            .saturating_add(snap.fallback_dealloc_count());
          acc.failed_alloc_count = acc
            .failed_alloc_count
            .saturating_add(snap.failed_alloc_count());
          acc.bytes_requested_total = acc
            .bytes_requested_total
            .saturating_add(snap.bytes_requested_total());
          acc.tail_lifo_hits = acc.tail_lifo_hits.saturating_add(snap.tail_lifo_hits());
          acc.in_place_grow_hits = acc
            .in_place_grow_hits
            .saturating_add(snap.in_place_grow_hits());
        }
      });
    }

    let huge_live = self.huge_live_allocs.0.load(Ordering::Acquire);
    let fallback_live = self.fallback_live.0.allocs.load(Ordering::Acquire);
    region_live = region_live.saturating_add(huge_live);

    let mut active_shards = 0u16;
    let mut abandoned_shards = 0u16;
    let mut free_shards = 0u16;
    let mut reaping_shards = 0u16;
    let mut exhausted_shards = 0u16;
    for i in 0..self.max_shards {
      if let Some(state_word) = self.presence.state(i) {
        match unpack_presence_state(state_word.load(Ordering::Relaxed)) {
          SHARD_STATE_FREE => free_shards += 1,
          SHARD_STATE_ACTIVE => active_shards += 1,
          SHARD_STATE_ABANDONED => abandoned_shards += 1,
          SHARD_STATE_REAPING => reaping_shards += 1,
          SHARD_STATE_EXHAUSTED => exhausted_shards += 1,
          _ => {}
        }
      }
    }

    stats.pool = self.pool.0.with(|pool| {
      let region = &self.region;
      let descriptor_bytes = pool.descriptor_bytes();
      PoolStats {
        requested_capacity: region.requested_capacity,
        reserved_bytes: region.raw_len,
        committed_bytes: region.committed_len,
        usable_bytes: region.usable_len,
        metadata_bytes: self.metadata_bytes,
        descriptor_bytes,
        data_bytes: region
          .usable_len
          .saturating_sub(self.metadata_bytes)
          .saturating_sub(descriptor_bytes),
        locked_bytes: region.locked_len,
        granules: self.num_span_granules,
        free_granules: pool.granules.free_granule_count(),
        longest_free_run: pool.granules.longest_free_run(),
      }
    });

    let metrics = self.global_metrics.finalize_snapshot(shard_metrics);

    ArenaStats {
      sync: Some(SyncStats {
        max_shards: self.max_shards,
        active_shards,
        abandoned_shards,
        free_shards,
        reaping_shards,
        exhausted_shards,
        overflow_live_allocs: overflow_live,
        huge_live_allocs: huge_live,
      }),
      region_live_allocs: region_live,
      fallback_live_allocs: fallback_live,
      fallback_live_bytes: self.fallback_live.0.bytes.load(Ordering::Relaxed),
      metrics,
      ..stats
    }
  }

  pub(crate) fn take_diagnostics(&self) -> DiagnosticsSnapshot {
    self.diagnostics.take()
  }

  pub(crate) fn purge(&self, mode: PurgeMode) -> PurgeReport {
    let mut returned = 0usize;
    let shards = self.shards.as_slice();
    for (i, slot) in shards.iter().enumerate() {
      slot.lock.with(|inner| {
        let bytes = self.reap_shard(i, slot, inner).unwrap_or_else(|| {
          self.drain_remote(slot, inner, usize::MAX);
          inner.engine.purge(&self.pool.0)
        });
        returned = returned.saturating_add(bytes);
      });
    }

    let mut report = PurgeReport::default();
    #[cfg(not(feature = "std"))]
    let _ = mode;
    #[cfg(feature = "std")]
    if mode == PurgeMode::ReleasePhysical {
      let region = &self.region;
      let root = region.usable_base.addr().get();
      let meta = self.metadata_bytes;
      if let Some(data) = root.checked_add(meta) {
        report = self.pool.0.with(|pool| {
          pool.run_physical_purge(
            data,
            region.usable_len - meta,
            root,
            region.locked_len,
            region.release_granularity(),
            |addr, len| region.advise_release(addr, len),
          )
        });
      }
    }
    report.returned_to_pool_bytes = returned;
    self.diagnostics.record_purge();
    report
  }

  #[cfg(all(feature = "std", test))]
  pub(crate) fn purge_with_advisor(
    &self,
    mode: PurgeMode,
    mut advise: impl FnMut(usize, usize) -> Result<(), ()>,
  ) -> PurgeReport {
    let mut report = self.purge(PurgeMode::ToPool);
    if mode == PurgeMode::ReleasePhysical {
      let region = &self.region;
      let root = region.usable_base.addr().get();
      let meta = self.metadata_bytes;
      if let Some(data) = root.checked_add(meta) {
        let phys = self.pool.0.with(|pool| {
          pool.run_physical_purge(
            data,
            region.usable_len - meta,
            root,
            region.locked_len,
            Some(granule_size(C::GRANULE_SHIFT)),
            &mut advise,
          )
        });
        let returned = report.returned_to_pool_bytes;
        report = phys;
        report.returned_to_pool_bytes = returned;
      }
    }
    report
  }

  pub(crate) fn set_slab_empty_page_cache_limit(&self, limit: usize) -> usize {
    let old = self
      .slab_empty_page_cache_limit
      .swap(limit, Ordering::AcqRel);
    for slot in self.shards.as_slice() {
      slot.lock.with(|inner| {
        let target = self.slab_empty_page_cache_limit.load(Ordering::Acquire);
        inner.engine.slab.trim(&self.pool.0, target);
      });
    }
    old
  }

  pub(crate) fn set_tlsf_empty_span_cache_limit(&self, limit: usize) -> usize {
    let old = self
      .tlsf_empty_span_cache_limit
      .swap(limit, Ordering::AcqRel);
    for slot in self.shards.as_slice() {
      slot.lock.with(|inner| {
        let target = self.tlsf_empty_span_cache_limit.load(Ordering::Acquire);
        inner.engine.spans.trim(&self.pool.0, target);
      });
    }
    old
  }

  pub(crate) fn advance_epoch(&self) {
    for slot in self.shards.as_slice() {
      slot
        .lock
        .with(|inner| inner.engine.epoch.advance_epoch(&self.pool.0));
    }
  }

  pub(crate) fn reset_idle_epochs(&self) {
    for slot in self.shards.as_slice() {
      slot
        .lock
        .with(|inner| inner.engine.epoch.reset_idle(&self.pool.0));
    }
  }

  pub(crate) fn try_reset_epochs(&self) -> Result<(), Busy> {
    let shards = self.shards.as_slice();
    LockedShards::with(shards, |locked| {
      // Phase 1: Verify zero live epoch allocations across all shards BEFORE any mutation.
      let mut total_live = 0usize;
      for i in 0..shards.len() {
        if let Some(inner) = locked.get(i) {
          total_live = total_live.saturating_add(inner.engine.epoch.live_allocs());
        }
      }
      if total_live != 0 {
        return Err(Busy::new(total_live, ()));
      }

      // Phase 2: Commit reset on all shards.
      for i in 0..shards.len() {
        let abandoned = i < self.max_shards as usize
          && self.presence.state(i as u16).is_some_and(|w| {
            unpack_presence_state(w.load(Ordering::Acquire)) == SHARD_STATE_ABANDONED
          });
        if let Some(inner) = locked.get_mut(i) {
          inner.engine.epoch.commit_reset_all(&self.pool.0, abandoned);
        }
      }
      Ok(())
    })
  }
}

/// An arena for many threads, with the engines and the other choices of its [`Config`].
///
/// `&SyncArena` is an [`Allocator`], and so is `Arc<SyncArena>`: that one can go into collections that
/// live as long as it does. The aliases [`SyncSlabArena`], [`SyncTlsfArena`], [`SyncEpochArena`],
/// [`SyncSlabTlsfArena`], [`SyncTlsfEpochArena`], [`SyncSlabEpochArena`] and [`SyncHybridArena`] name
/// the seven combinations of engines with the default of everything else.
///
/// ```
/// use std::sync::Arc;
/// use rarena_allocator::mem::{Options, SyncHybridArena};
/// # use rarena_allocator::mem::InitError;
///
/// let arena = Arc::new(SyncHybridArena::try_new(Options::new())?);
/// let mut squares = Vec::new_in(arena.clone());
/// squares.extend((0..100_u64).map(|n| n * n));
/// // Another thread can free the block. It goes back to the shard that it came from.
/// std::thread::spawn(move || assert_eq!(squares[9], 81)).join().unwrap();
/// # Ok::<(), InitError>(())
/// ```
///
/// Every thread allocates in a shard of its own, as long as there is one, so threads do not wait for
/// each other. [`SyncOptions`](super::SyncOptions) says how many there are.
///
/// Its blocks stay where they are if the arena moves. Dropping an arena with a live block keeps the
/// memory of the arena for ever, and [`losses`](super::losses) counts it.
pub struct SyncArena<'a, C: Config = Hybrid> {
  cell: SyncCell<'a, C>,
}

/// A [`SyncArena`] for small objects of fixed sizes.
pub type SyncSlabArena<'a> = SyncArena<'a, Slab>;
/// A [`SyncArena`] for blocks of any size.
pub type SyncTlsfArena<'a> = SyncArena<'a, Tlsf>;
/// A [`SyncArena`] that hands out one block after the other, and reuses whole chunks.
pub type SyncEpochArena<'a> = SyncArena<'a, Epoch>;
/// A [`SyncArena`] for small objects and for larger ones.
pub type SyncSlabTlsfArena<'a> = SyncArena<'a, SlabTlsf>;
/// A [`SyncArena`] for blocks of any size, with an [epoch view](SyncArena::epoch).
pub type SyncTlsfEpochArena<'a> = SyncArena<'a, TlsfEpoch>;
/// A [`SyncArena`] for small objects, with an [epoch view](SyncArena::epoch).
pub type SyncSlabEpochArena<'a> = SyncArena<'a, SlabEpoch>;
/// A [`SyncArena`] with all three engines.
pub type SyncHybridArena<'a> = SyncArena<'a, Hybrid>;

impl<C: Config> SyncArena<'static, C> {
  /// Makes an arena with memory of its own.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    SyncCell::<C>::validate(&opts, true)?;
    let region = Region::try_new(opts.memory(), granule_size(C::GRANULE_SHIFT))?;
    let cell = SyncCell::build(region, opts)?;
    Ok(Self { cell })
  }

  /// Checks what [`try_new`](Self::try_new) checks, and says how much memory the arena would take. It
  /// asks nobody for any.
  ///
  /// If explicit huge pages are missing then, and the options allow ordinary ones, the arena can be
  /// smaller.
  pub fn footprint(opts: &Options) -> Result<Footprint, InitError> {
    const { assert_config::<C>() };
    SyncCell::<C>::footprint(opts, size_of::<Self>())
  }
}

impl<'a, C: Config> SyncArena<'a, C> {
  /// Makes an arena in the memory of `buf`, which it borrows for as long as it lives.
  ///
  /// The slice decides about the capacity. The arena begins and ends at a multiple of a granule inside
  /// it. Locked memory and huge pages are for arenas with memory of their own.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    SyncCell::<C>::validate(&opts, false)?;
    let region = Region::try_from_slice(buf, granule_size(C::GRANULE_SHIFT))?;
    let cell = SyncCell::build(region, opts)?;
    Ok(Self { cell })
  }

  /// The addresses of the arena's memory.
  #[inline]
  pub fn bounds(&self) -> Range<usize> {
    let start = self.cell.usable_base.addr().get();
    start..start + self.cell.region_usable_len
  }

  /// The start of the arena's memory. The pointer may be used for all of it, so it is the way from an
  /// offset to a pointer and back.
  ///
  /// The memory behind it belongs to the blocks that the arena has given out, and to the arena.
  #[inline]
  pub fn base(&self) -> NonNull<u8> {
    self.cell.usable_base
  }

  /// Whether `ptr` points into the arena's memory. A block that came from the global allocator does
  /// not.
  #[inline]
  pub fn contains(&self, ptr: *const u8) -> bool {
    self.cell.in_region(ptr.addr())
  }

  /// What the arena holds at the moment, and the metrics if it has any. Other threads can change it
  /// while this one counts.
  pub fn stats(&self) -> ArenaStats {
    self.cell.stats()
  }

  /// The rare events since the last call. This call sets their counts back to zero.
  pub fn take_diagnostics(&self) -> DiagnosticsSnapshot {
    self.cell.take_diagnostics()
  }

  /// Gives cached memory that no block needs back to the pool of the arena, and on demand to the
  /// system.
  pub fn purge(&self, mode: PurgeMode) -> PurgeReport {
    self.cell.purge(mode)
  }

  /// Destroys the arena if none of its blocks is live. Otherwise it comes back with their number.
  ///
  /// Dropping an arena with a live block keeps its memory for ever: the arena cannot tell anybody.
  #[allow(
    clippy::result_large_err,
    reason = "the arena comes back by value, as it went in"
  )]
  pub fn try_destroy(mut self) -> Result<(), Busy<Self>> {
    let live_allocs = self.cell.drain_and_count_live();
    if live_allocs != 0 {
      return Err(Busy::new(live_allocs, self));
    }
    Ok(())
  }

  /// Empties the whole arena, whatever its blocks were. A block that was forgotten goes with the rest.
  /// If there is one, an arena with [`zero_on_free`](super::MemoryOptions::zero_on_free) overwrites all
  /// of its memory.
  ///
  /// A `Box` or a collection cannot lose its block here: it borrows the arena, owns it, or keeps the count
  /// of the `Arc` above one. **A block that you have as a bare pointer ends here.** Do not use it any more,
  /// and do not free it. Blocks that came from the global allocator are not the arena's, and stay.
  pub fn reset(&mut self) {
    // SAFETY: The contract of `Allocator` (`core::alloc`, "Invalidating memory blocks") ends every block
    // of an allocator that is mutated through a public function with `&mut`. Another allocator that is
    // equivalent to this one would be a borrow, or a second `Arc`, and then nobody has this `&mut`.
    unsafe { self.cell.reset() };
  }

  /// Changes how many empty pages each shard keeps for each size class, and returns the old number.
  /// What is above the new one goes back at once.
  pub fn set_slab_empty_page_cache_limit(&self, pages: usize) -> usize
  where
    C::Engines: HasSlab,
  {
    self.cell.set_slab_empty_page_cache_limit(pages)
  }

  /// Changes how many empty spans each shard keeps, and returns the old number. What is above the new
  /// one goes back at once.
  pub fn set_tlsf_empty_span_cache_limit(&self, spans: usize) -> usize
  where
    C::Engines: HasTlsf,
  {
    self.cell.set_tlsf_empty_span_cache_limit(spans)
  }

  /// The epoch engine of the arena, as an allocator of its own.
  // The bound stands on the method, or the compiler does not print the text of `HasEpoch`.
  #[inline]
  pub fn epoch(&self) -> EpochView<&Self>
  where
    C::Engines: HasEpoch,
  {
    EpochView::new(self)
  }

  /// Ends the epoch in every shard. The next block of each epoch engine begins a chunk, and the blocks
  /// before it stay valid.
  pub fn advance_epoch(&self)
  where
    C::Engines: HasEpoch,
  {
    self.cell.advance_epoch();
  }

  /// Makes the chunks of past epochs that have no live block ready for new ones.
  pub fn reset_idle_epochs(&self)
  where
    C::Engines: HasEpoch,
  {
    self.cell.reset_idle_epochs();
  }

  /// Empties the epoch engines of all shards, if none of their blocks is live. Otherwise they stay as
  /// they are.
  pub fn try_reset_epochs(&self) -> Result<(), Busy>
  where
    C::Engines: HasEpoch,
  {
    self.cell.try_reset_epochs()
  }
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads. Moving the arena
// preserves all live allocation addresses.
unsafe impl<C: Config> Allocator for SyncArena<'_, C> {
  allocator_methods!(.cell: allocate_impl, deallocate_impl, resize_impl; false);
}

impl<C: Config> sealed::Sealed for SyncArena<'_, C> {}
impl<C: Config> EpochAccess for SyncArena<'_, C>
where
  C::Engines: HasEpoch,
{
  #[inline(always)]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    self.cell.allocate_impl::<true>(layout, zeroed)
  }

  #[inline(always)]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
    // SAFETY: Forwarded unchanged.
    unsafe { self.cell.deallocate_impl(ptr, old) }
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
    unsafe { self.cell.resize_impl::<true>(ptr, old, new, kind) }
  }
}

const _: () = {
  const fn assert_traits<T: Send + Sync + UnwindSafe + RefUnwindSafe>() {}
  assert_traits::<SyncSlabArena<'static>>();
  assert_traits::<SyncTlsfArena<'static>>();
  assert_traits::<SyncEpochArena<'static>>();
  assert_traits::<SyncSlabTlsfArena<'static>>();
  assert_traits::<SyncTlsfEpochArena<'static>>();
  assert_traits::<SyncSlabEpochArena<'static>>();
  assert_traits::<SyncHybridArena<'static>>();
  assert_traits::<EpochView<&SyncHybridArena<'static>>>();
};

#[cfg(test)]
mod tests;
