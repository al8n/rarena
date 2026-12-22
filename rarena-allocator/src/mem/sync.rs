//! Sharded concurrent (`Send + Sync`) virtual-memory arenas, lock-free remote-free queues,
//! borrowed views, and `Arc`-backed shared handles.

mod lock;
mod pool;
mod shards;

use core::{
  alloc::{AllocError, Allocator, Layout},
  marker::PhantomData,
  mem::{MaybeUninit, align_of, size_of},
  panic::{RefUnwindSafe, UnwindSafe},
  ptr::{self, NonNull},
};
use std::alloc::Global;

#[cfg(all(loom, test))]
use loom::sync::Arc;
#[cfg(not(all(loom, test)))]
use std::sync::Arc;

use super::{
  config::{
    DefaultSlabClasses, DefaultTlsfProfile, FreeTracker, IntrusiveFreelist, SizeClassTable,
    TlsfProfile,
  },
  error::{DestroyError, InitError, ResetError},
  local::Resize,
  math::{
    bytes_to_granules_ceil, checked_align_up, granule_size, granules_to_bytes,
    meta_granules_for_descriptors,
  },
  options::{MemoryOptions, MetricsPolicy, NoMetrics, OomPolicy, Options, PurgeMode, ReturnError},
  region::Region,
  sealed,
  slab::SlabCore,
  stats::{
    ArenaStats, DiagnosticsSnapshot, EpochStats, MetricsSnapshot, MetricsTracker, PoolStats,
    PurgeReport, SlabStats, SyncStats, TlsfStats,
  },
  tlsf::CompositeTlsf,
};
use lock::{CachePad128, SyncLock};
use pool::{
  AtomicBool, AtomicPageMapEntry, AtomicPtr, AtomicU64, AtomicUsize, Ordering, SyncMetadataLayout,
  SyncPageOwner, lookup_dir_slot,
};
use shards::{
  PoolState, ShardAllocErr, SyncChunkMeta, SyncEpochShard, SyncPoolOps, SyncSlabShard,
  SyncTlsfShard, chunk_remote_frees,
};

// Sentinel offsets for the intrusive Vyukov MPSC remote-free queue.
// Every live allocation lies at offset >= metadata_reserved_bytes >= 4096 and < usable_len <= isize::MAX.
const REMOTE_NONE: usize = 0;
const REMOTE_STUB: usize = usize::MAX;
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
const fn rounded_huge_threshold(page_shift: u32, threshold: usize) -> usize {
  match checked_align_up(threshold, granule_size(page_shift)) {
    Some(rounded) => rounded,
    None => usize::MAX,
  }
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
      return Err(InitError::AllocationFailed);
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
  fn try_new(max_shards: u16) -> Result<Self, InitError> {
    let count = max_shards as usize;
    let states_bytes = count.checked_mul(128).ok_or(InitError::AllocationFailed)?;
    let total_size = 128usize
      .checked_add(states_bytes)
      .ok_or(InitError::AllocationFailed)?;
    let layout =
      Layout::from_size_align(total_size, 128).map_err(|_| InitError::AllocationFailed)?;
    let raw = alloc_raw(layout).ok_or(InitError::AllocationFailed)?;
    let header_ptr = raw.cast::<ShardPresenceHeader>();
    // SAFETY: `raw` is freshly allocated with 128-byte alignment and `total_size` bytes.
    unsafe {
      ptr::write(
        header_ptr.as_ptr(),
        ShardPresenceHeader {
          arena_alive: AtomicBool::new(true),
          ref_count: AtomicUsize::new(1),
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
    }
    drop(pref);
  }

  #[cfg(not(all(loom, test)))]
  #[derive(Clone, Copy)]
  struct FastTlsHint {
    arena_id: u64,
    shard_idx: u16,
    pagemap_gen: u32,
  }

  #[cfg(not(all(loom, test)))]
  impl FastTlsHint {
    const EMPTY: Self = Self {
      arena_id: 0,
      shard_idx: 0,
      pagemap_gen: 0,
    };
  }

  impl Drop for TlsShardCache {
    fn drop(&mut self) {
      #[cfg(not(all(loom, test)))]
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
    static SYNC_TLS_CACHE: TlsShardCache = TlsShardCache::new();
  }

  /// Explicitly runs TLS cache teardown on the current Loom thread before `thread::join`.
  ///
  /// Loom runs `loom::thread_local!` destructors at model end rather than on individual thread
  /// exit, so models testing thread-exit abandonment invoke this right before returning.
  #[cfg(all(loom, test))]
  pub(super) fn flush_current_thread_for_loom() {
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
    #[cfg(not(all(loom, test)))]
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
  #[inline]
  pub(super) fn bind_or_overflow(
    arena_id: u64,
    presence: &PresenceRef,
    max_shards: u16,
    overflow_counter: &AtomicU64,
  ) -> (u16, u32) {
    #[cfg(not(all(loom, test)))]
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
          #[cfg(not(all(loom, test)))]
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

    bind_slow(arena_id, presence, max_shards, overflow_counter)
  }

  #[cold]
  #[inline(never)]
  fn bind_slow(
    arena_id: u64,
    presence: &PresenceRef,
    max_shards: u16,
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
      return (max_shards, 1);
    };

    // Transfer `retained` into the TLS cache slot, moving any evicted entry onto the stack
    // before abandoning/dropping it outside TLS state.
    let new_ptr = retained.ptr;
    core::mem::forget(retained);

    let evicted = with_cache(|cache| {
      let tick = cache.clock.get().wrapping_add(1);
      cache.clock.set(tick);

      let mut target_idx = 0usize;
      let mut oldest_age = 0u32;
      for (idx, slot) in cache.slots.iter().enumerate() {
        if slot.arena_id.get() == 0 {
          target_idx = idx;
          break;
        }
        let age = tick.wrapping_sub(slot.last_use.get());
        if idx == 0 || age > oldest_age {
          oldest_age = age;
          target_idx = idx;
        }
      }
      let Some(slot) = cache.slots.get(target_idx) else {
        return Some((new_ptr, shard_idx, pagemap_gen, wrap_epoch));
      };
      let old_ptr = slot.presence.replace(Some(new_ptr));
      let old_shard = slot.shard_idx.replace(shard_idx);
      let old_gen = slot.pagemap_gen.replace(pagemap_gen);
      let old_wrap = slot.wrap_epoch.replace(wrap_epoch);
      slot.arena_id.set(arena_id);
      slot.last_use.set(tick);
      #[cfg(not(all(loom, test)))]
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
        #[cfg(not(all(loom, test)))]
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
    _overflow_counter: &AtomicU64,
  ) -> (u16, u32) {
    (max_shards, 1)
  }

  #[cfg(all(loom, test))]
  pub(super) fn flush_current_thread_for_loom() {}
}

/// Owner-exclusive shard payload guarded by `ShardSlot::lock`.
struct ShardInner<S, M> {
  remote_head: usize,
  drain_countdown: u16,
  engine: S,
  metrics: M,
}

/// 128-byte-aligned shard slot isolating the producer-contended `remote_tail` and `stub_next`
/// cache lines from `lock` and `ShardInner`.
///
/// `stub_next` deliberately resides outside `SyncLock<ShardInner<S, M>>` so holding `&mut
/// ShardInner` under `lock` never asserts exclusive aliasing over concurrent lock-free producer
/// stores to `stub_next`.
#[repr(C, align(128))]
struct ShardSlot<S, M> {
  remote_tail: CachePad128<AtomicUsize>,
  stub_next: CachePad128<AtomicUsize>,
  lock: SyncLock<ShardInner<S, M>>,
}

impl<S, M: Default> ShardSlot<S, M> {
  fn new(engine: S) -> Self {
    Self {
      remote_tail: CachePad128::new(AtomicUsize::new(REMOTE_STUB)),
      stub_next: CachePad128::new(AtomicUsize::new(REMOTE_NONE)),
      lock: SyncLock::new(ShardInner {
        remote_head: REMOTE_STUB,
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
  leaked: bool,
}

// SAFETY: `OwnedShards` owns a unique allocation of `Sync` `ShardSlot` elements.
unsafe impl<S: Send, M: Send> Send for OwnedShards<S, M> {}
// SAFETY: Shared references expose `&[ShardSlot<S, M>]`, whose elements synchronize internally.
unsafe impl<S: Send, M: Send> Sync for OwnedShards<S, M> {}

impl<S, M: Default> OwnedShards<S, M> {
  fn try_new(
    len: usize,
    mut make_engine: impl FnMut() -> Result<S, InitError>,
  ) -> Result<Self, InitError> {
    let layout = Layout::array::<ShardSlot<S, M>>(len).map_err(|_| InitError::AllocationFailed)?;
    let raw = alloc_raw(layout).ok_or(InitError::AllocationFailed)?;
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
    Ok(Self {
      ptr: base,
      len,
      leaked: false,
    })
  }

  #[inline]
  fn as_slice(&self) -> &[ShardSlot<S, M>] {
    // SAFETY: All `self.len` elements are initialized and live for `&self`.
    unsafe { core::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
  }

  #[inline]
  fn as_mut_slice(&mut self) -> &mut [ShardSlot<S, M>] {
    // SAFETY: Exclusive `&mut self` grants unique access to all `self.len` elements.
    unsafe { core::slice::from_raw_parts_mut(self.ptr.as_ptr(), self.len) }
  }

  #[inline]
  fn leak(&mut self) {
    self.leaked = true;
  }
}

impl<S, M> Drop for OwnedShards<S, M> {
  fn drop(&mut self) {
    if self.leaked {
      return;
    }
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

/// Bounded-stack ascending shard-barrier guard for `try_reset_all()`.
#[cfg(not(all(loom, test)))]
struct ShardPrefixLockGuard<'a, S, M> {
  shards: &'a [ShardSlot<S, M>],
  locked_count: usize,
}

#[cfg(not(all(loom, test)))]
impl<'a, S, M> ShardPrefixLockGuard<'a, S, M> {
  fn lock_all(shards: &'a [ShardSlot<S, M>]) -> Self {
    let mut guard = Self {
      shards,
      locked_count: 0,
    };
    for slot in shards {
      // SAFETY: Acquiring `shard[0..=max_shards]` in strictly ascending index order obeys the
      // global lock hierarchy; `Drop` releases every locked shard in reverse order.
      unsafe { slot.lock.raw_lock() };
      guard.locked_count += 1;
    }
    guard
  }

  #[inline]
  fn get(&self, idx: usize) -> Option<&ShardInner<S, M>> {
    let slot = self.shards.get(idx)?;
    if idx >= self.locked_count {
      return None;
    }
    // SAFETY: `idx < locked_count` guarantees this guard exclusively holds `slot.lock`.
    Some(unsafe { &*slot.lock.data_ptr() })
  }

  #[inline]
  fn get_mut(&mut self, idx: usize) -> Option<&mut ShardInner<S, M>> {
    let slot = self.shards.get(idx)?;
    if idx >= self.locked_count {
      return None;
    }
    // SAFETY: `idx < locked_count` and `&mut self` guarantee exclusive mutable access.
    Some(unsafe { &mut *slot.lock.data_ptr() })
  }
}

#[cfg(not(all(loom, test)))]
impl<S, M> Drop for ShardPrefixLockGuard<'_, S, M> {
  fn drop(&mut self) {
    for idx in (0..self.locked_count).rev() {
      if let Some(slot) = self.shards.get(idx) {
        // SAFETY: Matches the ascending `raw_lock` performed by `lock_all`.
        unsafe { slot.lock.raw_unlock() };
      }
    }
  }
}

#[cfg(all(loom, test))]
struct ShardPrefixLockGuard<'a, S, M> {
  guards: std::vec::Vec<lock::SyncLockGuard<'a, ShardInner<S, M>>>,
}

#[cfg(all(loom, test))]
impl<'a, S, M> ShardPrefixLockGuard<'a, S, M> {
  fn lock_all(shards: &'a [ShardSlot<S, M>]) -> Self {
    let mut guards = std::vec::Vec::with_capacity(shards.len());
    for slot in shards {
      guards.push(slot.lock.lock());
    }
    Self { guards }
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

#[cfg(all(loom, test))]
impl<S, M> Drop for ShardPrefixLockGuard<'_, S, M> {
  fn drop(&mut self) {
    while self.guards.pop().is_some() {}
  }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PopResult {
  Node(usize),
  Empty,
  Stalled,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DrainOutcome {
  Empty,
  Stalled,
}

#[inline(always)]
fn mpsc_node_next<S, M>(slot: &ShardSlot<S, M>, root: NonNull<u8>, raw_id: usize) -> &AtomicUsize {
  if raw_id == REMOTE_STUB {
    &slot.stub_next.0
  } else {
    let off = raw_id & !REMOTE_REALLOC_FLAG;
    // SAFETY: Every Slab/TLSF allocation has size >= size_of::<usize>(), alignment >=
    // align_of::<usize>(), and lies strictly inside `[metadata_reserved_bytes..usable_len)`.
    unsafe { &*root.byte_add(off).cast::<AtomicUsize>().as_ptr() }
  }
}

#[inline]
fn mpsc_push_user<S, M>(slot: &ShardSlot<S, M>, root: NonNull<u8>, raw_off: usize) {
  let off = raw_off & !REMOTE_REALLOC_FLAG;
  // SAFETY: Producer exclusively owns `[off .. off + size_of::<usize>())` prior to `swap`.
  // `ptr::write` compiles to a single relaxed store in production and initializes a fresh tracked
  // atomic object under Loom.
  unsafe {
    ptr::write(
      root.byte_add(off).cast::<AtomicUsize>().as_ptr(),
      AtomicUsize::new(REMOTE_NONE),
    );
  }
  let prev = slot.remote_tail.0.swap(raw_off, Ordering::AcqRel);
  mpsc_node_next(slot, root, prev).store(raw_off, Ordering::Release);
}

#[inline]
fn mpsc_push_stub<S, M>(slot: &ShardSlot<S, M>, root: NonNull<u8>) {
  slot.stub_next.0.store(REMOTE_NONE, Ordering::Relaxed);
  let prev = slot.remote_tail.0.swap(REMOTE_STUB, Ordering::AcqRel);
  mpsc_node_next(slot, root, prev).store(REMOTE_STUB, Ordering::Release);
}

/// Fast consumer pop that never touches `slot.remote_tail` and never re-pushes `REMOTE_STUB`.
///
/// Leaves at most one trailing sentinel node parked in `inner.remote_head` until another producer
/// links a successor or a full [`mpsc_pop`] runs on cache miss or maintenance.
#[inline]
fn mpsc_pop_fast<S, M>(
  slot: &ShardSlot<S, M>,
  inner: &mut ShardInner<S, M>,
  root: NonNull<u8>,
) -> Option<usize> {
  let mut head = inner.remote_head;
  let mut next = mpsc_node_next(slot, root, head).load(Ordering::Acquire);
  if head == REMOTE_STUB {
    if next == REMOTE_NONE {
      return None;
    }
    inner.remote_head = next;
    head = next;
    next = mpsc_node_next(slot, root, head).load(Ordering::Acquire);
  }
  if next != REMOTE_NONE {
    inner.remote_head = next;
    #[cfg(all(loom, test))]
    // SAFETY: `head` is detached from the queue and no producer may access it again.
    unsafe {
      ptr::drop_in_place(
        root
          .byte_add(head & !REMOTE_REALLOC_FLAG)
          .cast::<AtomicUsize>()
          .as_ptr(),
      );
    }
    Some(head)
  } else {
    None
  }
}

#[inline]
fn mpsc_pop<S, M>(
  slot: &ShardSlot<S, M>,
  inner: &mut ShardInner<S, M>,
  root: NonNull<u8>,
) -> PopResult {
  let mut head = inner.remote_head;
  let mut next = mpsc_node_next(slot, root, head).load(Ordering::Acquire);
  if head == REMOTE_STUB {
    if next == REMOTE_NONE {
      return if slot.remote_tail.0.load(Ordering::Acquire) == REMOTE_STUB {
        PopResult::Empty
      } else {
        PopResult::Stalled
      };
    }
    inner.remote_head = next;
    head = next;
    next = mpsc_node_next(slot, root, head).load(Ordering::Acquire);
  }
  if next != REMOTE_NONE {
    inner.remote_head = next;
    #[cfg(all(loom, test))]
    // SAFETY: `head` is detached from the queue and no producer may access it again.
    unsafe {
      ptr::drop_in_place(
        root
          .byte_add(head & !REMOTE_REALLOC_FLAG)
          .cast::<AtomicUsize>()
          .as_ptr(),
      );
    }
    return PopResult::Node(head);
  }
  let tail = slot.remote_tail.0.load(Ordering::Acquire);
  if head != tail {
    return PopResult::Stalled;
  }
  mpsc_push_stub(slot, root);
  next = mpsc_node_next(slot, root, head).load(Ordering::Acquire);
  if next != REMOTE_NONE {
    inner.remote_head = next;
    #[cfg(all(loom, test))]
    // SAFETY: `head` is detached from the queue and no producer may access it again.
    unsafe {
      ptr::drop_in_place(
        root
          .byte_add(head & !REMOTE_REALLOC_FLAG)
          .cast::<AtomicUsize>()
          .as_ptr(),
      );
    }
    PopResult::Node(head)
  } else {
    PopResult::Stalled
  }
}

/// Resettable atomic diagnostic event counters for concurrent arenas.
struct SyncDiagnostics {
  oom_events: AtomicU64,
  fallback_events: AtomicU64,
  hugepage_fallback_events: AtomicU64,
  purge_calls: AtomicU64,
  scavenge_calls: AtomicU64,
  shard_overflow_events: AtomicU64,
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

  fn take(&self) -> DiagnosticsSnapshot {
    DiagnosticsSnapshot {
      oom_events: self.oom_events.swap(0, Ordering::AcqRel),
      fallback_events: self.fallback_events.swap(0, Ordering::AcqRel),
      hugepage_fallback_events: self.hugepage_fallback_events.swap(0, Ordering::AcqRel),
      purge_calls: self.purge_calls.swap(0, Ordering::AcqRel),
      reentry_rejected_events: 0,
      scavenge_calls: self.scavenge_calls.swap(0, Ordering::AcqRel),
      shard_overflow_events: self.shard_overflow_events.swap(0, Ordering::AcqRel),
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

/// Sealed per-shard engine dispatch implemented by each of the 7 concurrent engine combinations.
#[doc(hidden)]
pub trait SyncShardOps<P: SyncPoolOps>: Send {
  #[inline(always)]
  fn try_alloc_slab_cached(
    &mut self,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    Err(ShardAllocErr::NotEligible)
  }

  #[inline(always)]
  fn alloc_slab_fresh(
    &mut self,
    _pool_lock: &SyncLock<P>,
    _pagemap_gen: u32,
    _shard_idx: u16,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    Err(ShardAllocErr::NotEligible)
  }

  #[inline(always)]
  fn try_alloc_tlsf_cached(
    &mut self,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    Err(ShardAllocErr::NotEligible)
  }

  #[inline(always)]
  fn alloc_tlsf_fresh(
    &mut self,
    _pool_lock: &SyncLock<P>,
    _pagemap_gen: u32,
    _shard_idx: u16,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    Err(ShardAllocErr::NotEligible)
  }

  #[inline(always)]
  fn alloc_epoch(
    &mut self,
    _pool_lock: &SyncLock<P>,
    _next_gen: &AtomicU64,
    _pagemap_gen: u32,
    _shard_idx: u16,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    Err(ShardAllocErr::NotEligible)
  }

  /// # Safety
  /// `pid` names a live slab page owned by this shard containing `addr`.
  #[inline(always)]
  unsafe fn dealloc_slab(
    &mut self,
    _pool_lock: &SyncLock<P>,
    _cache_limit: &AtomicUsize,
    _pid: u32,
    _addr: usize,
  ) -> usize {
    0
  }

  /// # Safety
  /// `id` names a live TLSF span owned by this shard containing `addr`.
  #[inline(always)]
  unsafe fn dealloc_tlsf(
    &mut self,
    _pool_lock: &SyncLock<P>,
    _cache_limit: &AtomicUsize,
    _id: u32,
    _addr: usize,
  ) -> usize {
    0
  }

  /// # Safety
  /// `addr` lies in this shard's active epoch chunk when returning `Some(_)`.
  #[inline(always)]
  unsafe fn try_dealloc_epoch_active(&mut self, _addr: usize, _old: Layout) -> Option<bool> {
    None
  }

  /// # Safety
  /// `id` names an inactive live epoch chunk owned by this shard containing `addr`.
  #[inline(always)]
  unsafe fn dealloc_epoch_inactive(
    &mut self,
    _pool_lock: &SyncLock<P>,
    _id: u32,
    _addr: usize,
    _old: Layout,
  ) {
  }

  /// # Safety
  /// `pid` names a live slab page owned by this shard containing `addr`.
  #[inline(always)]
  unsafe fn live_slab_phys_len(&self, _pid: u32) -> usize {
    0
  }

  /// # Safety
  /// `addr` names a live TLSF allocation owned by this shard.
  #[inline(always)]
  unsafe fn live_tlsf_phys_len(&self, _addr: usize) -> usize {
    0
  }

  /// # Safety
  /// `pid` names a live slab page owned by this shard containing `addr` fitting `old`.
  #[inline(always)]
  unsafe fn resize_slab_in_place(
    &self,
    _pid: u32,
    _addr: usize,
    _old: Layout,
    _new: Layout,
    _grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    None
  }

  /// # Safety
  /// `addr` names a live TLSF allocation owned by this shard fitting `old`.
  #[inline(always)]
  unsafe fn resize_tlsf_in_place(
    &mut self,
    _addr: usize,
    _old: Layout,
    _new: Layout,
    _kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    None
  }

  /// # Safety
  /// `addr` names a live epoch allocation owned by this shard fitting `old`.
  #[inline(always)]
  unsafe fn resize_epoch_in_place(
    &mut self,
    _addr: usize,
    _old: Layout,
    _new: Layout,
    _grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    None
  }

  fn trim_slab_empty(&mut self, _pool_lock: &SyncLock<P>, _limit: usize) -> usize {
    0
  }

  fn trim_tlsf_empty(&mut self, _pool_lock: &SyncLock<P>, _limit: usize) -> usize {
    0
  }

  fn epoch_advance(&mut self, _pool_lock: &SyncLock<P>) {}

  fn epoch_reset_idle(&mut self, _pool_lock: &SyncLock<P>) {}

  fn epoch_commit_reset_all(&mut self, _pool_lock: &SyncLock<P>, _abandoned: bool) {}

  fn epoch_purge_active(&mut self, _pool_lock: &SyncLock<P>) -> usize {
    0
  }

  fn epoch_scavenge_all(&mut self, _pool_lock: &SyncLock<P>) -> usize {
    0
  }

  fn epoch_sweep_all(&mut self, _pool_lock: &SyncLock<P>) {}

  fn slab_live_allocs(&self) -> usize {
    0
  }

  fn tlsf_live_allocs(&self) -> usize {
    0
  }

  fn epoch_live_allocs(&self) -> usize {
    0
  }

  fn is_completely_empty_and_quiescent(&self) -> bool;

  fn accumulate_slab_stats(&self, _out: &mut SlabStats) {}
  fn accumulate_tlsf_stats(&self, _out: &mut TlsfStats) {}
  fn accumulate_epoch_stats(&self, _out: &mut EpochStats) -> usize {
    0
  }
}

/// Internal per-arena configuration trait implemented by the 7 `Sync*Inner` types.
#[doc(hidden)]
pub trait SyncBackend: Sized + Send + Sync + UnwindSafe + RefUnwindSafe {
  const PAGE_SHIFT: u32;
  const DIRECTORIES: usize;
  const FALLBACK_GLOBAL: bool;
  const HAS_SLAB: bool;
  const HAS_TLSF: bool;
  const HAS_EPOCH: bool;
  const HAS_HUGE: bool;
  const SLAB_CLASS_COUNT: usize;

  type Metrics: MetricsPolicy;
  type Pool: SyncPoolOps;
  type Shard: SyncShardOps<Self::Pool>;

  fn region(&self) -> &Region<'_>;
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError>;
  fn leak_backing(&mut self);
}

/// Internal marker for slab-bearing concurrent backends.
#[doc(hidden)]
pub trait SyncSlabOps {}

/// Internal marker for TLSF-bearing concurrent backends.
#[doc(hidden)]
pub trait SyncTlsfOps {}

/// Internal marker for epoch-bearing concurrent backends.
#[doc(hidden)]
pub trait SyncEpochOps {}

/// Sealed concurrent arena implementation shared by owned arenas, borrowed views, and `Arc`
/// handles.
pub trait SyncArenaBackend: sealed::Sealed + SyncBackend {}

/// Sealed concurrent arena implementation supporting slab empty-page cache-limit tuning.
pub trait SyncSlabBackend: SyncArenaBackend + SyncSlabOps {}

/// Sealed concurrent arena implementation supporting TLSF empty-span cache-limit tuning.
pub trait SyncTlsfBackend: SyncArenaBackend + SyncTlsfOps {}

/// Sealed concurrent arena implementation supporting epoch control operations.
pub trait SyncEpochBackend: SyncArenaBackend + SyncEpochOps {}

/// Shared concurrent arena core holding the backing region, atomic `PageMap`, per-shard slots,
/// coalesced scavenge lock, shared granule pool, and optional metrics.
pub(crate) struct SyncCell<A: SyncArenaBackend> {
  arena_id: u64,
  region_root_addr: usize,
  region_usable_len: usize,
  usable_base: NonNull<u8>,
  metadata_reserved_bytes: usize,
  num_data_granules: u32,
  max_shards: u16,
  remote_drain_batch: u16,
  scavenge_on_oom: bool,
  zero_on_free: bool,
  huge_direct_threshold: usize,
  pagemap: NonNull<AtomicU64>,
  epoch_dir: Option<NonNull<AtomicPtr<u8>>>,
  presence: PresenceRef,
  shards: OwnedShards<A::Shard, <A::Metrics as MetricsPolicy>::Storage>,
  scavenge_lock: CachePad128<SyncLock<u64>>,
  scavenge_completed: CachePad128<AtomicU64>,
  pool: CachePad128<SyncLock<A::Pool>>,
  slab_empty_page_cache_limit: AtomicUsize,
  tlsf_empty_span_cache_limit: AtomicUsize,
  next_epoch_generation: AtomicU64,
  huge_live_allocs: CachePad128<AtomicUsize>,
  fallback_live_allocs: CachePad128<AtomicUsize>,
  global_metrics: <<A::Metrics as MetricsPolicy>::Storage as MetricsTracker>::GlobalSync,
  diagnostics: SyncDiagnostics,
  backend: A,
}

// SAFETY: Every field of `SyncCell<A>` synchronizes access internally via atomics or locks in
// strict global lock order (`scavenge_lock < shard[0..=max_shards].lock < pool.lock`).
unsafe impl<A: SyncArenaBackend> Send for SyncCell<A> {}
// SAFETY: Every shared operation on `&SyncCell<A>` is thread-safe and lock-order sound.
unsafe impl<A: SyncArenaBackend> Sync for SyncCell<A> {}
// All operations on `SyncCell<A>` are non-unwinding and never hold locks across external calls.
impl<A: SyncArenaBackend> UnwindSafe for SyncCell<A> {}
impl<A: SyncArenaBackend> RefUnwindSafe for SyncCell<A> {}

impl<A: SyncArenaBackend> Drop for SyncCell<A> {
  fn drop(&mut self) {
    let (live_allocs, any_stalled) = self.drain_and_count_live();
    let can_destroy = live_allocs == 0 && !any_stalled;
    self
      .presence
      .header()
      .arena_alive
      .store(false, Ordering::Release);

    if can_destroy {
      #[cfg(rarena_asan_poison)]
      if self.backend.region().is_owned() {
        // SAFETY: Exclusive last-owner teardown with zero live allocations restores accessibility
        // before `Region::drop` checks shadow state and releases the backing.
        unsafe { super::granule::restore(self.usable_base, self.region_usable_len) };
      }

      #[cfg(all(loom, test))]
      // SAFETY: Exclusive last-owner teardown with zero live allocations drops Loom atomics before
      // `Region::drop` frees the backing storage.
      unsafe {
        self.pool.0.get_mut().drop_loom_atomics();
      }
    } else {
      self.backend.leak_backing();
      if any_stalled {
        // Conservatively retain shard slots if an external producer left a queue mid-push.
        self.shards.leak();
      }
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

impl<A: SyncArenaBackend> SyncCell<A> {
  const METRICS_ENABLED: bool = <A::Metrics as MetricsPolicy>::ENABLED;
  const FALLBACK_GLOBAL: bool = A::FALLBACK_GLOBAL;

  #[allow(clippy::too_many_arguments)]
  fn build(
    mut backend: A,
    opts: Options,
    min_data_granules: usize,
    slab_dir_idx: Option<usize>,
    tlsf_dir_idx: Option<usize>,
    epoch_dir_idx: Option<usize>,
    make_shard: impl Fn(
      Option<NonNull<AtomicPtr<u8>>>,
      Option<NonNull<AtomicPtr<u8>>>,
      Option<NonNull<AtomicPtr<u8>>>,
      NonNull<AtomicU64>,
      NonNull<u8>,
      usize,
      u32,
      usize,
      bool,
    ) -> Result<A::Shard, InitError>,
  ) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let usable_len = backend.region().usable_len;
    let layout = SyncMetadataLayout::new(A::PAGE_SHIFT, usable_len, A::DIRECTORIES)?;
    if (layout.num_data_granules() as usize) < min_data_granules {
      return Err(InitError::CapacityTooSmall);
    }

    backend.initialize_region(layout.metadata_reserved_bytes, opts.memory())?;
    let usable_base = backend.region().usable_base;
    let region_root_addr = usable_base.addr().get();
    let hugepage_fallback = backend.region().hugepage_fallback;
    #[cfg(rarena_asan_poison)]
    let poison = backend.region().is_owned();
    #[cfg(not(rarena_asan_poison))]
    let poison = false;

    // SAFETY: Capacity was validated and `[0..metadata_reserved_bytes)` was just zeroed.
    let (pool_state, pagemap, slab_dir, tlsf_dir, epoch_dir) = match unsafe {
      A::Pool::build_pool(
        usable_base,
        layout,
        slab_dir_idx,
        tlsf_dir_idx,
        epoch_dir_idx,
        #[cfg(rarena_asan_poison)]
        poison,
      )
    } {
      Ok(built) => built,
      Err(err) => {
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_sync_init_err(backend.region());
        return Err(err);
      }
    };
    let num_data_granules = layout.num_data_granules();
    let metadata_reserved_bytes = layout.metadata_reserved_bytes;

    let max_shards = opts.sync().max_shards();
    let total_shards = (max_shards as usize) + 1;

    let arena_id = match alloc_arena_id() {
      Ok(id) => id,
      Err(err) => {
        #[cfg(all(loom, test))]
        {
          let mut pool_state = pool_state;
          // SAFETY: Initialization rollback prior to publication.
          unsafe { pool_state.drop_loom_atomics() };
        }
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_sync_init_err(backend.region());
        return Err(err);
      }
    };

    let presence = match PresenceRef::try_new(max_shards) {
      Ok(p) => p,
      Err(err) => {
        #[cfg(all(loom, test))]
        {
          let mut pool_state = pool_state;
          // SAFETY: Initialization rollback prior to publication.
          unsafe { pool_state.drop_loom_atomics() };
        }
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_sync_init_err(backend.region());
        return Err(err);
      }
    };

    let shards = match OwnedShards::try_new(total_shards, || {
      make_shard(
        slab_dir,
        tlsf_dir,
        epoch_dir,
        pagemap,
        usable_base,
        metadata_reserved_bytes,
        num_data_granules,
        usable_len,
        poison,
      )
    }) {
      Ok(s) => s,
      Err(err) => {
        #[cfg(all(loom, test))]
        {
          let mut pool_state = pool_state;
          // SAFETY: Initialization rollback prior to publication.
          unsafe { pool_state.drop_loom_atomics() };
        }
        #[cfg(rarena_asan_poison)]
        unpoison_owned_on_sync_init_err(backend.region());
        return Err(err);
      }
    };

    Ok(Self {
      arena_id,
      region_root_addr,
      region_usable_len: usable_len,
      usable_base,
      metadata_reserved_bytes,
      num_data_granules,
      max_shards,
      remote_drain_batch: opts.sync().remote_drain_batch(),
      scavenge_on_oom: opts.sync().scavenge_on_oom(),
      zero_on_free: opts.memory().zero_on_free(),
      huge_direct_threshold: rounded_huge_threshold(
        A::PAGE_SHIFT,
        opts.tlsf().huge_direct_threshold(),
      ),
      pagemap,
      epoch_dir,
      presence,
      shards,
      scavenge_lock: CachePad128::new(SyncLock::new(0)),
      scavenge_completed: CachePad128::new(AtomicU64::new(0)),
      pool: CachePad128::new(SyncLock::new(pool_state)),
      slab_empty_page_cache_limit: AtomicUsize::new(opts.slab().empty_page_cache_limit()),
      tlsf_empty_span_cache_limit: AtomicUsize::new(opts.tlsf().empty_span_cache_limit()),
      next_epoch_generation: AtomicU64::new(1),
      huge_live_allocs: CachePad128::new(AtomicUsize::new(0)),
      fallback_live_allocs: CachePad128::new(AtomicUsize::new(0)),
      global_metrics: <<<A::Metrics as MetricsPolicy>::Storage as MetricsTracker>::GlobalSync>::new(
      ),
      diagnostics: SyncDiagnostics::new(hugepage_fallback),
      backend,
    })
  }

  #[inline(always)]
  fn in_region(&self, addr: usize) -> bool {
    addr.wrapping_sub(self.region_root_addr) < self.region_usable_len
  }

  #[inline(always)]
  fn load_pagemap_for_off(&self, off: usize) -> Option<(u32, AtomicPageMapEntry)> {
    let g = off.checked_sub(self.metadata_reserved_bytes)? >> A::PAGE_SHIFT;
    if g >= self.num_data_granules as usize {
      return None;
    }
    // SAFETY: `g < num_data_granules` indexes an initialized operational `AtomicU64`.
    let raw = unsafe { &*self.pagemap.as_ptr().add(g) }.load(Ordering::Acquire);
    Some((g as u32, AtomicPageMapEntry(raw)))
  }

  #[inline(always)]
  fn bind_shard(&self) -> (u16, u32) {
    tls_binding::bind_or_overflow(
      self.arena_id,
      &self.presence,
      self.max_shards,
      &self.diagnostics.shard_overflow_events,
    )
  }

  #[inline(always)]
  fn tls_peek_matches(&self, owner_shard: u16, pagemap_gen: u32) -> bool {
    tls_binding::peek_matches(self.arena_id, owner_shard, pagemap_gen, self.max_shards)
  }

  #[inline]
  fn recycle_remote_node(
    &self,
    inner: &mut ShardInner<A::Shard, <A::Metrics as MetricsPolicy>::Storage>,
    raw_off: usize,
  ) {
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
      Some(SyncPageOwner::SmallSlab { desc_id, .. }) if A::HAS_SLAB => {
        // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by this shard.
        unsafe {
          inner.engine.dealloc_slab(
            &self.pool.0,
            &self.slab_empty_page_cache_limit,
            desc_id,
            addr,
          )
        }
      }
      Some(SyncPageOwner::TlsfSpan { desc_id, .. }) if A::HAS_TLSF => {
        // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by this shard.
        unsafe {
          inner.engine.dealloc_tlsf(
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

  /// Opportunistically drains up to `limit` linked nodes without touching `remote_tail` or
  /// re-pushing `REMOTE_STUB`.
  #[inline(never)]
  fn drain_remote_fast(
    &self,
    slot: &ShardSlot<A::Shard, <A::Metrics as MetricsPolicy>::Storage>,
    inner: &mut ShardInner<A::Shard, <A::Metrics as MetricsPolicy>::Storage>,
    limit: usize,
  ) {
    if !(A::HAS_SLAB || A::HAS_TLSF) {
      return;
    }
    let mut drained = 0usize;
    while drained < limit {
      let Some(raw_off) = mpsc_pop_fast(slot, inner, self.usable_base) else {
        break;
      };
      drained += 1;
      self.recycle_remote_node(inner, raw_off);
    }
  }

  /// Drains up to `limit` nodes (`usize::MAX` for full drain) from `slot`'s MPSC remote-free queue.
  fn drain_remote(
    &self,
    slot: &ShardSlot<A::Shard, <A::Metrics as MetricsPolicy>::Storage>,
    inner: &mut ShardInner<A::Shard, <A::Metrics as MetricsPolicy>::Storage>,
    limit: usize,
  ) -> DrainOutcome {
    if !(A::HAS_SLAB || A::HAS_TLSF) {
      return DrainOutcome::Empty;
    }
    inner.drain_countdown = self.remote_drain_batch.saturating_sub(1);
    let mut drained = 0usize;
    while drained < limit {
      match mpsc_pop(slot, inner, self.usable_base) {
        PopResult::Empty => return DrainOutcome::Empty,
        PopResult::Stalled => return DrainOutcome::Stalled,
        PopResult::Node(raw_off) => {
          drained += 1;
          self.recycle_remote_node(inner, raw_off);
        }
      }
    }
    DrainOutcome::Empty
  }

  /// Coalesced cross-shard scavenge pass serialized by Level-0 `scavenge_lock`.
  ///
  /// Must be called with ZERO shard locks and ZERO `pool.lock` held.
  #[cold]
  #[inline(never)]
  fn scavenge_all_shards(&self, seen_epoch: u64) {
    let mut guard = self.scavenge_lock.0.lock();
    if *guard != seen_epoch {
      return;
    }
    self.diagnostics.record_scavenge();
    let shards = self.shards.as_slice();
    for (i, slot) in shards.iter().enumerate() {
      let mut inner = slot.lock.lock();
      if i < self.max_shards as usize
        && let Some(state_word) = self.presence.state(i as u16)
      {
        let cur = state_word.load(Ordering::Acquire);
        if unpack_presence_state(cur) == SHARD_STATE_ABANDONED {
          let pm_gen = unpack_presence_gen(cur);
          let wrap = unpack_presence_wrap_epoch(cur);
          let reaping = pack_presence_word(SHARD_STATE_REAPING, pm_gen, wrap);
          if state_word
            .compare_exchange(cur, reaping, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
          {
            let drain = self.drain_remote(slot, &mut inner, usize::MAX);
            if A::HAS_SLAB {
              let _ = inner.engine.trim_slab_empty(&self.pool.0, 0);
            }
            if A::HAS_TLSF {
              let _ = inner.engine.trim_tlsf_empty(&self.pool.0, 0);
            }
            if A::HAS_EPOCH {
              let _ = inner.engine.epoch_scavenge_all(&self.pool.0);
            }
            let quiescent =
              drain == DrainOutcome::Empty && inner.engine.is_completely_empty_and_quiescent();
            let next_word = if quiescent {
              self.presence.next_free_or_exhausted(pm_gen, wrap)
            } else {
              pack_presence_word(SHARD_STATE_ABANDONED, pm_gen, wrap)
            };
            state_word.store(next_word, Ordering::Release);
            continue;
          }
        }
      }
      let _ = self.drain_remote(slot, &mut inner, usize::MAX);
      if A::HAS_SLAB {
        let _ = inner.engine.trim_slab_empty(&self.pool.0, 0);
      }
      if A::HAS_TLSF {
        let _ = inner.engine.trim_tlsf_empty(&self.pool.0, 0);
      }
      if A::HAS_EPOCH {
        let _ = inner.engine.epoch_scavenge_all(&self.pool.0);
      }
    }
    let next = guard.wrapping_add(1);
    *guard = next;
    self.scavenge_completed.0.store(next, Ordering::Release);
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
    let mut scavenged = false;

    if !EPOCH_VIEW && A::HAS_HUGE && layout.size() >= self.huge_direct_threshold {
      let res = {
        let mut pool = self.pool.0.lock();
        pool.alloc_huge(layout, zeroed)
      };
      if let Ok(block) = res {
        self.huge_live_allocs.0.fetch_add(1, Ordering::Relaxed);
        if RECORD_ALLOC && Self::METRICS_ENABLED {
          self
            .global_metrics
            .record_global_region_alloc(layout.size(), block.len());
        }
        return Ok(block);
      }
      if self.scavenge_on_oom {
        let seen = self.scavenge_completed.0.load(Ordering::Acquire);
        self.scavenge_all_shards(seen);
        scavenged = true;
        let retry = {
          let mut pool = self.pool.0.lock();
          pool.alloc_huge(layout, zeroed)
        };
        if let Ok(block) = retry {
          self.huge_live_allocs.0.fetch_add(1, Ordering::Relaxed);
          if RECORD_ALLOC && Self::METRICS_ENABLED {
            self
              .global_metrics
              .record_global_region_alloc(layout.size(), block.len());
          }
          return Ok(block);
        }
      }
    }

    let (shard_idx, pagemap_gen) = match bound_shard {
      Some(s) => s,
      None => self.bind_shard(),
    };
    let shards = self.shards.as_slice();
    let Some(slot) = shards.get(shard_idx as usize) else {
      return Err(AllocError);
    };

    loop {
      let mut inner = slot.lock.lock();
      if (A::HAS_SLAB || A::HAS_TLSF) && self.remote_drain_batch != 0 {
        if inner.drain_countdown == 0 {
          inner.drain_countdown = self.remote_drain_batch - 1;
          self.drain_remote_fast(slot, &mut inner, self.remote_drain_batch as usize);
        } else {
          inner.drain_countdown -= 1;
        }
      }

      if EPOCH_VIEW || (!A::HAS_SLAB && !A::HAS_TLSF && A::HAS_EPOCH) {
        match inner.engine.alloc_epoch(
          &self.pool.0,
          &self.next_epoch_generation,
          pagemap_gen,
          shard_idx,
          layout,
          zeroed,
        ) {
          Ok(block) => {
            if RECORD_ALLOC && Self::METRICS_ENABLED {
              inner
                .metrics
                .record_region_alloc(layout.size(), block.len());
              self.global_metrics.add_live(block.len());
            }
            return Ok(block);
          }
          Err(ShardAllocErr::NotEligible) => return Err(AllocError),
          Err(ShardAllocErr::PoolExhausted) => {
            if self.scavenge_on_oom && !scavenged {
              let seen = self.scavenge_completed.0.load(Ordering::Acquire);
              drop(inner);
              self.scavenge_all_shards(seen);
              scavenged = true;
              continue;
            }
            return Err(AllocError);
          }
        }
      }

      let mut pool_exhausted = false;
      if A::HAS_SLAB {
        match inner.engine.try_alloc_slab_cached(layout, zeroed) {
          Ok(block) => {
            if RECORD_ALLOC && Self::METRICS_ENABLED {
              inner
                .metrics
                .record_region_alloc(layout.size(), block.len());
              self.global_metrics.add_live(block.len());
            }
            return Ok(block);
          }
          Err(ShardAllocErr::NotEligible) => {}
          Err(ShardAllocErr::PoolExhausted) => {
            let _ = self.drain_remote(slot, &mut inner, usize::MAX);
            match inner.engine.try_alloc_slab_cached(layout, zeroed) {
              Ok(block) => {
                if RECORD_ALLOC && Self::METRICS_ENABLED {
                  inner
                    .metrics
                    .record_region_alloc(layout.size(), block.len());
                  self.global_metrics.add_live(block.len());
                }
                return Ok(block);
              }
              Err(ShardAllocErr::NotEligible) => {}
              Err(ShardAllocErr::PoolExhausted) => {
                match inner.engine.alloc_slab_fresh(
                  &self.pool.0,
                  pagemap_gen,
                  shard_idx,
                  layout,
                  zeroed,
                ) {
                  Ok(block) => {
                    if RECORD_ALLOC && Self::METRICS_ENABLED {
                      inner
                        .metrics
                        .record_region_alloc(layout.size(), block.len());
                      self.global_metrics.add_live(block.len());
                    }
                    return Ok(block);
                  }
                  Err(ShardAllocErr::NotEligible) => {}
                  Err(ShardAllocErr::PoolExhausted) => {
                    if self.scavenge_on_oom && !scavenged {
                      let seen = self.scavenge_completed.0.load(Ordering::Acquire);
                      drop(inner);
                      self.scavenge_all_shards(seen);
                      scavenged = true;
                      continue;
                    }
                    pool_exhausted = true;
                  }
                }
              }
            }
          }
        }
      }

      if A::HAS_TLSF {
        match inner.engine.try_alloc_tlsf_cached(layout, zeroed) {
          Ok(block) => {
            if RECORD_ALLOC && Self::METRICS_ENABLED {
              inner
                .metrics
                .record_region_alloc(layout.size(), block.len());
              self.global_metrics.add_live(block.len());
            }
            return Ok(block);
          }
          Err(_) => {
            let _ = self.drain_remote(slot, &mut inner, usize::MAX);
            if let Ok(block) = inner.engine.try_alloc_tlsf_cached(layout, zeroed) {
              if RECORD_ALLOC && Self::METRICS_ENABLED {
                inner
                  .metrics
                  .record_region_alloc(layout.size(), block.len());
                self.global_metrics.add_live(block.len());
              }
              return Ok(block);
            }
            match inner.engine.alloc_tlsf_fresh(
              &self.pool.0,
              pagemap_gen,
              shard_idx,
              layout,
              zeroed,
            ) {
              Ok(block) => {
                if RECORD_ALLOC && Self::METRICS_ENABLED {
                  inner
                    .metrics
                    .record_region_alloc(layout.size(), block.len());
                  self.global_metrics.add_live(block.len());
                }
                return Ok(block);
              }
              Err(ShardAllocErr::NotEligible) => return Err(AllocError),
              Err(ShardAllocErr::PoolExhausted) => {
                if self.scavenge_on_oom && !scavenged {
                  let seen = self.scavenge_completed.0.load(Ordering::Acquire);
                  drop(inner);
                  self.scavenge_all_shards(seen);
                  scavenged = true;
                  continue;
                }
                return Err(AllocError);
              }
            }
          }
        }
      }

      if pool_exhausted && self.scavenge_on_oom && !scavenged {
        let seen = self.scavenge_completed.0.load(Ordering::Acquire);
        drop(inner);
        self.scavenge_all_shards(seen);
        scavenged = true;
        continue;
      }
      return Err(AllocError);
    }
  }

  /// Internal raw allocation helper trying region view first, then `Global` if `FALLBACK_GLOBAL`
  /// (with zero locks held).
  #[inline]
  fn allocate_raw_view<const EPOCH_VIEW: bool>(
    &self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<(NonNull<[u8]>, bool), AllocError> {
    self.allocate_raw_view_with_shard::<EPOCH_VIEW>(layout, zeroed, None)
  }

  #[inline]
  fn allocate_raw_view_with_shard<const EPOCH_VIEW: bool>(
    &self,
    layout: Layout,
    zeroed: bool,
    bound_shard: Option<(u16, u32)>,
  ) -> Result<(NonNull<[u8]>, bool), AllocError> {
    if let Ok(block) =
      self.allocate_raw_region_with_shard::<EPOCH_VIEW, false>(layout, zeroed, bound_shard)
    {
      return Ok((block, false));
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
        return Ok((block, true));
      }
    }
    Err(AllocError)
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
        self.fallback_live_allocs.0.fetch_add(1, Ordering::Relaxed);
        self.diagnostics.record_fallback();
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
        unsafe { ptr.as_ptr().write_bytes(0, old.size()) };
      }
      // SAFETY: Original `Global` pointer forwarded verbatim with zero locks held.
      unsafe { Global.deallocate(ptr, old) };
      if Self::METRICS_ENABLED {
        self.global_metrics.record_global_fallback_dealloc();
      }
      self.fallback_live_allocs.0.fetch_sub(1, Ordering::Release);
      return;
    }

    let off = addr.wrapping_sub(self.region_root_addr);
    let Some((g, entry)) = self.load_pagemap_for_off(off) else {
      return;
    };
    let Some(owner) = entry.decode(g) else {
      return;
    };

    match owner {
      SyncPageOwner::HugeSpan { start, count } => {
        let Some(old_bytes) = granules_to_bytes(count, A::PAGE_SHIFT) else {
          return;
        };
        if self.zero_on_free {
          // Scrub large `HugeSpan` payload BEFORE acquiring `pool.lock`.
          // SAFETY: Caller exclusively owns `[off .. off + old_bytes)`.
          unsafe {
            self
              .usable_base
              .byte_add(off)
              .as_ptr()
              .write_bytes(0, old_bytes)
          };
        }
        if Self::METRICS_ENABLED {
          self.global_metrics.record_global_region_dealloc(old_bytes);
        }
        {
          let mut pool = self.pool.0.lock();
          pool.deallocate_huge_after_scrub(start, count);
        }
        self.huge_live_allocs.0.fetch_sub(1, Ordering::Release);
      }
      SyncPageOwner::SmallSlab {
        pagemap_gen,
        owner_shard,
        desc_id,
      } => {
        if self.tls_peek_matches(owner_shard, pagemap_gen) {
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            let mut inner = slot.lock.lock();
            // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by `owner_shard`.
            let prev_phys = unsafe {
              inner.engine.dealloc_slab(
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
          }
        } else {
          if self.zero_on_free {
            // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to MPSC push.
            unsafe {
              self
                .usable_base
                .byte_add(off)
                .as_ptr()
                .write_bytes(0, old.size());
            }
          }
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            mpsc_push_user(slot, self.usable_base, off);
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
            let mut inner = slot.lock.lock();
            // SAFETY: `desc_id` came from `PageMap` for this live allocation owned by `owner_shard`.
            let prev_phys = unsafe {
              inner.engine.dealloc_tlsf(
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
          }
        } else {
          if self.zero_on_free {
            // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to MPSC push.
            unsafe {
              self
                .usable_base
                .byte_add(off)
                .as_ptr()
                .write_bytes(0, old.size());
            }
          }
          if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
            mpsc_push_user(slot, self.usable_base, off);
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
            let mut inner = slot.lock.lock();
            // SAFETY: Live epoch allocation owned by `owner_shard`.
            let tail_lifo_hit = match unsafe { inner.engine.try_dealloc_epoch_active(addr, old) } {
              Some(hit) => hit,
              None => {
                // SAFETY: Live inactive epoch allocation owned by `owner_shard`.
                unsafe {
                  inner
                    .engine
                    .dealloc_epoch_inactive(&self.pool.0, desc_id, addr, old);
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
          }
        } else if let Some(epoch_dir) = self.epoch_dir {
          // SAFETY: `desc_id` was published via `PageMap` `Release` after `epoch_dir` `Release`.
          let chunk_ptr =
            unsafe { lookup_dir_slot::<SyncChunkMeta>(A::PAGE_SHIFT, epoch_dir, desc_id).as_ptr() };
          if self.zero_on_free {
            // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to `Release` RMW.
            unsafe {
              self
                .usable_base
                .byte_add(off)
                .as_ptr()
                .write_bytes(0, old.size());
            }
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
      let res = unsafe {
        match kind {
          Resize::Grow => Global.grow(ptr, old, new),
          Resize::GrowZeroed => Global.grow_zeroed(ptr, old, new),
          Resize::Shrink => Global.shrink(ptr, old, new),
        }
      };
      if let Ok(block) = res {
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

    if owner_shard == my_shard && pagemap_gen == my_gen {
      // Try local in-place resize first under `shard[my_shard].lock`.
      if let Some(slot) = self.shards.as_slice().get(my_shard as usize) {
        let mut inner = slot.lock.lock();
        let prev_phys = if Self::METRICS_ENABLED {
          match owner {
            // SAFETY: Live allocation owned by `my_shard`.
            SyncPageOwner::SmallSlab { desc_id, .. } => unsafe {
              inner.engine.live_slab_phys_len(desc_id)
            },
            // SAFETY: Live allocation owned by `my_shard`.
            SyncPageOwner::TlsfSpan { .. } => unsafe { inner.engine.live_tlsf_phys_len(addr) },
            SyncPageOwner::BumpEpoch { .. } => old.size(),
            SyncPageOwner::HugeSpan { .. } => 0,
          }
        } else {
          0
        };
        let in_place = match owner {
          SyncPageOwner::SmallSlab { desc_id, .. } => {
            // SAFETY: Live slab slot owned by `my_shard` fitting `old`.
            unsafe {
              inner
                .engine
                .resize_slab_in_place(desc_id, addr, old, new, kind == Resize::GrowZeroed)
            }
            .map(|b| (b, false))
          }
          SyncPageOwner::TlsfSpan { .. } => {
            // SAFETY: Live TLSF block owned by `my_shard` fitting `old`.
            unsafe { inner.engine.resize_tlsf_in_place(addr, old, new, kind) }.map(|b| (b, false))
          }
          SyncPageOwner::BumpEpoch { .. } => {
            // SAFETY: Live epoch block owned by `my_shard` fitting `old`.
            unsafe {
              inner
                .engine
                .resize_epoch_in_place(addr, old, new, kind == Resize::GrowZeroed)
            }
            .map(|b| (b, true))
          }
          SyncPageOwner::HugeSpan { .. } => None,
        };
        if let Some((block, tail_lifo_hit)) = in_place {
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
          return Ok(block);
        }
      }

      // Local relocation: release `shard.lock` BEFORE allocating destination so `scavenge` and
      // `Global` run with zero locks held, then re-acquire `owner_shard` to free old locally.
      let (new_block, fallback) =
        match self.allocate_raw_view_with_shard::<EPOCH_VIEW>(new, false, Some((my_shard, my_gen)))
        {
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
        self.fallback_live_allocs.0.fetch_add(1, Ordering::Relaxed);
        self.diagnostics.record_fallback();
      }
      if let Some(slot) = self.shards.as_slice().get(owner_shard as usize) {
        let mut inner = slot.lock.lock();
        let (prev_phys, tail_lifo_hit) = match owner {
          SyncPageOwner::SmallSlab { desc_id, .. } => {
            // SAFETY: Old block remained live and pinned to `owner_shard` throughout copy.
            let p = unsafe {
              inner.engine.dealloc_slab(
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
              inner.engine.dealloc_tlsf(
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
            let hit = match unsafe { inner.engine.try_dealloc_epoch_active(addr, old) } {
              Some(h) => h,
              None => {
                // SAFETY: Inactive epoch chunk owned by `owner_shard`.
                unsafe {
                  inner
                    .engine
                    .dealloc_epoch_inactive(&self.pool.0, desc_id, addr, old);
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
            inner
              .metrics
              .record_region_to_region_realloc(prev_phys, new.size(), new_block.len());
          }
          if tail_lifo_hit {
            inner.metrics.record_tail_lifo_hit();
          }
        }
      }
      return Ok(new_block);
    }

    // Foreign shard resize: never inspect or mutate `owner_shard`'s metadata!
    let (new_block, fallback) =
      match self.allocate_raw_view_with_shard::<EPOCH_VIEW>(new, false, Some((my_shard, my_gen))) {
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
      self.fallback_live_allocs.0.fetch_add(1, Ordering::Relaxed);
      self.diagnostics.record_fallback();
    }
    match owner {
      SyncPageOwner::BumpEpoch { desc_id, .. } => {
        if let Some(epoch_dir) = self.epoch_dir {
          // SAFETY: `desc_id` was published via `PageMap` `Release` after `epoch_dir` `Release`.
          let chunk_ptr =
            unsafe { lookup_dir_slot::<SyncChunkMeta>(A::PAGE_SHIFT, epoch_dir, desc_id).as_ptr() };
          if self.zero_on_free {
            // SAFETY: Source is relinquished before `remote_frees.fetch_add(1, Release)`.
            unsafe {
              self
                .usable_base
                .byte_add(off)
                .as_ptr()
                .write_bytes(0, old.size());
            }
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
          // SAFETY: Caller exclusively owns `[off .. off + old.size())` prior to MPSC push.
          unsafe {
            self
              .usable_base
              .byte_add(off)
              .as_ptr()
              .write_bytes(0, old.size());
          }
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
          mpsc_push_user(slot, self.usable_base, raw_off);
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
    let old_bytes = granules_to_bytes(old_g, A::PAGE_SHIFT).ok_or(AllocError)?;
    let addr = self.region_root_addr.wrapping_add(off);
    let aligned = (addr & (new.align() - 1)) == 0;

    if aligned && let Some(new_g) = bytes_to_granules_ceil(new.size(), A::PAGE_SHIFT) {
      if kind == Resize::Shrink && new_g < old_g {
        let new_bytes = granules_to_bytes(new_g, A::PAGE_SHIFT).ok_or(AllocError)?;
        if self.zero_on_free {
          // Scrub discarded tail BEFORE acquiring `pool.lock`.
          // SAFETY: Caller exclusively owns `[off + new_bytes .. off + old_bytes)`.
          unsafe {
            self
              .usable_base
              .byte_add(off + new_bytes)
              .as_ptr()
              .write_bytes(0, old_bytes - new_bytes);
          }
        }
        let shrunk = {
          let mut pool = self.pool.0.lock();
          pool.shrink_huge_after_scrub(start, old_g, new_g)
        };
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
      } else if new_g >= old_g {
        let in_place = {
          let mut pool = self.pool.0.lock();
          // SAFETY: Live `HugeSpan` owned exclusively by caller.
          unsafe { pool.grow_or_same_huge_in_place(start, old, new, kind == Resize::GrowZeroed) }
        };
        if let Some((block, prev_bytes)) = in_place {
          if Self::METRICS_ENABLED {
            self.global_metrics.record_global_region_to_region_realloc(
              prev_bytes,
              new.size(),
              block.len(),
              new.size() > old.size(),
            );
          }
          return Ok(block);
        }
      }
    }

    // Path 4: Relocate with zero locks held.
    let (new_block, fallback) = match self.allocate_raw_view::<EPOCH_VIEW>(new, false) {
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
        src.as_ptr().write_bytes(0, old_bytes);
      }
    }
    {
      let mut pool = self.pool.0.lock();
      pool.deallocate_huge_after_scrub(start, old_g);
    }
    if fallback {
      self.fallback_live_allocs.0.fetch_add(1, Ordering::Relaxed);
      self.diagnostics.record_fallback();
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
  fn drain_and_count_live(&mut self) -> (usize, bool) {
    let mut live = 0usize;
    let mut any_stalled = false;
    let shards_ptr = self.shards.as_mut_slice().as_mut_ptr();
    let len = self.shards.len;
    for i in 0..len {
      // SAFETY: Exclusive `&mut self` grants unique access to each shard slot.
      let slot = unsafe { &*shards_ptr.add(i) };
      let mut inner = slot.lock.lock();
      let outcome = self.drain_remote(slot, &mut inner, usize::MAX);
      if outcome == DrainOutcome::Stalled {
        any_stalled = true;
      }
      if A::HAS_EPOCH {
        inner.engine.epoch_sweep_all(&self.pool.0);
      }
      live = live
        .saturating_add(inner.engine.slab_live_allocs())
        .saturating_add(inner.engine.tlsf_live_allocs())
        .saturating_add(inner.engine.epoch_live_allocs());
    }
    live = live
      .saturating_add(self.huge_live_allocs.0.load(Ordering::Acquire))
      .saturating_add(self.fallback_live_allocs.0.load(Ordering::Acquire));
    (live, any_stalled)
  }

  pub(crate) fn stats(&self) -> ArenaStats {
    let mut slab_agg = if A::HAS_SLAB {
      Some(SlabStats {
        class_count: A::SLAB_CLASS_COUNT,
        empty_page_cache_limit: self.slab_empty_page_cache_limit.load(Ordering::Acquire),
        ..SlabStats::default()
      })
    } else {
      None
    };
    let mut tlsf_agg = if A::HAS_TLSF {
      Some(TlsfStats {
        empty_span_cache_limit: self.tlsf_empty_span_cache_limit.load(Ordering::Acquire),
        ..TlsfStats::default()
      })
    } else {
      None
    };
    let mut epoch_agg = if A::HAS_EPOCH {
      Some(EpochStats {
        next_generation: self.next_epoch_generation.load(Ordering::Relaxed),
        ..EpochStats::default()
      })
    } else {
      None
    };

    let mut shard_metrics = if Self::METRICS_ENABLED {
      Some(MetricsSnapshot::default())
    } else {
      None
    };

    let mut region_live = 0usize;
    let mut overflow_live = 0usize;
    let mut stalled_queues = 0u16;

    let shards = self.shards.as_slice();
    for (i, slot) in shards.iter().enumerate() {
      let mut inner = slot.lock.lock();
      if self.drain_remote(slot, &mut inner, usize::MAX) == DrainOutcome::Stalled {
        stalled_queues = stalled_queues.saturating_add(1);
      }
      let s_live = inner.engine.slab_live_allocs();
      let t_live = inner.engine.tlsf_live_allocs();
      let e_live = if let Some(ref mut ep) = epoch_agg {
        inner.engine.accumulate_epoch_stats(ep)
      } else {
        0
      };
      if let Some(ref mut sl) = slab_agg {
        inner.engine.accumulate_slab_stats(sl);
      }
      if let Some(ref mut tl) = tlsf_agg {
        inner.engine.accumulate_tlsf_stats(tl);
      }
      let this_live = s_live.saturating_add(t_live).saturating_add(e_live);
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
    }

    let huge_live = self.huge_live_allocs.0.load(Ordering::Acquire);
    let fallback_live = self.fallback_live_allocs.0.load(Ordering::Acquire);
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

    let pool_stats = {
      let pool = self.pool.0.lock();
      let region = self.backend.region();
      PoolStats {
        requested_capacity: region.requested_capacity,
        raw_reserved_bytes: region.raw_len,
        committed_bytes: region.committed_len,
        usable_window_bytes: region.usable_len,
        metadata_reserved_bytes: self.metadata_reserved_bytes,
        user_data_bytes: region
          .usable_len
          .saturating_sub(self.metadata_reserved_bytes),
        internal_meta_active_bytes: pool.internal_meta_active_bytes(),
        total_data_granules: pool.num_data_granules(),
        free_granules: pool.free_granule_count(),
        largest_free_span_granules: pool.largest_free_span_granules(),
        locked_bytes: region.locked_len,
      }
    };

    let metrics = self.global_metrics.finalize_snapshot(shard_metrics);

    ArenaStats {
      pool: pool_stats,
      epoch: epoch_agg,
      tlsf: tlsf_agg,
      slab: slab_agg,
      sync: Some(SyncStats {
        max_shards: self.max_shards,
        active_shards,
        abandoned_shards,
        free_shards,
        reaping_shards,
        exhausted_shards,
        overflow_live_allocs: overflow_live,
        huge_live_allocs: huge_live,
        stalled_queues_observed: stalled_queues,
      }),
      region_live_allocs: region_live,
      fallback_live_allocs: fallback_live,
      retained_region_frees: 0,
      retained_fallback_frees: 0,
      metrics,
    }
  }

  pub(crate) fn take_diagnostics(&self) -> DiagnosticsSnapshot {
    self.diagnostics.take()
  }

  pub(crate) fn purge(&self, mode: PurgeMode) -> PurgeReport {
    let mut returned = 0usize;
    let shards = self.shards.as_slice();
    for (i, slot) in shards.iter().enumerate() {
      let mut inner = slot.lock.lock();
      let mut reaped_abandoned = false;
      if i < self.max_shards as usize
        && let Some(state_word) = self.presence.state(i as u16)
      {
        let cur = state_word.load(Ordering::Acquire);
        if unpack_presence_state(cur) == SHARD_STATE_ABANDONED {
          let pm_gen = unpack_presence_gen(cur);
          let wrap = unpack_presence_wrap_epoch(cur);
          let reaping = pack_presence_word(SHARD_STATE_REAPING, pm_gen, wrap);
          if state_word
            .compare_exchange(cur, reaping, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
          {
            reaped_abandoned = true;
            let drain = self.drain_remote(slot, &mut inner, usize::MAX);
            if A::HAS_SLAB {
              returned = returned.saturating_add(inner.engine.trim_slab_empty(&self.pool.0, 0));
            }
            if A::HAS_TLSF {
              returned = returned.saturating_add(inner.engine.trim_tlsf_empty(&self.pool.0, 0));
            }
            if A::HAS_EPOCH {
              returned = returned.saturating_add(inner.engine.epoch_scavenge_all(&self.pool.0));
            }
            let quiescent =
              drain == DrainOutcome::Empty && inner.engine.is_completely_empty_and_quiescent();
            let next_word = if quiescent {
              self.presence.next_free_or_exhausted(pm_gen, wrap)
            } else {
              pack_presence_word(SHARD_STATE_ABANDONED, pm_gen, wrap)
            };
            state_word.store(next_word, Ordering::Release);
          }
        }
      }
      if !reaped_abandoned {
        let _ = self.drain_remote(slot, &mut inner, usize::MAX);
        if A::HAS_SLAB {
          returned = returned.saturating_add(inner.engine.trim_slab_empty(&self.pool.0, 0));
        }
        if A::HAS_TLSF {
          returned = returned.saturating_add(inner.engine.trim_tlsf_empty(&self.pool.0, 0));
        }
        if A::HAS_EPOCH {
          returned = returned.saturating_add(inner.engine.epoch_purge_active(&self.pool.0));
        }
      }
    }

    let mut report = PurgeReport::default();
    #[cfg(not(feature = "std"))]
    let _ = mode;
    #[cfg(feature = "std")]
    if mode == PurgeMode::ReleasePhysical {
      let pool = self.pool.0.lock();
      let region = self.backend.region();
      let root = region.usable_base.addr().get();
      let meta = self.metadata_reserved_bytes;
      if let Some(data) = root.checked_add(meta) {
        report = pool.run_physical_purge(
          data,
          region.usable_len - meta,
          root,
          region.locked_len,
          region.release_granularity(),
          |addr, len| region.advise_release(addr, len),
        );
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
      let pool = self.pool.0.lock();
      let region = self.backend.region();
      let root = region.usable_base.addr().get();
      let meta = self.metadata_reserved_bytes;
      if let Some(data) = root.checked_add(meta) {
        let phys = pool.run_physical_purge(
          data,
          region.usable_len - meta,
          root,
          region.locked_len,
          Some(granule_size(A::PAGE_SHIFT)),
          &mut advise,
        );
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
      let mut inner = slot.lock.lock();
      let target = self.slab_empty_page_cache_limit.load(Ordering::Acquire);
      let _ = inner.engine.trim_slab_empty(&self.pool.0, target);
    }
    old
  }

  pub(crate) fn set_tlsf_empty_span_cache_limit(&self, limit: usize) -> usize {
    let old = self
      .tlsf_empty_span_cache_limit
      .swap(limit, Ordering::AcqRel);
    for slot in self.shards.as_slice() {
      let mut inner = slot.lock.lock();
      let target = self.tlsf_empty_span_cache_limit.load(Ordering::Acquire);
      let _ = inner.engine.trim_tlsf_empty(&self.pool.0, target);
    }
    old
  }

  pub(crate) fn advance_epoch(&self) {
    for slot in self.shards.as_slice() {
      let mut inner = slot.lock.lock();
      inner.engine.epoch_advance(&self.pool.0);
    }
  }

  pub(crate) fn reset_idle(&self) {
    for slot in self.shards.as_slice() {
      let mut inner = slot.lock.lock();
      inner.engine.epoch_reset_idle(&self.pool.0);
    }
  }

  pub(crate) fn try_reset_all(&self) -> Result<(), ResetError> {
    let shards = self.shards.as_slice();
    let mut barrier = ShardPrefixLockGuard::lock_all(shards);

    // Phase 1: Verify zero live epoch allocations across all shards BEFORE any mutation.
    let mut total_live = 0usize;
    for i in 0..shards.len() {
      if let Some(inner) = barrier.get(i) {
        total_live = total_live.saturating_add(inner.engine.epoch_live_allocs());
      }
    }
    if total_live != 0 {
      return Err(ResetError::Busy {
        live_allocs: total_live,
      });
    }

    // Phase 2: Commit reset on all shards.
    for i in 0..shards.len() {
      let abandoned = i < self.max_shards as usize
        && self.presence.state(i as u16).is_some_and(|w| {
          unpack_presence_state(w.load(Ordering::Acquire)) == SHARD_STATE_ABANDONED
        });
      if let Some(inner) = barrier.get_mut(i) {
        inner.engine.epoch_commit_reset_all(&self.pool.0, abandoned);
      }
    }
    Ok(())
  }
}

// ---------------------------------------------------------------------------
// Per-arena shard state implementations
// ---------------------------------------------------------------------------

#[doc(hidden)]
pub struct SlabOnlyShard<
  C: SizeClassTable,
  T: FreeTracker,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
> {
  slab: SyncSlabShard<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32> SyncShardOps<PoolState<P>>
  for SlabOnlyShard<C, T, P, S>
{
  #[inline(always)]
  fn try_alloc_slab_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.slab.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_slab_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .slab
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn dealloc_slab(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    pid: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Caller guarantees `pid` and `addr` identify a live slab slot owned by this shard.
    unsafe {
      self
        .slab
        .deallocate_with_id(pool_lock, cache_limit, pid, addr)
    }
  }
  #[inline(always)]
  unsafe fn live_slab_phys_len(&self, pid: u32) -> usize {
    // SAFETY: Caller guarantees `pid` identifies a live slab descriptor owned by this shard.
    unsafe { self.slab.live_slot_size_by_id(pid) }
  }
  #[inline(always)]
  unsafe fn resize_slab_in_place(
    &self,
    pid: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Caller guarantees live slot owned by this shard fitting `old`.
    unsafe {
      self
        .slab
        .resize_in_place_by_id(pid, addr, old, new, grow_zeroed)
    }
  }
  fn trim_slab_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.slab.trim_empty_cache(pool_lock, limit)
  }
  fn slab_live_allocs(&self) -> usize {
    self.slab.live_allocs()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.slab.live_allocs() == 0 && self.slab.owned_pages() == 0
  }
  fn accumulate_slab_stats(&self, out: &mut SlabStats) {
    self.slab.accumulate_stats(out);
  }
}

#[doc(hidden)]
pub struct TlsfOnlyShard<TP: TlsfProfile, const PAGE_SHIFT: u32> {
  tlsf: SyncTlsfShard<TP, PAGE_SHIFT>,
}

impl<TP: TlsfProfile, const P: u32> SyncShardOps<PoolState<P>> for TlsfOnlyShard<TP, P> {
  #[inline(always)]
  fn try_alloc_tlsf_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.tlsf.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_tlsf_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .tlsf
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn dealloc_tlsf(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Caller guarantees live TLSF block owned by this shard.
    unsafe {
      self
        .tlsf
        .deallocate_with_id(pool_lock, cache_limit, id, addr)
    }
  }
  #[inline(always)]
  unsafe fn live_tlsf_phys_len(&self, addr: usize) -> usize {
    // SAFETY: Caller guarantees live TLSF block owned by this shard.
    unsafe { self.tlsf.usable_len(addr) }
  }
  #[inline(always)]
  unsafe fn resize_tlsf_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Caller guarantees live TLSF block owned by this shard fitting `old`.
    unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }
  }
  fn trim_tlsf_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.tlsf.trim_empty_cache(pool_lock, limit)
  }
  fn tlsf_live_allocs(&self) -> usize {
    self.tlsf.live_allocs()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.tlsf.live_allocs() == 0 && self.tlsf.owned_spans() == 0
  }
  fn accumulate_tlsf_stats(&self, out: &mut TlsfStats) {
    self.tlsf.accumulate_stats(out);
  }
}

#[doc(hidden)]
pub struct EpochOnlyShard<const PAGE_SHIFT: u32, const TAIL_LIFO: bool, const AUTO_RESET: bool> {
  epoch: SyncEpochShard<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
}

impl<const P: u32, const TL: bool, const AR: bool> SyncShardOps<PoolState<P>>
  for EpochOnlyShard<P, TL, AR>
{
  #[inline(always)]
  fn alloc_epoch(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .epoch
      .allocate(pool_lock, next_gen, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn try_dealloc_epoch_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    // SAFETY: Forwarded to active-chunk disjointness check.
    unsafe { self.epoch.try_deallocate_active(addr, old) }
  }
  #[inline(always)]
  unsafe fn dealloc_epoch_inactive(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    // SAFETY: Live inactive epoch allocation owned by this shard.
    unsafe {
      self
        .epoch
        .deallocate_inactive_by_id(pool_lock, id, addr, old)
    };
  }
  #[inline(always)]
  unsafe fn resize_epoch_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live epoch allocation owned by this shard fitting `old`.
    unsafe { self.epoch.resize_in_place(addr, old, new, grow_zeroed) }
  }
  fn epoch_advance(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.advance_epoch(pool_lock);
  }
  fn epoch_reset_idle(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.reset_idle(pool_lock);
  }
  fn epoch_commit_reset_all(&mut self, pool_lock: &SyncLock<PoolState<P>>, abandoned: bool) {
    self.epoch.commit_reset_all(pool_lock, abandoned);
  }
  fn epoch_purge_active(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.purge_active_shard(pool_lock)
  }
  fn epoch_scavenge_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.scavenge_all(pool_lock)
  }
  fn epoch_sweep_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    let _ = self.epoch.sweep_lists(pool_lock, usize::MAX, false);
  }
  fn epoch_live_allocs(&self) -> usize {
    self.epoch.live_allocs_total()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.epoch.live_allocs_total() == 0
      && self.epoch.owned_ordinary_chunks() == 0
      && self.epoch.owned_oversize_chunks() == 0
  }
  fn accumulate_epoch_stats(&self, out: &mut EpochStats) -> usize {
    self.epoch.accumulate_stats(out)
  }
}

#[doc(hidden)]
pub struct SlabTlsfShard<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
> {
  slab: SyncSlabShard<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
  tlsf: SyncTlsfShard<TP, PAGE_SHIFT>,
}

impl<C: SizeClassTable, T: FreeTracker, TP: TlsfProfile, const P: u32, const S: u32>
  SyncShardOps<PoolState<P>> for SlabTlsfShard<C, T, TP, P, S>
{
  #[inline(always)]
  fn try_alloc_slab_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.slab.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_slab_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .slab
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  fn try_alloc_tlsf_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.tlsf.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_tlsf_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .tlsf
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn dealloc_slab(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    pid: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Live slab slot owned by this shard.
    unsafe {
      self
        .slab
        .deallocate_with_id(pool_lock, cache_limit, pid, addr)
    }
  }
  #[inline(always)]
  unsafe fn dealloc_tlsf(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Live TLSF block owned by this shard.
    unsafe {
      self
        .tlsf
        .deallocate_with_id(pool_lock, cache_limit, id, addr)
    }
  }
  #[inline(always)]
  unsafe fn live_slab_phys_len(&self, pid: u32) -> usize {
    // SAFETY: Live slab descriptor owned by this shard.
    unsafe { self.slab.live_slot_size_by_id(pid) }
  }
  #[inline(always)]
  unsafe fn live_tlsf_phys_len(&self, addr: usize) -> usize {
    // SAFETY: Live TLSF block owned by this shard.
    unsafe { self.tlsf.usable_len(addr) }
  }
  #[inline(always)]
  unsafe fn resize_slab_in_place(
    &self,
    pid: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live slab slot owned by this shard fitting `old`.
    unsafe {
      self
        .slab
        .resize_in_place_by_id(pid, addr, old, new, grow_zeroed)
    }
  }
  #[inline(always)]
  unsafe fn resize_tlsf_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live TLSF block owned by this shard fitting `old`.
    unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }
  }
  fn trim_slab_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.slab.trim_empty_cache(pool_lock, limit)
  }
  fn trim_tlsf_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.tlsf.trim_empty_cache(pool_lock, limit)
  }
  fn slab_live_allocs(&self) -> usize {
    self.slab.live_allocs()
  }
  fn tlsf_live_allocs(&self) -> usize {
    self.tlsf.live_allocs()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.slab.live_allocs() == 0
      && self.slab.owned_pages() == 0
      && self.tlsf.live_allocs() == 0
      && self.tlsf.owned_spans() == 0
  }
  fn accumulate_slab_stats(&self, out: &mut SlabStats) {
    self.slab.accumulate_stats(out);
  }
  fn accumulate_tlsf_stats(&self, out: &mut TlsfStats) {
    self.tlsf.accumulate_stats(out);
  }
}

#[doc(hidden)]
pub struct TlsfEpochShard<
  TP: TlsfProfile,
  const PAGE_SHIFT: u32,
  const TAIL_LIFO: bool,
  const AUTO_RESET: bool,
> {
  tlsf: SyncTlsfShard<TP, PAGE_SHIFT>,
  epoch: SyncEpochShard<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
}

impl<TP: TlsfProfile, const P: u32, const TL: bool, const AR: bool> SyncShardOps<PoolState<P>>
  for TlsfEpochShard<TP, P, TL, AR>
{
  #[inline(always)]
  fn try_alloc_tlsf_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.tlsf.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_tlsf_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .tlsf
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  fn alloc_epoch(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .epoch
      .allocate(pool_lock, next_gen, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn dealloc_tlsf(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Live TLSF block owned by this shard.
    unsafe {
      self
        .tlsf
        .deallocate_with_id(pool_lock, cache_limit, id, addr)
    }
  }
  #[inline(always)]
  unsafe fn try_dealloc_epoch_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    // SAFETY: Forwarded to active-chunk disjointness check.
    unsafe { self.epoch.try_deallocate_active(addr, old) }
  }
  #[inline(always)]
  unsafe fn dealloc_epoch_inactive(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    // SAFETY: Live inactive epoch allocation owned by this shard.
    unsafe {
      self
        .epoch
        .deallocate_inactive_by_id(pool_lock, id, addr, old)
    };
  }
  #[inline(always)]
  unsafe fn live_tlsf_phys_len(&self, addr: usize) -> usize {
    // SAFETY: Live TLSF block owned by this shard.
    unsafe { self.tlsf.usable_len(addr) }
  }
  #[inline(always)]
  unsafe fn resize_tlsf_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live TLSF block owned by this shard fitting `old`.
    unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }
  }
  #[inline(always)]
  unsafe fn resize_epoch_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live epoch allocation owned by this shard fitting `old`.
    unsafe { self.epoch.resize_in_place(addr, old, new, grow_zeroed) }
  }
  fn trim_tlsf_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.tlsf.trim_empty_cache(pool_lock, limit)
  }
  fn epoch_advance(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.advance_epoch(pool_lock);
  }
  fn epoch_reset_idle(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.reset_idle(pool_lock);
  }
  fn epoch_commit_reset_all(&mut self, pool_lock: &SyncLock<PoolState<P>>, abandoned: bool) {
    self.epoch.commit_reset_all(pool_lock, abandoned);
  }
  fn epoch_purge_active(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.purge_active_shard(pool_lock)
  }
  fn epoch_scavenge_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.scavenge_all(pool_lock)
  }
  fn epoch_sweep_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    let _ = self.epoch.sweep_lists(pool_lock, usize::MAX, false);
  }
  fn tlsf_live_allocs(&self) -> usize {
    self.tlsf.live_allocs()
  }
  fn epoch_live_allocs(&self) -> usize {
    self.epoch.live_allocs_total()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.tlsf.live_allocs() == 0
      && self.tlsf.owned_spans() == 0
      && self.epoch.live_allocs_total() == 0
      && self.epoch.owned_ordinary_chunks() == 0
      && self.epoch.owned_oversize_chunks() == 0
  }
  fn accumulate_tlsf_stats(&self, out: &mut TlsfStats) {
    self.tlsf.accumulate_stats(out);
  }
  fn accumulate_epoch_stats(&self, out: &mut EpochStats) -> usize {
    self.epoch.accumulate_stats(out)
  }
}

#[doc(hidden)]
pub struct SlabEpochShard<
  C: SizeClassTable,
  T: FreeTracker,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
  const TAIL_LIFO: bool,
  const AUTO_RESET: bool,
> {
  slab: SyncSlabShard<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
  epoch: SyncEpochShard<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
}

impl<C: SizeClassTable, T: FreeTracker, const P: u32, const S: u32, const TL: bool, const AR: bool>
  SyncShardOps<PoolState<P>> for SlabEpochShard<C, T, P, S, TL, AR>
{
  #[inline(always)]
  fn try_alloc_slab_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.slab.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_slab_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .slab
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  fn alloc_epoch(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .epoch
      .allocate(pool_lock, next_gen, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn dealloc_slab(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    pid: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Live slab slot owned by this shard.
    unsafe {
      self
        .slab
        .deallocate_with_id(pool_lock, cache_limit, pid, addr)
    }
  }
  #[inline(always)]
  unsafe fn try_dealloc_epoch_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    // SAFETY: Forwarded to active-chunk disjointness check.
    unsafe { self.epoch.try_deallocate_active(addr, old) }
  }
  #[inline(always)]
  unsafe fn dealloc_epoch_inactive(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    // SAFETY: Live inactive epoch allocation owned by this shard.
    unsafe {
      self
        .epoch
        .deallocate_inactive_by_id(pool_lock, id, addr, old)
    };
  }
  #[inline(always)]
  unsafe fn live_slab_phys_len(&self, pid: u32) -> usize {
    // SAFETY: Live slab descriptor owned by this shard.
    unsafe { self.slab.live_slot_size_by_id(pid) }
  }
  #[inline(always)]
  unsafe fn resize_slab_in_place(
    &self,
    pid: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live slab slot owned by this shard fitting `old`.
    unsafe {
      self
        .slab
        .resize_in_place_by_id(pid, addr, old, new, grow_zeroed)
    }
  }
  #[inline(always)]
  unsafe fn resize_epoch_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live epoch allocation owned by this shard fitting `old`.
    unsafe { self.epoch.resize_in_place(addr, old, new, grow_zeroed) }
  }
  fn trim_slab_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.slab.trim_empty_cache(pool_lock, limit)
  }
  fn epoch_advance(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.advance_epoch(pool_lock);
  }
  fn epoch_reset_idle(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.reset_idle(pool_lock);
  }
  fn epoch_commit_reset_all(&mut self, pool_lock: &SyncLock<PoolState<P>>, abandoned: bool) {
    self.epoch.commit_reset_all(pool_lock, abandoned);
  }
  fn epoch_purge_active(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.purge_active_shard(pool_lock)
  }
  fn epoch_scavenge_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.scavenge_all(pool_lock)
  }
  fn epoch_sweep_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    let _ = self.epoch.sweep_lists(pool_lock, usize::MAX, false);
  }
  fn slab_live_allocs(&self) -> usize {
    self.slab.live_allocs()
  }
  fn epoch_live_allocs(&self) -> usize {
    self.epoch.live_allocs_total()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.slab.live_allocs() == 0
      && self.slab.owned_pages() == 0
      && self.epoch.live_allocs_total() == 0
      && self.epoch.owned_ordinary_chunks() == 0
      && self.epoch.owned_oversize_chunks() == 0
  }
  fn accumulate_slab_stats(&self, out: &mut SlabStats) {
    self.slab.accumulate_stats(out);
  }
  fn accumulate_epoch_stats(&self, out: &mut EpochStats) -> usize {
    self.epoch.accumulate_stats(out)
  }
}

#[doc(hidden)]
pub struct HybridShard<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
  const TAIL_LIFO: bool,
  const AUTO_RESET: bool,
> {
  slab: SyncSlabShard<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
  tlsf: SyncTlsfShard<TP, PAGE_SHIFT>,
  epoch: SyncEpochShard<PAGE_SHIFT, TAIL_LIFO, AUTO_RESET>,
}

impl<
  C: SizeClassTable,
  T: FreeTracker,
  TP: TlsfProfile,
  const P: u32,
  const S: u32,
  const TL: bool,
  const AR: bool,
> SyncShardOps<PoolState<P>> for HybridShard<C, T, TP, P, S, TL, AR>
{
  #[inline(always)]
  fn try_alloc_slab_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.slab.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_slab_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .slab
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  fn try_alloc_tlsf_cached(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self.tlsf.try_allocate_cached(layout, zeroed)
  }
  #[inline(always)]
  fn alloc_tlsf_fresh(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .tlsf
      .allocate_fresh(pool_lock, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  fn alloc_epoch(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    next_gen: &AtomicU64,
    pagemap_gen: u32,
    shard_idx: u16,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, ShardAllocErr> {
    self
      .epoch
      .allocate(pool_lock, next_gen, pagemap_gen, shard_idx, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn dealloc_slab(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    pid: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Live slab slot owned by this shard.
    unsafe {
      self
        .slab
        .deallocate_with_id(pool_lock, cache_limit, pid, addr)
    }
  }
  #[inline(always)]
  unsafe fn dealloc_tlsf(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    cache_limit: &AtomicUsize,
    id: u32,
    addr: usize,
  ) -> usize {
    // SAFETY: Live TLSF block owned by this shard.
    unsafe {
      self
        .tlsf
        .deallocate_with_id(pool_lock, cache_limit, id, addr)
    }
  }
  #[inline(always)]
  unsafe fn try_dealloc_epoch_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    // SAFETY: Forwarded to active-chunk disjointness check.
    unsafe { self.epoch.try_deallocate_active(addr, old) }
  }
  #[inline(always)]
  unsafe fn dealloc_epoch_inactive(
    &mut self,
    pool_lock: &SyncLock<PoolState<P>>,
    id: u32,
    addr: usize,
    old: Layout,
  ) {
    // SAFETY: Live inactive epoch allocation owned by this shard.
    unsafe {
      self
        .epoch
        .deallocate_inactive_by_id(pool_lock, id, addr, old)
    };
  }
  #[inline(always)]
  unsafe fn live_slab_phys_len(&self, pid: u32) -> usize {
    // SAFETY: Live slab descriptor owned by this shard.
    unsafe { self.slab.live_slot_size_by_id(pid) }
  }
  #[inline(always)]
  unsafe fn live_tlsf_phys_len(&self, addr: usize) -> usize {
    // SAFETY: Live TLSF block owned by this shard.
    unsafe { self.tlsf.usable_len(addr) }
  }
  #[inline(always)]
  unsafe fn resize_slab_in_place(
    &self,
    pid: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live slab slot owned by this shard fitting `old`.
    unsafe {
      self
        .slab
        .resize_in_place_by_id(pid, addr, old, new, grow_zeroed)
    }
  }
  #[inline(always)]
  unsafe fn resize_tlsf_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live TLSF block owned by this shard fitting `old`.
    unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }
  }
  #[inline(always)]
  unsafe fn resize_epoch_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: Live epoch allocation owned by this shard fitting `old`.
    unsafe { self.epoch.resize_in_place(addr, old, new, grow_zeroed) }
  }
  fn trim_slab_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.slab.trim_empty_cache(pool_lock, limit)
  }
  fn trim_tlsf_empty(&mut self, pool_lock: &SyncLock<PoolState<P>>, limit: usize) -> usize {
    self.tlsf.trim_empty_cache(pool_lock, limit)
  }
  fn epoch_advance(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.advance_epoch(pool_lock);
  }
  fn epoch_reset_idle(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    self.epoch.reset_idle(pool_lock);
  }
  fn epoch_commit_reset_all(&mut self, pool_lock: &SyncLock<PoolState<P>>, abandoned: bool) {
    self.epoch.commit_reset_all(pool_lock, abandoned);
  }
  fn epoch_purge_active(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.purge_active_shard(pool_lock)
  }
  fn epoch_scavenge_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) -> usize {
    self.epoch.scavenge_all(pool_lock)
  }
  fn epoch_sweep_all(&mut self, pool_lock: &SyncLock<PoolState<P>>) {
    let _ = self.epoch.sweep_lists(pool_lock, usize::MAX, false);
  }
  fn slab_live_allocs(&self) -> usize {
    self.slab.live_allocs()
  }
  fn tlsf_live_allocs(&self) -> usize {
    self.tlsf.live_allocs()
  }
  fn epoch_live_allocs(&self) -> usize {
    self.epoch.live_allocs_total()
  }
  fn is_completely_empty_and_quiescent(&self) -> bool {
    self.slab.live_allocs() == 0
      && self.slab.owned_pages() == 0
      && self.tlsf.live_allocs() == 0
      && self.tlsf.owned_spans() == 0
      && self.epoch.live_allocs_total() == 0
      && self.epoch.owned_ordinary_chunks() == 0
      && self.epoch.owned_oversize_chunks() == 0
  }
  fn accumulate_slab_stats(&self, out: &mut SlabStats) {
    self.slab.accumulate_stats(out);
  }
  fn accumulate_tlsf_stats(&self, out: &mut TlsfStats) {
    self.tlsf.accumulate_stats(out);
  }
  fn accumulate_epoch_stats(&self, out: &mut EpochStats) -> usize {
    self.epoch.accumulate_stats(out)
  }
}

#[inline]
fn sync_epoch_min_data_granules<const P: u32>(opts: Options) -> Result<usize, InitError> {
  let chunk_g =
    bytes_to_granules_ceil(opts.epoch().chunk_size(), P).ok_or(InitError::InvalidOptions)?;
  meta_granules_for_descriptors(1, P)
    .and_then(|meta| meta.checked_add(chunk_g as usize))
    .ok_or(InitError::CapacityTooSmall)
}

// ---------------------------------------------------------------------------
// 7 Concrete Sealed Inner Backends (strictly invariant in `'a`)
// ---------------------------------------------------------------------------

/// Sealed concurrent slab backend for [`SyncSlabArena`] and [`SyncHandle`].
pub struct SyncSlabInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _cfg: PhantomData<(C, T, O, M)>,
}

// SAFETY: `Region` is owned by `SyncCell` and synchronized internally.
unsafe impl<
  const P: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  O: OomPolicy,
  M: MetricsPolicy,
> Send for SyncSlabInner<'_, P, S, C, T, O, M>
{
}
// SAFETY: Shared references never mutate `Region` without synchronization.
unsafe impl<
  const P: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  O: OomPolicy,
  M: MetricsPolicy,
> Sync for SyncSlabInner<'_, P, S, C, T, O, M>
{
}
impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  UnwindSafe for SyncSlabInner<'_, P, S, C, T, O, M>
{
}
impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  RefUnwindSafe for SyncSlabInner<'_, P, S, C, T, O, M>
{
}
impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  sealed::Sealed for SyncSlabInner<'_, P, S, C, T, O, M>
{
}
impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  SyncBackend for SyncSlabInner<'_, P, S, C, T, O, M>
{
  const PAGE_SHIFT: u32 = P;
  const DIRECTORIES: usize = 1;
  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;
  const HAS_SLAB: bool = true;
  const HAS_TLSF: bool = false;
  const HAS_EPOCH: bool = false;
  const HAS_HUGE: bool = false;
  const SLAB_CLASS_COUNT: usize = C::SLOTS.len();
  type Metrics = M;
  type Pool = PoolState<P>;
  type Shard = SlabOnlyShard<C, T, P, S>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  SyncArenaBackend for SyncSlabInner<'_, P, S, C, T, O, M>
{
}
impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  SyncSlabOps for SyncSlabInner<'_, P, S, C, T, O, M>
{
}
impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  SyncSlabBackend for SyncSlabInner<'_, P, S, C, T, O, M>
{
}

/// Sealed concurrent TLSF + direct `HugeSpan` backend for [`SyncTlsfArena`] and [`SyncHandle`].
pub struct SyncTlsfInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  P: TlsfProfile = DefaultTlsfProfile,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _cfg: PhantomData<(P, O, M)>,
}

// SAFETY: `Region` is owned by `SyncCell` and synchronized internally.
unsafe impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> Send
  for SyncTlsfInner<'_, PS, P, O, M>
{
}
// SAFETY: Shared references never mutate `Region` without synchronization.
unsafe impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> Sync
  for SyncTlsfInner<'_, PS, P, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> UnwindSafe
  for SyncTlsfInner<'_, PS, P, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> RefUnwindSafe
  for SyncTlsfInner<'_, PS, P, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> sealed::Sealed
  for SyncTlsfInner<'_, PS, P, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> SyncBackend
  for SyncTlsfInner<'_, PS, P, O, M>
{
  const PAGE_SHIFT: u32 = PS;
  const DIRECTORIES: usize = 1;
  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;
  const HAS_SLAB: bool = false;
  const HAS_TLSF: bool = true;
  const HAS_EPOCH: bool = false;
  const HAS_HUGE: bool = true;
  const SLAB_CLASS_COUNT: usize = 0;
  type Metrics = M;
  type Pool = PoolState<PS>;
  type Shard = TlsfOnlyShard<P, PS>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> SyncArenaBackend
  for SyncTlsfInner<'_, PS, P, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> SyncTlsfOps
  for SyncTlsfInner<'_, PS, P, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> SyncTlsfBackend
  for SyncTlsfInner<'_, PS, P, O, M>
{
}

/// Sealed concurrent epoch bump backend for [`SyncEpochArena`], [`SyncEpochRef`], and [`SyncHandle`].
pub struct SyncEpochInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _cfg: PhantomData<(O, M)>,
}

// SAFETY: `Region` is owned by `SyncCell` and synchronized internally.
unsafe impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> Send
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}
// SAFETY: Shared references never mutate `Region` without synchronization.
unsafe impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> Sync
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}
impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> UnwindSafe
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}
impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> RefUnwindSafe
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}
impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> sealed::Sealed
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}
impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> SyncBackend
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
  const PAGE_SHIFT: u32 = PS;
  const DIRECTORIES: usize = 1;
  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;
  const HAS_SLAB: bool = false;
  const HAS_TLSF: bool = false;
  const HAS_EPOCH: bool = true;
  const HAS_HUGE: bool = false;
  const SLAB_CLASS_COUNT: usize = 0;
  type Metrics = M;
  type Pool = PoolState<PS>;
  type Shard = EpochOnlyShard<PS, TL, AR>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> SyncArenaBackend
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}
impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> SyncEpochOps
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}
impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> SyncEpochBackend
  for SyncEpochInner<'_, PS, TL, AR, O, M>
{
}

/// Sealed concurrent Slab + HugeSpan + TLSF backend for [`SyncSlabTlsfArena`] and [`SyncHandle`].
pub struct SyncSlabTlsfInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  P: TlsfProfile = DefaultTlsfProfile,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _cfg: PhantomData<(C, T, P, O, M)>,
}

// SAFETY: `Region` is owned by `SyncCell` and synchronized internally.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> Send for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
// SAFETY: Shared references never mutate `Region` without synchronization.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> Sync for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> UnwindSafe for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> RefUnwindSafe for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> sealed::Sealed for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncBackend for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
  const PAGE_SHIFT: u32 = PS;
  const DIRECTORIES: usize = 2;
  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;
  const HAS_SLAB: bool = true;
  const HAS_TLSF: bool = true;
  const HAS_EPOCH: bool = false;
  const HAS_HUGE: bool = true;
  const SLAB_CLASS_COUNT: usize = C::SLOTS.len();
  type Metrics = M;
  type Pool = PoolState<PS>;
  type Shard = SlabTlsfShard<C, T, P, PS, S>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncArenaBackend for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabOps for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabBackend for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncTlsfOps for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncTlsfBackend for SyncSlabTlsfInner<'_, PS, S, C, T, P, O, M>
{
}

/// Sealed concurrent dual-view TLSF + HugeSpan + Epoch backend for [`SyncTlsfEpochArena`].
pub struct SyncTlsfEpochInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  P: TlsfProfile = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _cfg: PhantomData<(P, O, M)>,
}

// SAFETY: `Region` is owned by `SyncCell` and synchronized internally.
unsafe impl<
  const PS: u32,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Send for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
// SAFETY: Shared references never mutate `Region` without synchronization.
unsafe impl<
  const PS: u32,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Sync for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  UnwindSafe for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  RefUnwindSafe for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  sealed::Sealed for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncBackend for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
  const PAGE_SHIFT: u32 = PS;
  const DIRECTORIES: usize = 2;
  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;
  const HAS_SLAB: bool = false;
  const HAS_TLSF: bool = true;
  const HAS_EPOCH: bool = true;
  const HAS_HUGE: bool = true;
  const SLAB_CLASS_COUNT: usize = 0;
  type Metrics = M;
  type Pool = PoolState<PS>;
  type Shard = TlsfEpochShard<P, PS, TL, AR>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncArenaBackend for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncTlsfOps for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncTlsfBackend for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncEpochOps for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}
impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncEpochBackend for SyncTlsfEpochInner<'_, PS, P, TL, AR, O, M>
{
}

/// Sealed concurrent dual-view Slab + Epoch backend for [`SyncSlabEpochArena`].
pub struct SyncSlabEpochInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _cfg: PhantomData<(C, T, O, M)>,
}

// SAFETY: `Region` is owned by `SyncCell` and synchronized internally.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Send for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
// SAFETY: Shared references never mutate `Region` without synchronization.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Sync for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> UnwindSafe for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> RefUnwindSafe for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> sealed::Sealed for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncBackend for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
  const PAGE_SHIFT: u32 = PS;
  const DIRECTORIES: usize = 2;
  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;
  const HAS_SLAB: bool = true;
  const HAS_TLSF: bool = false;
  const HAS_EPOCH: bool = true;
  const HAS_HUGE: bool = false;
  const SLAB_CLASS_COUNT: usize = C::SLOTS.len();
  type Metrics = M;
  type Pool = PoolState<PS>;
  type Shard = SlabEpochShard<C, T, PS, S, TL, AR>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncArenaBackend for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabOps for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabBackend for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncEpochOps for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncEpochBackend for SyncSlabEpochInner<'_, PS, S, C, T, TL, AR, O, M>
{
}

/// Sealed concurrent full hybrid backend (Slab + HugeSpan + TLSF + Epoch) for [`SyncHybridArena`].
pub struct SyncHybridInner<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  P: TlsfProfile = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  region: Region<'a>,
  _invariant: PhantomData<fn(&'a ()) -> &'a ()>,
  _cfg: PhantomData<(C, T, P, O, M)>,
}

// SAFETY: `Region` is owned by `SyncCell` and synchronized internally.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Send for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
// SAFETY: Shared references never mutate `Region` without synchronization.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Sync for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> UnwindSafe for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> RefUnwindSafe for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> sealed::Sealed for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncBackend for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
  const PAGE_SHIFT: u32 = PS;
  const DIRECTORIES: usize = 3;
  const FALLBACK_GLOBAL: bool = O::FALLBACK_GLOBAL;
  const HAS_SLAB: bool = true;
  const HAS_TLSF: bool = true;
  const HAS_EPOCH: bool = true;
  const HAS_HUGE: bool = true;
  const SLAB_CLASS_COUNT: usize = C::SLOTS.len();
  type Metrics = M;
  type Pool = PoolState<PS>;
  type Shard = HybridShard<C, T, P, PS, S, TL, AR>;

  #[inline]
  fn region(&self) -> &Region<'_> {
    &self.region
  }
  #[inline]
  fn initialize_region(
    &mut self,
    metadata_reserved_bytes: usize,
    opts: MemoryOptions,
  ) -> Result<(), InitError> {
    self.region.initialize(metadata_reserved_bytes, opts)
  }
  #[inline]
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncArenaBackend for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabOps for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabBackend for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncTlsfOps for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncTlsfBackend for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncEpochOps for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}
impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncEpochBackend for SyncHybridInner<'_, PS, S, C, T, P, TL, AR, O, M>
{
}

// ---------------------------------------------------------------------------
// Shared Macros for Owned Arenas, Views, and Handles
// ---------------------------------------------------------------------------

macro_rules! sync_allocator_impl {
  ($epoch_view:expr) => {
    #[inline(always)]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
      self.cell.allocate_impl::<$epoch_view>(layout, false)
    }

    #[inline(always)]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
      self.cell.allocate_impl::<$epoch_view>(layout, true)
    }

    #[inline(always)]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, old: Layout) {
      // SAFETY: Forwarded unchanged under the `Allocator` contract.
      unsafe { self.cell.deallocate_impl(ptr, old) };
    }

    #[inline(always)]
    unsafe fn grow(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: Forwarded unchanged under the `Allocator::grow` contract.
      unsafe {
        self
          .cell
          .resize_impl::<$epoch_view>(ptr, old, new, Resize::Grow)
      }
    }

    #[inline(always)]
    unsafe fn grow_zeroed(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: Forwarded unchanged under the `Allocator::grow_zeroed` contract.
      unsafe {
        self
          .cell
          .resize_impl::<$epoch_view>(ptr, old, new, Resize::GrowZeroed)
      }
    }

    #[inline(always)]
    unsafe fn shrink(
      &self,
      ptr: NonNull<u8>,
      old: Layout,
      new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
      // SAFETY: Forwarded unchanged under the `Allocator::shrink` contract.
      unsafe {
        self
          .cell
          .resize_impl::<$epoch_view>(ptr, old, new, Resize::Shrink)
      }
    }
  };
}

macro_rules! sync_control_methods {
  () => {
    /// Captures a point-in-time arena occupancy and sharding snapshot across all shards.
    pub fn stats(&self) -> ArenaStats {
      self.cell.stats()
    }

    /// Drains and resets diagnostic event counters without modifying ownership gauges or metrics.
    pub fn take_diagnostics(&self) -> DiagnosticsSnapshot {
      self.cell.take_diagnostics()
    }

    /// Drains remote-free queues, flushes empty caches, reaps quiescent abandoned shards, and
    /// optionally advises the OS to reclaim unlocked free physical pages.
    pub fn purge(&self, mode: PurgeMode) -> PurgeReport {
      self.cell.purge(mode)
    }
  };
}

macro_rules! sync_slab_methods {
  () => {
    /// Atomically updates the per-class cached empty slab-page limit across all shards, returning
    /// the previous limit.
    pub fn set_slab_empty_page_cache_limit(&self, limit: usize) -> usize {
      self.cell.set_slab_empty_page_cache_limit(limit)
    }
  };
}

macro_rules! sync_tlsf_methods {
  () => {
    /// Atomically updates the per-shard cached empty TLSF-span limit across all shards, returning
    /// the previous limit.
    pub fn set_tlsf_empty_span_cache_limit(&self, limit: usize) -> usize {
      self.cell.set_tlsf_empty_span_cache_limit(limit)
    }
  };
}

macro_rules! sync_epoch_methods {
  () => {
    /// Seals active epoch chunks across all shards while preserving all live allocations.
    pub fn advance_epoch(&self) {
      self.cell.advance_epoch();
    }

    /// Recycles empty active and sealed epoch chunks across all shards.
    pub fn reset_idle(&self) {
      self.cell.reset_idle();
    }

    /// Resets all epoch chunks across all shards, failing without mutation if any epoch
    /// allocation remains live.
    pub fn try_reset_all(&self) -> Result<(), ResetError> {
      self.cell.try_reset_all()
    }
  };
}

macro_rules! sync_owned_try_destroy {
  () => {
    /// Explicitly destroys this arena if zero live allocations and zero stalled remote-free
    /// queues remain, returning `Err((self, DestroyError::Busy { live_allocs }))` otherwise.
    #[allow(
      clippy::result_large_err,
      reason = "try_destroy returns ownership of Self on DestroyError::Busy by public API contract"
    )]
    pub fn try_destroy(mut self) -> Result<(), (Self, DestroyError)> {
      let (live_allocs, any_stalled) = self.cell.drain_and_count_live();
      if live_allocs == 0 && !any_stalled {
        drop(self);
        Ok(())
      } else {
        Err((self, DestroyError::Busy { live_allocs }))
      }
    }
  };
}

// ---------------------------------------------------------------------------
// 7 Concrete Owned Concurrent Arenas (`Send + Sync`, Invariant in `'a`)
// ---------------------------------------------------------------------------

/// Sharded concurrent (`Send + Sync`) small-object slab arena.
pub struct SyncSlabArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: SyncCell<SyncSlabInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, O, M>>,
}

impl<const P: u32, const S: u32, C: SizeClassTable, T: FreeTracker, O: OomPolicy, M: MetricsPolicy>
  SyncSlabArena<'static, P, S, C, T, O, M>
{
  /// Reserves owned backing storage and initializes a concurrent sharded slab arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    opts.validate_slab::<P, S>()?;
    let region = Region::try_new(opts.memory(), granule_size(P))?;
    Self::build_from_region(region, opts)
  }
}

impl<
  'a,
  const P: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabArena<'a, P, S, C, T, O, M>
{
  /// Exclusively borrows an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    opts.validate_slab_external_slice::<P, S>()?;
    let region = Region::try_from_slice(buf, granule_size(P))?;
    Self::build_from_region(region, opts)
  }

  fn build_from_region(region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let min_g = SlabCore::<C, T, P, S>::min_data_granules()?;
    let zero_on_free = opts.memory().zero_on_free();
    let backend = SyncSlabInner {
      region,
      _invariant: PhantomData,
      _cfg: PhantomData,
    };
    let cell = SyncCell::build(
      backend,
      opts,
      min_g,
      Some(0),
      None,
      None,
      |slab_dir, _, _, _, root, _, _, _, _poison| {
        let dir = slab_dir.ok_or(InitError::InvalidOptions)?;
        Ok(SlabOnlyShard {
          slab: SyncSlabShard::new(
            dir,
            root,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// Moves the arena into an `Arc`-backed shared handle without moving its backing region.
  pub fn into_handle(self) -> SyncSlabArenaHandle<'a, P, S, C, T, O, M> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_slab_methods!();
  sync_owned_try_destroy!();
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads; moving the arena
// preserves all live allocation addresses.
unsafe impl<
  const P: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for SyncSlabArena<'_, P, S, C, T, O, M>
{
  sync_allocator_impl!(false);
}

/// Sharded concurrent (`Send + Sync`) TLSF + direct `HugeSpan` arena.
pub struct SyncTlsfArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  P: TlsfProfile = DefaultTlsfProfile,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: SyncCell<SyncTlsfInner<'a, PAGE_SHIFT, P, O, M>>,
}

impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy>
  SyncTlsfArena<'static, PS, P, O, M>
{
  /// Reserves owned backing storage and initializes a concurrent sharded TLSF arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_tlsf_composite::<PS, P>()?;
    let region = Region::try_new(opts.memory(), granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }
}

impl<'a, const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy>
  SyncTlsfArena<'a, PS, P, O, M>
{
  /// Exclusively borrows an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_tlsf_composite_external_slice::<PS, P>()?;
    let region = Region::try_from_slice(buf, granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }

  fn build_from_region(region: Region<'a>, opts: Options, span_g: u32) -> Result<Self, InitError> {
    let min_g = CompositeTlsf::<P, PS>::min_data_granules(span_g)?;
    let zero_on_free = opts.memory().zero_on_free();
    let tlsf_opts = opts.tlsf();
    let backend = SyncTlsfInner {
      region,
      _invariant: PhantomData,
      _cfg: PhantomData,
    };
    let cell = SyncCell::build(
      backend,
      opts,
      min_g,
      None,
      Some(0),
      None,
      |_, tlsf_dir, _, pagemap, root, meta_bytes, num_data_g, usable_len, _poison| {
        let dir = tlsf_dir.ok_or(InitError::InvalidOptions)?;
        Ok(TlsfOnlyShard {
          tlsf: SyncTlsfShard::new(
            dir,
            pagemap,
            root,
            meta_bytes,
            num_data_g,
            usable_len,
            span_g,
            tlsf_opts,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// Moves the arena into an `Arc`-backed shared handle without moving its backing region.
  pub fn into_handle(self) -> SyncTlsfArenaHandle<'a, PS, P, O, M> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_tlsf_methods!();
  sync_owned_try_destroy!();
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads; moving the arena
// preserves all live allocation addresses.
unsafe impl<const PS: u32, P: TlsfProfile, O: OomPolicy, M: MetricsPolicy> Allocator
  for SyncTlsfArena<'_, PS, P, O, M>
{
  sync_allocator_impl!(false);
}

/// Sharded concurrent (`Send + Sync`) bump-epoch arena with counter-only remote frees.
pub struct SyncEpochArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: SyncCell<SyncEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>,
}

impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncEpochArena<'static, PS, TL, AR, O, M>
{
  /// Reserves owned backing storage and initializes a concurrent sharded epoch arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    opts.validate::<PS>()?;
    let region = Region::try_new(opts.memory(), granule_size(PS))?;
    Self::build_from_region(region, opts)
  }
}

impl<'a, const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncEpochArena<'a, PS, TL, AR, O, M>
{
  /// Exclusively borrows an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    opts.validate_external_slice::<PS>()?;
    let region = Region::try_from_slice(buf, granule_size(PS))?;
    Self::build_from_region(region, opts)
  }

  fn build_from_region(region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let min_g = sync_epoch_min_data_granules::<PS>(opts)?;
    let zero_on_free = opts.memory().zero_on_free();
    let epoch_opts = opts.epoch();
    let backend = SyncEpochInner {
      region,
      _invariant: PhantomData,
      _cfg: PhantomData,
    };
    let cell = SyncCell::build(
      backend,
      opts,
      min_g,
      None,
      None,
      Some(0),
      |_, _, epoch_dir, _, root, _, _, _, _| {
        let dir = epoch_dir.ok_or(InitError::InvalidOptions)?;
        Ok(EpochOnlyShard {
          epoch: SyncEpochShard::new(dir, root, epoch_opts, zero_on_free)?,
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// Borrows a copyable `Send + Sync` epoch view sharing this arena.
  pub fn epoch(&self) -> SyncEpochArenaRef<'_, 'a, PS, TL, AR, O, M> {
    SyncEpochRef { cell: &self.cell }
  }

  /// Moves the arena into an `Arc`-backed shared handle without moving its backing region.
  pub fn into_handle(self) -> SyncEpochArenaHandle<'a, PS, TL, AR, O, M> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_epoch_methods!();
  sync_owned_try_destroy!();
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads; moving the arena
// preserves all live allocation addresses.
unsafe impl<const PS: u32, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy> Allocator
  for SyncEpochArena<'_, PS, TL, AR, O, M>
{
  sync_allocator_impl!(true);
}

/// Sharded concurrent (`Send + Sync`) composite Slab + direct `HugeSpan` + TLSF arena.
pub struct SyncSlabTlsfArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  P: TlsfProfile = DefaultTlsfProfile,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: SyncCell<SyncSlabTlsfInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, P, O, M>>,
}

impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabTlsfArena<'static, PS, S, C, T, P, O, M>
{
  /// Reserves owned backing storage and initializes a concurrent Slab + TLSF arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_slab_tlsf::<PS, S, P>()?;
    let region = Region::try_new(opts.memory(), granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }
}

impl<
  'a,
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabTlsfArena<'a, PS, S, C, T, P, O, M>
{
  /// Exclusively borrows an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_slab_tlsf_external_slice::<PS, S, P>()?;
    let region = Region::try_from_slice(buf, granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }

  fn build_from_region(region: Region<'a>, opts: Options, span_g: u32) -> Result<Self, InitError> {
    let slab_min = SlabCore::<C, T, PS, S>::min_data_granules()?;
    let tlsf_min = CompositeTlsf::<P, PS>::min_data_granules(span_g)?;
    let min_g = slab_min
      .checked_add(tlsf_min)
      .ok_or(InitError::CapacityTooSmall)?;
    let zero_on_free = opts.memory().zero_on_free();
    let tlsf_opts = opts.tlsf();
    let backend = SyncSlabTlsfInner {
      region,
      _invariant: PhantomData,
      _cfg: PhantomData,
    };
    let cell = SyncCell::build(
      backend,
      opts,
      min_g,
      Some(0),
      Some(1),
      None,
      |slab_dir, tlsf_dir, _, pagemap, root, meta_bytes, num_data_g, usable_len, _poison| {
        let s_dir = slab_dir.ok_or(InitError::InvalidOptions)?;
        let t_dir = tlsf_dir.ok_or(InitError::InvalidOptions)?;
        Ok(SlabTlsfShard {
          slab: SyncSlabShard::new(
            s_dir,
            root,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
          tlsf: SyncTlsfShard::new(
            t_dir,
            pagemap,
            root,
            meta_bytes,
            num_data_g,
            usable_len,
            span_g,
            tlsf_opts,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// Moves the arena into an `Arc`-backed shared handle without moving its backing region.
  pub fn into_handle(self) -> SyncSlabTlsfArenaHandle<'a, PS, S, C, T, P, O, M> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_slab_methods!();
  sync_tlsf_methods!();
  sync_owned_try_destroy!();
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads; moving the arena
// preserves all live allocation addresses.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for SyncSlabTlsfArena<'_, PS, S, C, T, P, O, M>
{
  sync_allocator_impl!(false);
}

/// Sharded concurrent (`Send + Sync`) dual-view TLSF + `HugeSpan` and Epoch arena.
pub struct SyncTlsfEpochArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  P: TlsfProfile = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: SyncCell<SyncTlsfEpochInner<'a, PAGE_SHIFT, P, TAIL_LIFO, AUTO_RESET, O, M>>,
}

impl<const PS: u32, P: TlsfProfile, const TL: bool, const AR: bool, O: OomPolicy, M: MetricsPolicy>
  SyncTlsfEpochArena<'static, PS, P, TL, AR, O, M>
{
  /// Reserves owned backing storage and initializes a concurrent TLSF + Epoch arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_tlsf_epoch::<PS, P>()?;
    let region = Region::try_new(opts.memory(), granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }
}

impl<
  'a,
  const PS: u32,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncTlsfEpochArena<'a, PS, P, TL, AR, O, M>
{
  /// Exclusively borrows an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_tlsf_epoch_external_slice::<PS, P>()?;
    let region = Region::try_from_slice(buf, granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }

  fn build_from_region(region: Region<'a>, opts: Options, span_g: u32) -> Result<Self, InitError> {
    let tlsf_min = CompositeTlsf::<P, PS>::min_data_granules(span_g)?;
    let epoch_min = sync_epoch_min_data_granules::<PS>(opts)?;
    let min_g = tlsf_min
      .checked_add(epoch_min)
      .ok_or(InitError::CapacityTooSmall)?;
    let zero_on_free = opts.memory().zero_on_free();
    let tlsf_opts = opts.tlsf();
    let epoch_opts = opts.epoch();
    let backend = SyncTlsfEpochInner {
      region,
      _invariant: PhantomData,
      _cfg: PhantomData,
    };
    let cell = SyncCell::build(
      backend,
      opts,
      min_g,
      None,
      Some(0),
      Some(1),
      |_, tlsf_dir, epoch_dir, pagemap, root, meta_bytes, num_data_g, usable_len, _poison| {
        let t_dir = tlsf_dir.ok_or(InitError::InvalidOptions)?;
        let e_dir = epoch_dir.ok_or(InitError::InvalidOptions)?;
        Ok(TlsfEpochShard {
          tlsf: SyncTlsfShard::new(
            t_dir,
            pagemap,
            root,
            meta_bytes,
            num_data_g,
            usable_len,
            span_g,
            tlsf_opts,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
          epoch: SyncEpochShard::new(e_dir, root, epoch_opts, zero_on_free)?,
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// Borrows a copyable `Send + Sync` epoch view sharing this arena.
  pub fn epoch(&self) -> SyncTlsfEpochArenaRef<'_, 'a, PS, P, TL, AR, O, M> {
    SyncEpochRef { cell: &self.cell }
  }

  /// Moves the arena into an `Arc`-backed shared handle without moving its backing region.
  pub fn into_handle(self) -> SyncTlsfEpochArenaHandle<'a, PS, P, TL, AR, O, M> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_tlsf_methods!();
  sync_epoch_methods!();
  sync_owned_try_destroy!();
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads; moving the arena
// preserves all live allocation addresses.
unsafe impl<
  const PS: u32,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for SyncTlsfEpochArena<'_, PS, P, TL, AR, O, M>
{
  sync_allocator_impl!(false);
}

/// Sharded concurrent (`Send + Sync`) dual-view Slab and Epoch arena.
pub struct SyncSlabEpochArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: SyncCell<
    SyncSlabEpochInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, TAIL_LIFO, AUTO_RESET, O, M>,
  >,
}

impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabEpochArena<'static, PS, S, C, T, TL, AR, O, M>
{
  /// Reserves owned backing storage and initializes a concurrent Slab + Epoch arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    opts.validate_slab_epoch::<PS, S>()?;
    let region = Region::try_new(opts.memory(), granule_size(PS))?;
    Self::build_from_region(region, opts)
  }
}

impl<
  'a,
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncSlabEpochArena<'a, PS, S, C, T, TL, AR, O, M>
{
  /// Exclusively borrows an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    opts.validate_slab_epoch_external_slice::<PS, S>()?;
    let region = Region::try_from_slice(buf, granule_size(PS))?;
    Self::build_from_region(region, opts)
  }

  fn build_from_region(region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let slab_min = SlabCore::<C, T, PS, S>::min_data_granules()?;
    let epoch_min = sync_epoch_min_data_granules::<PS>(opts)?;
    let min_g = slab_min
      .checked_add(epoch_min)
      .ok_or(InitError::CapacityTooSmall)?;
    let zero_on_free = opts.memory().zero_on_free();
    let epoch_opts = opts.epoch();
    let backend = SyncSlabEpochInner {
      region,
      _invariant: PhantomData,
      _cfg: PhantomData,
    };
    let cell = SyncCell::build(
      backend,
      opts,
      min_g,
      Some(0),
      None,
      Some(1),
      |slab_dir, _, epoch_dir, _, root, _, _, _, _poison| {
        let s_dir = slab_dir.ok_or(InitError::InvalidOptions)?;
        let e_dir = epoch_dir.ok_or(InitError::InvalidOptions)?;
        Ok(SlabEpochShard {
          slab: SyncSlabShard::new(
            s_dir,
            root,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
          epoch: SyncEpochShard::new(e_dir, root, epoch_opts, zero_on_free)?,
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// Borrows a copyable `Send + Sync` epoch view sharing this arena.
  pub fn epoch(&self) -> SyncSlabEpochArenaRef<'_, 'a, PS, S, C, T, TL, AR, O, M> {
    SyncEpochRef { cell: &self.cell }
  }

  /// Moves the arena into an `Arc`-backed shared handle without moving its backing region.
  pub fn into_handle(self) -> SyncSlabEpochArenaHandle<'a, PS, S, C, T, TL, AR, O, M> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_slab_methods!();
  sync_epoch_methods!();
  sync_owned_try_destroy!();
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads; moving the arena
// preserves all live allocation addresses.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for SyncSlabEpochArena<'_, PS, S, C, T, TL, AR, O, M>
{
  sync_allocator_impl!(false);
}

/// Sharded concurrent (`Send + Sync`) full hybrid dual-view arena combining Slab, direct
/// `HugeSpan`, TLSF, and Epoch engines over one shared granule pool.
pub struct SyncHybridArena<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C: SizeClassTable = DefaultSlabClasses,
  T: FreeTracker = IntrusiveFreelist,
  P: TlsfProfile = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O: OomPolicy = ReturnError,
  M: MetricsPolicy = NoMetrics,
> {
  cell: SyncCell<
    SyncHybridInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, P, TAIL_LIFO, AUTO_RESET, O, M>,
  >,
}

impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncHybridArena<'static, PS, S, C, T, P, TL, AR, O, M>
{
  /// Reserves owned backing storage and initializes a concurrent hybrid arena.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_hybrid::<PS, S, P>()?;
    let region = Region::try_new(opts.memory(), granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }
}

impl<
  'a,
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> SyncHybridArena<'a, PS, S, C, T, P, TL, AR, O, M>
{
  /// Exclusively borrows an uninitialized byte slice for the arena's full lifetime.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    opts.validate_sync()?;
    let span_g = opts.validate_hybrid_external_slice::<PS, S, P>()?;
    let region = Region::try_from_slice(buf, granule_size(PS))?;
    Self::build_from_region(region, opts, span_g)
  }

  fn build_from_region(region: Region<'a>, opts: Options, span_g: u32) -> Result<Self, InitError> {
    let slab_min = SlabCore::<C, T, PS, S>::min_data_granules()?;
    let tlsf_min = CompositeTlsf::<P, PS>::min_data_granules(span_g)?;
    let epoch_min = sync_epoch_min_data_granules::<PS>(opts)?;
    let min_g = slab_min
      .checked_add(tlsf_min)
      .and_then(|v| v.checked_add(epoch_min))
      .ok_or(InitError::CapacityTooSmall)?;
    let zero_on_free = opts.memory().zero_on_free();
    let tlsf_opts = opts.tlsf();
    let epoch_opts = opts.epoch();
    let backend = SyncHybridInner {
      region,
      _invariant: PhantomData,
      _cfg: PhantomData,
    };
    let cell = SyncCell::build(
      backend,
      opts,
      min_g,
      Some(0),
      Some(1),
      Some(2),
      |slab_dir,
       tlsf_dir,
       epoch_dir,
       pagemap,
       root,
       meta_bytes,
       num_data_g,
       usable_len,
       _poison| {
        let s_dir = slab_dir.ok_or(InitError::InvalidOptions)?;
        let t_dir = tlsf_dir.ok_or(InitError::InvalidOptions)?;
        let e_dir = epoch_dir.ok_or(InitError::InvalidOptions)?;
        Ok(HybridShard {
          slab: SyncSlabShard::new(
            s_dir,
            root,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
          tlsf: SyncTlsfShard::new(
            t_dir,
            pagemap,
            root,
            meta_bytes,
            num_data_g,
            usable_len,
            span_g,
            tlsf_opts,
            zero_on_free,
            #[cfg(rarena_asan_poison)]
            _poison,
          ),
          epoch: SyncEpochShard::new(e_dir, root, epoch_opts, zero_on_free)?,
        })
      },
    )?;
    Ok(Self { cell })
  }

  /// Borrows a copyable `Send + Sync` epoch view sharing this arena.
  pub fn epoch(&self) -> SyncHybridArenaRef<'_, 'a, PS, S, C, T, P, TL, AR, O, M> {
    SyncEpochRef { cell: &self.cell }
  }

  /// Moves the arena into an `Arc`-backed shared handle without moving its backing region.
  pub fn into_handle(self) -> SyncHybridArenaHandle<'a, PS, S, C, T, P, TL, AR, O, M> {
    SyncHandle {
      cell: Arc::new(self.cell),
    }
  }

  sync_control_methods!();
  sync_slab_methods!();
  sync_tlsf_methods!();
  sync_epoch_methods!();
  sync_owned_try_destroy!();
}

// SAFETY: `SyncCell` synchronizes every shard and pool mutation across threads; moving the arena
// preserves all live allocation addresses.
unsafe impl<
  const PS: u32,
  const S: u32,
  C: SizeClassTable,
  T: FreeTracker,
  P: TlsfProfile,
  const TL: bool,
  const AR: bool,
  O: OomPolicy,
  M: MetricsPolicy,
> Allocator for SyncHybridArena<'_, PS, S, C, T, P, TL, AR, O, M>
{
  sync_allocator_impl!(false);
}

// ---------------------------------------------------------------------------
// Borrowed Views (`SyncEpochRef`) and Shared `Arc` Handles (`SyncHandle`, `SyncEpochHandle`)
// ---------------------------------------------------------------------------

/// Copyable, `Send + Sync` borrowed epoch view sharing its parent concurrent arena.
pub struct SyncEpochRef<'b, A: SyncEpochBackend> {
  cell: &'b SyncCell<A>,
}

impl<A: SyncEpochBackend> Copy for SyncEpochRef<'_, A> {}

impl<A: SyncEpochBackend> Clone for SyncEpochRef<'_, A> {
  #[inline]
  fn clone(&self) -> Self {
    *self
  }
}

impl<A: SyncEpochBackend> SyncEpochRef<'_, A> {
  sync_control_methods!();
  sync_epoch_methods!();
}

impl<A: SyncEpochBackend + SyncSlabBackend> SyncEpochRef<'_, A> {
  sync_slab_methods!();
}

impl<A: SyncEpochBackend + SyncTlsfBackend> SyncEpochRef<'_, A> {
  sync_tlsf_methods!();
}

// SAFETY: `SyncEpochRef` borrows `&SyncCell<A>`, whose operations are thread-safe.
unsafe impl<A: SyncEpochBackend> Allocator for SyncEpochRef<'_, A> {
  sync_allocator_impl!(true);
}

/// Cloneable `Arc`-backed primary handle for a concurrent sharded arena.
pub struct SyncHandle<A: SyncArenaBackend> {
  cell: Arc<SyncCell<A>>,
}

impl<A: SyncArenaBackend> Clone for SyncHandle<A> {
  #[inline]
  fn clone(&self) -> Self {
    Self {
      cell: Arc::clone(&self.cell),
    }
  }
}

impl<A: SyncArenaBackend> SyncHandle<A> {
  sync_control_methods!();

  /// Destroys the underlying arena if this is the sole remaining handle and zero live allocations
  /// or stalled remote-free queues exist.
  ///
  /// Returns `DestroyError::SharedHandles { strong_count }` (with `strong_count >= 2`) if sibling
  /// handles remain live, or `DestroyError::Busy { live_allocs }` if allocations remain live.
  pub fn try_destroy(mut self) -> Result<(), (Self, DestroyError)> {
    loop {
      if let Some(cell) = Arc::get_mut(&mut self.cell) {
        let (live_allocs, any_stalled) = cell.drain_and_count_live();
        if live_allocs == 0 && !any_stalled {
          drop(self);
          return Ok(());
        }
        return Err((self, DestroyError::Busy { live_allocs }));
      }
      let strong_count = Arc::strong_count(&self.cell);
      if strong_count > 1 {
        return Err((self, DestroyError::SharedHandles { strong_count }));
      }
      // Sibling handle dropped between `Arc::get_mut` and `Arc::strong_count`; retry.
    }
  }
}

impl<A: SyncSlabBackend> SyncHandle<A> {
  sync_slab_methods!();
}

impl<A: SyncTlsfBackend> SyncHandle<A> {
  sync_tlsf_methods!();
}

impl<A: SyncEpochBackend> SyncHandle<A> {
  /// Clones the shared `Arc<SyncCell<A>>` into an epoch-view handle.
  #[inline]
  pub fn epoch(&self) -> SyncEpochHandle<A> {
    SyncEpochHandle {
      cell: Arc::clone(&self.cell),
    }
  }

  sync_epoch_methods!();
}

// SAFETY: Every clone shares the same thread-safe `SyncCell<A>`.
unsafe impl<A: SyncArenaBackend> Allocator for SyncHandle<A> {
  sync_allocator_impl!(false);
}

/// Cloneable `Arc`-backed epoch-view handle sharing the exact same concurrent arena as its
/// primary [`SyncHandle`].
pub struct SyncEpochHandle<A: SyncEpochBackend> {
  cell: Arc<SyncCell<A>>,
}

impl<A: SyncEpochBackend> Clone for SyncEpochHandle<A> {
  #[inline]
  fn clone(&self) -> Self {
    Self {
      cell: Arc::clone(&self.cell),
    }
  }
}

impl<A: SyncEpochBackend> SyncEpochHandle<A> {
  sync_control_methods!();
  sync_epoch_methods!();
}

impl<A: SyncEpochBackend + SyncSlabBackend> SyncEpochHandle<A> {
  sync_slab_methods!();
}

impl<A: SyncEpochBackend + SyncTlsfBackend> SyncEpochHandle<A> {
  sync_tlsf_methods!();
}

// SAFETY: Every clone shares the same thread-safe `SyncCell<A>`.
unsafe impl<A: SyncEpochBackend> Allocator for SyncEpochHandle<A> {
  sync_allocator_impl!(true);
}

// ---------------------------------------------------------------------------
// Public Type Aliases for Borrowed Epoch Views & Shared Handles
// ---------------------------------------------------------------------------

/// Borrowed epoch view of a [`SyncEpochArena`].
pub type SyncEpochArenaRef<
  'b,
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochRef<'b, SyncEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Borrowed epoch view of a [`SyncTlsfEpochArena`].
pub type SyncTlsfEpochArenaRef<
  'b,
  'a,
  const PAGE_SHIFT: u32 = 16,
  P = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochRef<'b, SyncTlsfEpochInner<'a, PAGE_SHIFT, P, TAIL_LIFO, AUTO_RESET, O, M>>;

/// Borrowed epoch view of a [`SyncSlabEpochArena`].
pub type SyncSlabEpochArenaRef<
  'b,
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochRef<
  'b,
  SyncSlabEpochInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, TAIL_LIFO, AUTO_RESET, O, M>,
>;

/// Borrowed epoch view of a [`SyncHybridArena`].
pub type SyncHybridArenaRef<
  'b,
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  P = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochRef<
  'b,
  SyncHybridInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, P, TAIL_LIFO, AUTO_RESET, O, M>,
>;

/// `Arc`-backed shared primary handle for a [`SyncSlabArena`].
pub type SyncSlabArenaHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  O = ReturnError,
  M = NoMetrics,
> = SyncHandle<SyncSlabInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, O, M>>;

/// `Arc`-backed shared primary handle for a [`SyncTlsfArena`].
pub type SyncTlsfArenaHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  P = DefaultTlsfProfile,
  O = ReturnError,
  M = NoMetrics,
> = SyncHandle<SyncTlsfInner<'a, PAGE_SHIFT, P, O, M>>;

/// `Arc`-backed shared primary handle for a [`SyncEpochArena`].
pub type SyncEpochArenaHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncHandle<SyncEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// `Arc`-backed shared epoch handle for a [`SyncEpochArena`].
pub type SyncEpochArenaEpochHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochHandle<SyncEpochInner<'a, PAGE_SHIFT, TAIL_LIFO, AUTO_RESET, O, M>>;

/// `Arc`-backed shared primary handle for a [`SyncSlabTlsfArena`].
pub type SyncSlabTlsfArenaHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  P = DefaultTlsfProfile,
  O = ReturnError,
  M = NoMetrics,
> = SyncHandle<SyncSlabTlsfInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, P, O, M>>;

/// `Arc`-backed shared primary handle for a [`SyncTlsfEpochArena`].
pub type SyncTlsfEpochArenaHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  P = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncHandle<SyncTlsfEpochInner<'a, PAGE_SHIFT, P, TAIL_LIFO, AUTO_RESET, O, M>>;

/// `Arc`-backed shared epoch handle for a [`SyncTlsfEpochArena`].
pub type SyncTlsfEpochArenaEpochHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  P = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochHandle<SyncTlsfEpochInner<'a, PAGE_SHIFT, P, TAIL_LIFO, AUTO_RESET, O, M>>;

/// `Arc`-backed shared primary handle for a [`SyncSlabEpochArena`].
pub type SyncSlabEpochArenaHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncHandle<
  SyncSlabEpochInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, TAIL_LIFO, AUTO_RESET, O, M>,
>;

/// `Arc`-backed shared epoch handle for a [`SyncSlabEpochArena`].
pub type SyncSlabEpochArenaEpochHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochHandle<
  SyncSlabEpochInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, TAIL_LIFO, AUTO_RESET, O, M>,
>;

/// `Arc`-backed shared primary handle for a [`SyncHybridArena`].
pub type SyncHybridArenaHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  P = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncHandle<
  SyncHybridInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, P, TAIL_LIFO, AUTO_RESET, O, M>,
>;

/// `Arc`-backed shared epoch handle for a [`SyncHybridArena`].
pub type SyncHybridArenaEpochHandle<
  'a,
  const PAGE_SHIFT: u32 = 16,
  const SMALL_MAX_SHIFT: u32 = 13,
  C = DefaultSlabClasses,
  T = IntrusiveFreelist,
  P = DefaultTlsfProfile,
  const TAIL_LIFO: bool = true,
  const AUTO_RESET: bool = true,
  O = ReturnError,
  M = NoMetrics,
> = SyncEpochHandle<
  SyncHybridInner<'a, PAGE_SHIFT, SMALL_MAX_SHIFT, C, T, P, TAIL_LIFO, AUTO_RESET, O, M>,
>;

const _: () = {
  const fn assert_traits<T: Send + Sync + UnwindSafe + RefUnwindSafe>() {}
  assert_traits::<SyncSlabArena<'static>>();
  assert_traits::<SyncTlsfArena<'static>>();
  assert_traits::<SyncEpochArena<'static>>();
  assert_traits::<SyncSlabTlsfArena<'static>>();
  assert_traits::<SyncTlsfEpochArena<'static>>();
  assert_traits::<SyncSlabEpochArena<'static>>();
  assert_traits::<SyncHybridArena<'static>>();
  assert_traits::<SyncHybridArenaRef<'static, 'static>>();
  assert_traits::<SyncHybridArenaHandle<'static>>();
  assert_traits::<SyncHybridArenaEpochHandle<'static>>();
};

#[cfg(test)]
mod tests;
