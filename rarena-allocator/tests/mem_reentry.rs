#![cfg(all(feature = "mem", feature = "std"))]

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  cell::{Cell, RefCell},
  ptr::{self, NonNull},
};
use std::alloc::System;

use rarena_allocator::mem::{
  BackingKind, BitmapTracker, ControlError, DefaultSlabClasses, DefaultTlsfProfile,
  DetailedMetrics, EpochOptions, FallbackGlobal, IntrusiveFreelist, LocalEpochArena,
  LocalEpochArenaHandle, LocalHybridArena, LocalHybridEpochHandle, LocalHybridHandle,
  LocalSlabArena, LocalSlabArenaHandle, LocalTlsfArena, LocalTlsfArenaHandle, MemoryOptions,
  Options, PurgeMode, ResetError, TlsfOptions,
};

struct HookAllocator;

thread_local! {
  static THREAD_ALLOC_CALLS: Cell<usize> = const { Cell::new(0) };
  static IN_HOOK: Cell<bool> = const { Cell::new(false) };
  static FAIL_NEXT_GLOBAL: Cell<bool> = const { Cell::new(false) };
  static ON_ALLOC_HOOK: Cell<Option<fn()>> = const { Cell::new(None) };
  static ON_DEALLOC_HOOK: Cell<Option<fn()>> = const { Cell::new(None) };
}

fn bump_thread_allocs() {
  let _ = THREAD_ALLOC_CALLS.try_with(|c| c.set(c.get().wrapping_add(1)));
}

type HookSlot = std::thread::LocalKey<Cell<Option<fn()>>>;

fn run_hook(slot: &'static HookSlot) {
  let _ = IN_HOOK.try_with(|in_hook| {
    if in_hook.get() {
      return;
    }
    if let Ok(Some(hook)) = slot.try_with(|h| h.take()) {
      in_hook.set(true);
      hook();
      in_hook.set(false);
    }
  });
}

// SAFETY: delegates all actual allocations to std::alloc::System with optional deterministic
// test-only hooks and failure injection.
unsafe impl GlobalAlloc for HookAllocator {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    bump_thread_allocs();
    run_hook(&ON_ALLOC_HOOK);
    if FAIL_NEXT_GLOBAL
      .try_with(|f| f.replace(false))
      .unwrap_or(false)
    {
      return ptr::null_mut();
    }
    // SAFETY: delegated to System.
    unsafe { System.alloc(layout) }
  }

  unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
    bump_thread_allocs();
    run_hook(&ON_ALLOC_HOOK);
    if FAIL_NEXT_GLOBAL
      .try_with(|f| f.replace(false))
      .unwrap_or(false)
    {
      return ptr::null_mut();
    }
    // SAFETY: delegated to System.
    unsafe { System.alloc_zeroed(layout) }
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    run_hook(&ON_DEALLOC_HOOK);
    // SAFETY: delegated to System.
    unsafe { System.dealloc(ptr, layout) }
  }

  unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
    bump_thread_allocs();
    run_hook(&ON_ALLOC_HOOK);
    if FAIL_NEXT_GLOBAL
      .try_with(|f| f.replace(false))
      .unwrap_or(false)
    {
      return ptr::null_mut();
    }
    // SAFETY: delegated to System.
    unsafe { System.realloc(ptr, layout, new_size) }
  }
}

#[global_allocator]
static GLOBAL: HookAllocator = HookAllocator;

type TestHandle = LocalEpochArenaHandle<'static, 12, true, true, FallbackGlobal, DetailedMetrics>;

struct ReentryState {
  handle: Option<TestHandle>,
  reg_ptr: NonNull<u8>,
  ran: bool,
}

thread_local! {
  static REENTRY_STATE: RefCell<Option<ReentryState>> = const { RefCell::new(None) };
}

#[test]
fn c3_r64_reentry_during_pinned_external_and_handle_drop() {
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(4 * 4096),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1)
        .with_max_chunks(Some(1)),
    );
  let arena =
    LocalEpochArena::<12, true, true, FallbackGlobal, DetailedMetrics>::try_new(opts).unwrap();
  let handle = arena.into_handle();
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let reg = handle.allocate(l64).unwrap();

  REENTRY_STATE.with(|c| {
    *c.borrow_mut() = Some(ReentryState {
      handle: Some(handle.clone()),
      reg_ptr: reg.cast(),
      ran: false,
    });
  });

  fn non_retaining_hook() {
    REENTRY_STATE.with(|cell| {
      let mut guard = cell.borrow_mut();
      let st = guard.as_mut().expect("state");
      let h = st.handle.take().expect("extra clone");

      let zst = Layout::from_size_align(0, 8).unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let l128 = Layout::from_size_align(128, 8).unwrap();

      // Pure ZST succeeds with zero counter changes during PinnedExternal.
      assert_eq!(h.allocate(zst).unwrap().len(), 0);
      // SAFETY: zst has size 0.
      unsafe {
        h.deallocate(zst.dangling_ptr(), zst);
        assert_eq!(h.grow(zst.dangling_ptr(), zst, zst).unwrap().len(), 0);
        assert_eq!(h.shrink(zst.dangling_ptr(), zst, zst).unwrap().len(), 0);
      }

      // Nonzero alloc/grow/shrink(>0) rejected without touching DetailedMetrics::failed_alloc_count.
      assert!(h.allocate(l64).is_err());
      // SAFETY: reg_ptr is live with l64.
      unsafe {
        assert!(h.grow(st.reg_ptr, l64, l128).is_err());
        assert!(
          h.shrink(st.reg_ptr, l64, Layout::from_size_align(32, 8).unwrap())
            .is_err()
        );
      }

      // Maintenance ops return InFlight.
      assert_eq!(h.stats(), Err(ControlError::InFlight));
      assert_eq!(h.take_diagnostics(), Err(ControlError::InFlight));
      assert_eq!(h.purge(PurgeMode::ToPool), Err(ControlError::InFlight));
      assert_eq!(h.advance_epoch(), Err(ControlError::InFlight));
      assert_eq!(h.reset_idle(), Err(ControlError::InFlight));
      assert_eq!(h.try_reset_all(), Err(ResetError::InFlight));

      // Drop this external handle clone while PinnedExternal is active.
      drop(h);
      st.ran = true;
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(non_retaining_hook)));
  // Oversize (> 4 KiB with max_chunks = 1) triggers FallbackGlobal -> PinnedExternal!
  let l8k = Layout::from_size_align(8192, 8).unwrap();
  let fb_blk = handle.allocate(l8k).expect("fallback allocate");
  let ran = REENTRY_STATE.with(|c| c.borrow_mut().take().unwrap().ran);
  assert!(ran, "reentry hook must have executed during PinnedExternal");

  let st = handle.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.region_live_allocs(), 1);
  assert_eq!(st.fallback_live_allocs(), 1);
  assert_eq!(st.retained_region_frees(), 0);
  assert_eq!(st.retained_fallback_frees(), 0);
  // Pre-admission rejections MUST NOT increment failed_alloc_count!
  assert_eq!(m.failed_alloc_count(), 0);
  let diag = handle.take_diagnostics().unwrap();
  assert_eq!(diag.oom_events(), 0);
  assert_eq!(diag.fallback_events(), 1);
  // 3 allocator rejections (alloc, grow, shrink) + 6 maintenance rejections = 9.
  assert_eq!(diag.reentry_rejected_events(), 9);

  // Clean up both blocks -> ZERO leaks!
  // SAFETY: fb_blk and reg are live with l8k and l64.
  unsafe {
    handle.deallocate(fb_blk.cast(), l8k);
    handle.deallocate(reg.cast(), l64);
  }
  assert_eq!(handle.stats().unwrap().total_live_allocs(), 0);
}

#[test]
fn r64_global_to_global_realloc_failure_increments_failed_and_oom() {
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(4 * 4096),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1)
        .with_max_chunks(Some(1)),
    );
  let arena =
    LocalEpochArena::<12, true, true, FallbackGlobal, DetailedMetrics>::try_new(opts).unwrap();

  // Allocate directly on Global via fallback. The two granules that an empty arena has are too few.
  let l12k = Layout::from_size_align(12_288, 8).unwrap();
  let l16k = Layout::from_size_align(16384, 8).unwrap();
  let l4k = Layout::from_size_align(4096, 8).unwrap();
  let blk = arena.allocate(l12k).expect("fallback alloc");
  // SAFETY: blk is live with 12288 bytes.
  unsafe { blk.cast::<u8>().as_ptr().write_bytes(0x5C, 12_288) };
  let _ = arena.take_diagnostics().unwrap();

  // Inject Global failure on grow, grow_zeroed, and shrink!
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: blk is live on Global with l12k.
  assert!(unsafe { arena.grow(blk.cast(), l12k, l16k) }.is_err());

  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: blk is live on Global with l12k.
  assert!(unsafe { arena.grow_zeroed(blk.cast(), l12k, l16k) }.is_err());

  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: blk is live on Global with l12k.
  assert!(unsafe { arena.shrink(blk.cast(), l12k, l4k) }.is_err());

  // Entire previous Global block remains intact.
  // SAFETY: failed reallocs preserve the entire previous block.
  unsafe {
    let slice = core::slice::from_raw_parts(blk.cast::<u8>().as_ptr(), 12_288);
    assert!(slice.iter().all(|&b| b == 0x5C));
  }

  let st = arena.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.fallback_live_allocs(), 1);
  assert_eq!(m.failed_alloc_count(), 3);
  assert_eq!(m.realloc_count(), 0);
  let diag = arena.take_diagnostics().unwrap();
  assert_eq!(diag.oom_events(), 3);
  assert_eq!(diag.fallback_events(), 0);

  // SAFETY: blk is live on Global with l12k.
  unsafe { arena.deallocate(blk.cast(), l12k) };
  assert_eq!(arena.stats().unwrap().total_live_allocs(), 0);
}

#[cfg(all(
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
#[test]
fn c8_tls_initializing_and_closing_reentry() {
  use rarena_allocator::mem::{
    DestroyError, InitError, LocalEpochInner, TlsControlError, tls::define_tls_arena,
  };

  define_tls_arena!(struct TlsReentry: LocalEpochInner<'static, 12, true, true, FallbackGlobal, DetailedMetrics>;);

  std::thread::spawn(|| {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(4 * 4096),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(4096));

    fn init_hook() {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(4 * 4096),
        )
        .with_epoch(EpochOptions::new().with_chunk_size(4096));
      let handle = TlsReentry::new();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      assert_eq!(TlsReentry::init(opts), Err(InitError::InFlight));
      assert_eq!(TlsReentry::try_destroy(), Err(DestroyError::InFlight));
      assert_eq!(TlsReentry::stats(), Err(TlsControlError::InFlight));
      assert!(handle.allocate(l64).is_err());
      // Nonzero deallocate during Initializing is a no-op (no retained_*_frees!).
      // SAFETY: slot is Initializing so no live arena is touched.
      unsafe { handle.deallocate(l64.dangling_ptr(), l64) };
    }

    ON_ALLOC_HOOK.with(|h| h.set(Some(init_hook)));
    TlsReentry::init(opts).expect("tls init");

    let st = TlsReentry::stats().unwrap();
    assert_eq!(st.retained_region_frees(), 0);
    assert_eq!(st.retained_fallback_frees(), 0);
    let diag = TlsReentry::take_diagnostics().unwrap();
    assert_eq!(diag.reentry_rejected_events(), 5);

    fn close_hook() {
      let handle = TlsReentry::new();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      assert_eq!(TlsReentry::try_destroy(), Err(DestroyError::InFlight));
      assert_eq!(TlsReentry::stats(), Err(TlsControlError::InFlight));
      assert!(handle.allocate(l64).is_err());
    }

    ON_DEALLOC_HOOK.with(|h| h.set(Some(close_hook)));
    TlsReentry::try_destroy().expect("tls destroy");
    assert_eq!(TlsReentry::stats(), Err(TlsControlError::NotInitialized));
  })
  .join()
  .expect("worker thread panicked");
}

#[test]
fn c10_w3_zero_harness_allocations_during_timed_window() {
  use rarena_allocator::mem::{NoMetrics, ReturnError};

  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(512 * 1024),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(2),
    );
  let arena = LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_new(opts).unwrap();
  let mut bufs: Vec<(NonNull<u8>, Layout)> = Vec::with_capacity(14);
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l256 = Layout::from_size_align(256, 8).unwrap();

  let before = THREAD_ALLOC_CALLS.with(Cell::get);
  for _ in 0..8 {
    bufs.clear();
    for _ in 0..12 {
      let p = arena.allocate(l64).unwrap().cast::<u8>();
      bufs.push((p, l64));
    }
    for _ in 0..2 {
      let p = arena.allocate(l64).unwrap().cast::<u8>();
      // SAFETY: p is live with l64.
      let p = unsafe { arena.grow(p, l64, l256) }.unwrap().cast::<u8>();
      bufs.push((p, l256));
    }
    while let Some((p, l)) = bufs.pop() {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p, l) };
    }
  }
  let after = THREAD_ALLOC_CALLS.with(Cell::get);
  assert_eq!(
    after - before,
    0,
    "W3 hot loop on rarena must perform 0 Global allocations"
  );
  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
}

#[test]
fn c3_r64_tlsf_reentry_during_pinned_external_and_global_realloc_failure() {
  type TlsfHandle =
    LocalTlsfArenaHandle<'static, DefaultTlsfProfile, FallbackGlobal, DetailedMetrics>;

  struct TlsfReentryState {
    handle: Option<TlsfHandle>,
    reg_ptr: NonNull<u8>,
    ran: bool,
  }

  thread_local! {
    static TLSF_REENTRY: RefCell<Option<TlsfReentryState>> = const { RefCell::new(None) };
  }

  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(4096),
  );
  let handle = LocalTlsfArena::<DefaultTlsfProfile, FallbackGlobal, DetailedMetrics>::try_new(opts)
    .unwrap()
    .into_handle();
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let reg = handle.allocate(l64).unwrap();

  TLSF_REENTRY.with(|c| {
    *c.borrow_mut() = Some(TlsfReentryState {
      handle: Some(handle.clone()),
      reg_ptr: reg.cast(),
      ran: false,
    });
  });

  fn tlsf_hook() {
    TLSF_REENTRY.with(|cell| {
      let mut guard = cell.borrow_mut();
      let st = guard.as_mut().expect("state");
      let h = st.handle.take().expect("extra clone");

      let zst = Layout::from_size_align(0, 8).unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let l128 = Layout::from_size_align(128, 8).unwrap();
      let l32 = Layout::from_size_align(32, 8).unwrap();

      assert_eq!(h.allocate(zst).unwrap().len(), 0);
      // SAFETY: zst has size 0.
      unsafe {
        h.deallocate(zst.dangling_ptr(), zst);
        assert_eq!(h.grow(zst.dangling_ptr(), zst, zst).unwrap().len(), 0);
        assert_eq!(h.shrink(zst.dangling_ptr(), zst, zst).unwrap().len(), 0);
      }

      assert!(h.allocate(l64).is_err());
      // SAFETY: reg_ptr is live with l64.
      unsafe {
        assert!(h.grow(st.reg_ptr, l64, l128).is_err());
        assert!(h.shrink(st.reg_ptr, l64, l32).is_err());
      }
      assert_eq!(h.stats(), Err(ControlError::InFlight));
      assert_eq!(h.take_diagnostics(), Err(ControlError::InFlight));
      assert_eq!(h.purge(PurgeMode::ToPool), Err(ControlError::InFlight));

      drop(h);
      st.ran = true;
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(tlsf_hook)));
  let l8k = Layout::from_size_align(8192, 8).unwrap();
  let fb = handle.allocate(l8k).expect("fallback alloc");
  assert!(TLSF_REENTRY.with(|c| c.borrow_mut().take().unwrap().ran));

  let st = handle.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.region_live_allocs(), 1);
  assert_eq!(st.fallback_live_allocs(), 1);
  assert_eq!(m.failed_alloc_count(), 0);
  let diag = handle.take_diagnostics().unwrap();
  assert_eq!(diag.fallback_events(), 1);
  assert_eq!(diag.reentry_rejected_events(), 6);

  // Inject Global -> Global realloc failures and confirm failed_alloc_count & oom_events increment.
  let l16k = Layout::from_size_align(16384, 8).unwrap();
  let l4k = Layout::from_size_align(4096, 8).unwrap();
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: fb is live on Global with l8k.
  assert!(unsafe { handle.grow(fb.cast(), l8k, l16k) }.is_err());
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: fb is live on Global with l8k.
  assert!(unsafe { handle.grow_zeroed(fb.cast(), l8k, l16k) }.is_err());
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: fb is live on Global with l8k.
  assert!(unsafe { handle.shrink(fb.cast(), l8k, l4k) }.is_err());

  assert_eq!(
    handle
      .stats()
      .unwrap()
      .metrics()
      .unwrap()
      .failed_alloc_count(),
    3
  );
  assert_eq!(handle.take_diagnostics().unwrap().oom_events(), 3);

  // SAFETY: fb and reg are live with l8k and l64.
  unsafe {
    handle.deallocate(fb.cast(), l8k);
    handle.deallocate(reg.cast(), l64);
  }
  assert_eq!(handle.stats().unwrap().total_live_allocs(), 0);
}

#[test]
fn c10_w4_w5_zero_harness_allocations_rarena_and_rlsf() {
  use rarena_allocator::mem::{NoMetrics, ReturnError};

  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(512 * 1024),
  );
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(opts).unwrap();
  let mut live: Vec<(NonNull<u8>, Layout)> = Vec::with_capacity(64);
  let l_small = Layout::from_size_align(128, 8).unwrap();
  let l_snap = Layout::from_size_align(64 * 1024, 64).unwrap();
  let l_a0 = Layout::from_size_align(64, 16).unwrap();
  let l_a1 = Layout::from_size_align(256, 64).unwrap();
  let l_a2 = Layout::from_size_align(32, 16).unwrap();

  let before_rarena = THREAD_ALLOC_CALLS.with(Cell::get);
  for _ in 0..4 {
    live.clear();
    for _ in 0..32 {
      live.push((arena.allocate(l_small).unwrap().cast(), l_small));
    }
    let snap = arena.allocate(l_snap).unwrap().cast();
    // SAFETY: snap is live with l_snap.
    unsafe { arena.deallocate(snap, l_snap) };
    for (p, l) in live.drain(..) {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p, l) };
    }
    let p = arena.allocate(l_a0).unwrap().cast();
    // SAFETY: p is live with l_a0 -> l_a1 -> l_a2.
    unsafe {
      let p = arena.grow(p, l_a0, l_a1).unwrap().cast();
      let p = arena.shrink(p, l_a1, l_a2).unwrap().cast();
      arena.deallocate(p, l_a2);
    }
  }
  let after_rarena = THREAD_ALLOC_CALLS.with(Cell::get);
  assert_eq!(
    after_rarena - before_rarena,
    0,
    "W4/W5 hot loops on LocalTlsfArena must perform 0 Global allocations"
  );
  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);

  // Third-party rlsf 0.2 uses integer-to-pointer casts and header alignment assumptions
  // incompatible with Miri's strict-provenance and symbolic-alignment checks.
  #[cfg(not(miri))]
  {
    use core::mem::MaybeUninit;

    let mut rlsf_buf = vec![MaybeUninit::<u8>::uninit(); 512 * 1024];
    #[cfg(target_pointer_width = "64")]
    let mut rlsf_pool = rlsf::Tlsf::<u32, u32, 28, 32>::new();
    #[cfg(target_pointer_width = "32")]
    let mut rlsf_pool = rlsf::Tlsf::<u32, u32, 25, 32>::new();
    rlsf_pool.insert_free_block(&mut rlsf_buf);

    let before_rlsf = THREAD_ALLOC_CALLS.with(Cell::get);
    for _ in 0..4 {
      live.clear();
      for _ in 0..32 {
        live.push((rlsf_pool.allocate(l_small).unwrap(), l_small));
      }
      let snap = rlsf_pool.allocate(l_snap).unwrap();
      // SAFETY: snap is live with l_snap.align().
      unsafe { rlsf_pool.deallocate(snap, l_snap.align()) };
      for (p, l) in live.drain(..) {
        // SAFETY: p is live with l.align().
        unsafe { rlsf_pool.deallocate(p, l.align()) };
      }
      let p = rlsf_pool.allocate(l_a0).unwrap();
      let q = rlsf_pool.allocate(l_a1).unwrap();
      // SAFETY: p and q are disjoint live rlsf blocks.
      unsafe {
        ptr::copy_nonoverlapping(p.as_ptr(), q.as_ptr(), l_a0.size());
        rlsf_pool.deallocate(p, l_a0.align());
        let r = rlsf_pool.allocate(l_a2).unwrap();
        ptr::copy_nonoverlapping(q.as_ptr(), r.as_ptr(), l_a2.size());
        rlsf_pool.deallocate(q, l_a1.align());
        rlsf_pool.deallocate(r, l_a2.align());
      }
    }
    let after_rlsf = THREAD_ALLOC_CALLS.with(Cell::get);
    assert_eq!(
      after_rlsf - before_rlsf,
      0,
      "W4/W5 hot loops on rlsf must perform 0 Global allocations"
    );
  }
}

#[test]
fn slab_reentry_during_pinned_external_and_zero_harness_allocs() {
  use rarena_allocator::mem::{NoMetrics, ReturnError};

  type SlabHandle = LocalSlabArenaHandle<
    'static,
    DefaultSlabClasses,
    IntrusiveFreelist,
    16,
    13,
    FallbackGlobal,
    DetailedMetrics,
  >;

  struct SlabReentry {
    handle: Option<SlabHandle>,
    ran: bool,
  }

  thread_local! {
    static SLAB_REENTRY: RefCell<Option<SlabReentry>> = const { RefCell::new(None) };
  }

  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(256 * 1024),
  );
  let handle = LocalSlabArena::<
    DefaultSlabClasses,
    IntrusiveFreelist,
    16,
    13,
    FallbackGlobal,
    DetailedMetrics,
  >::try_new(opts)
  .unwrap()
  .into_handle();

  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l16k = Layout::from_size_align(16 * 1024, 8).unwrap();
  let reg = handle.allocate(l64).unwrap();

  SLAB_REENTRY.with(|c| {
    *c.borrow_mut() = Some(SlabReentry {
      handle: Some(handle.clone()),
      ran: false,
    });
  });

  fn slab_reentry_hook() {
    SLAB_REENTRY.with(|c| {
      let mut guard = c.borrow_mut();
      let st = guard.as_mut().unwrap();
      let h = st.handle.take().unwrap();
      let zst = Layout::from_size_align(0, 8).unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();

      assert_eq!(h.allocate(zst).unwrap().len(), 0);
      assert!(h.allocate(l64).is_err());
      assert_eq!(h.stats(), Err(ControlError::InFlight));
      assert_eq!(h.purge(PurgeMode::ToPool), Err(ControlError::InFlight));
      assert_eq!(
        h.set_slab_empty_page_cache_limit(0),
        Err(ControlError::InFlight)
      );
      drop(h);
      st.ran = true;
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(slab_reentry_hook)));
  let fb = handle.allocate(l16k).expect("fallback to Global");
  assert!(SLAB_REENTRY.with(|c| c.borrow().as_ref().unwrap().ran));
  assert_eq!(
    handle.take_diagnostics().unwrap().reentry_rejected_events(),
    4
  );

  // SAFETY: fb and reg are live with l16k and l64.
  unsafe {
    handle.deallocate(fb.cast(), l16k);
    handle.deallocate(reg.cast(), l64);
  }
  assert_eq!(handle.stats().unwrap().total_live_allocs(), 0);

  for is_bitmap in [false, true] {
    let mut stack: Vec<(NonNull<u8>, Layout)> = Vec::with_capacity(64);
    let l128 = Layout::from_size_align(128, 8).unwrap();
    if is_bitmap {
      let arena = LocalSlabArena::<
        DefaultSlabClasses,
        BitmapTracker,
        16,
        13,
        ReturnError,
        NoMetrics,
      >::try_new(opts)
      .unwrap();
      let before = THREAD_ALLOC_CALLS.with(Cell::get);
      for _ in 0..4 {
        stack.clear();
        for _ in 0..32 {
          stack.push((arena.allocate(l128).unwrap().cast(), l128));
        }
        while let Some((p, l)) = stack.pop() {
          // SAFETY: p is live with l.
          unsafe { arena.deallocate(p, l) };
        }
      }
      let after = THREAD_ALLOC_CALLS.with(Cell::get);
      assert_eq!(
        after - before,
        0,
        "W1/W2 hot loop on LocalSlabArena[Bitmap] must perform 0 Global allocations"
      );
    } else {
      let arena = LocalSlabArena::<
        DefaultSlabClasses,
        IntrusiveFreelist,
        16,
        13,
        ReturnError,
        NoMetrics,
      >::try_new(opts)
      .unwrap();
      let before = THREAD_ALLOC_CALLS.with(Cell::get);
      for _ in 0..4 {
        stack.clear();
        for _ in 0..32 {
          stack.push((arena.allocate(l128).unwrap().cast(), l128));
        }
        while let Some((p, l)) = stack.pop() {
          // SAFETY: p is live with l.
          unsafe { arena.deallocate(p, l) };
        }
      }
      let after = THREAD_ALLOC_CALLS.with(Cell::get);
      assert_eq!(
        after - before,
        0,
        "W1/W2 hot loop on LocalSlabArena[Freelist] must perform 0 Global allocations"
      );
    }
  }
}

#[test]
fn hybrid_cross_view_reentry_and_zero_harness_allocs() {
  use rarena_allocator::mem::{NoMetrics, ReturnError, SizeClassTable};

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  type HybridHandle = LocalHybridHandle<
    'static,
    Small4K,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    FallbackGlobal,
    DetailedMetrics,
  >;
  type HybridEpoch = LocalHybridEpochHandle<
    'static,
    Small4K,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    FallbackGlobal,
    DetailedMetrics,
  >;

  struct HybridReentry {
    primary: Option<HybridHandle>,
    epoch: Option<HybridEpoch>,
    ran: bool,
  }

  thread_local! {
    static HYBRID_REENTRY: RefCell<Option<HybridReentry>> = const { RefCell::new(None) };
  }

  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(12 * 4096),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    );
  let handle = LocalHybridArena::<
    Small4K,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    FallbackGlobal,
    DetailedMetrics,
  >::try_new(opts)
  .unwrap()
  .into_handle();
  let epoch_handle = handle.epoch();

  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l64k = Layout::from_size_align(64 * 1024, 64).unwrap();
  let reg = handle.allocate(l64).unwrap();

  HYBRID_REENTRY.with(|c| {
    *c.borrow_mut() = Some(HybridReentry {
      primary: Some(handle.clone()),
      epoch: Some(epoch_handle.clone()),
      ran: false,
    });
  });

  fn hybrid_reentry_hook() {
    HYBRID_REENTRY.with(|c| {
      let mut guard = c.borrow_mut();
      let st = guard.as_mut().unwrap();
      let p = st.primary.take().unwrap();
      let e = st.epoch.take().unwrap();
      let zst = Layout::from_size_align(0, 8).unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();

      assert_eq!(p.allocate(zst).unwrap().len(), 0);
      assert_eq!(e.allocate(zst).unwrap().len(), 0);
      assert!(p.allocate(l64).is_err());
      assert!(e.allocate(l64).is_err());
      assert_eq!(p.stats(), Err(ControlError::InFlight));
      assert_eq!(e.advance_epoch(), Err(ControlError::InFlight));
      assert_eq!(e.try_reset_all(), Err(ResetError::InFlight));
      assert_eq!(
        p.set_tlsf_empty_span_cache_limit(0),
        Err(ControlError::InFlight)
      );
      drop(e);
      drop(p);
      st.ran = true;
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(hybrid_reentry_hook)));
  let fb = handle.allocate(l64k).expect("fallback to Global");
  assert!(HYBRID_REENTRY.with(|c| c.borrow().as_ref().unwrap().ran));
  assert_eq!(
    handle.take_diagnostics().unwrap().reentry_rejected_events(),
    6
  );

  // SAFETY: fb and reg are live with l64k and l64.
  unsafe {
    epoch_handle.deallocate(fb.cast(), l64k);
    epoch_handle.deallocate(reg.cast(), l64);
  }
  assert_eq!(handle.stats().unwrap().total_live_allocs(), 0);

  // Verify zero Global allocations across Slab, TLSF, HugeSpan, and Epoch in LocalHybridArena.
  let hot_opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(2 * 1024 * 1024),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(2),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(256 * 1024)
        .with_huge_direct_threshold(256 * 1024),
    );
  let arena = LocalHybridArena::<
    DefaultSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    NoMetrics,
  >::try_new(hot_opts)
  .unwrap();
  let l_slab = Layout::from_size_align(128, 8).unwrap();
  let l_tlsf = Layout::from_size_align(16 * 1024, 64).unwrap();
  let l_huge = Layout::from_size_align(256 * 1024, 64 * 1024).unwrap();

  let before = THREAD_ALLOC_CALLS.with(Cell::get);
  for _ in 0..8 {
    let s = arena.allocate(l_slab).unwrap();
    let t = arena.allocate(l_tlsf).unwrap();
    let h = arena.allocate(l_huge).unwrap();
    let e = arena.epoch().allocate(l_slab).unwrap();
    // SAFETY: All four blocks are live with their layouts.
    unsafe {
      arena.deallocate(s.cast(), l_slab);
      arena.deallocate(t.cast(), l_tlsf);
      arena.deallocate(h.cast(), l_huge);
      arena.epoch().deallocate(e.cast(), l_slab);
    }
  }
  let after = THREAD_ALLOC_CALLS.with(Cell::get);
  assert_eq!(
    after - before,
    0,
    "LocalHybridArena hot loop must perform 0 Global allocations"
  );
  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
}
