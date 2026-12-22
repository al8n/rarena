#![cfg(all(feature = "mem", feature = "std"))]

//! Isolated leak tests executed under Miri Job C (`-Zmiri-ignore-leaks`) and ASan
//! (`detect_leaks=0`). Each test intentionally exercises safety-critical backing retention
//! when allocations are forgotten or freed reentrantly / during thread teardown.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  cell::{Cell, RefCell},
  ptr::NonNull,
};
use std::{
  alloc::System,
  sync::atomic::{AtomicUsize, Ordering},
};

use rarena_allocator::mem::{
  BackingKind, BitmapTracker, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics,
  EpochOptions, FallbackGlobal, IntrusiveFreelist, LocalEpochArena, LocalEpochArenaHandle,
  LocalHybridArena, LocalHybridEpochHandle, LocalSlabArena, LocalSlabArenaHandle, LocalTlsfArena,
  LocalTlsfArenaHandle, MemoryOptions, Options, ReturnError, TlsfOptions,
};

/// The size of the arenas whose backing the thread-exit tests count. No other test uses it.
const COUNTED_BACKING_BYTES: usize = 512 * 1024;

struct LeakTestAllocator;

thread_local! {
  static IN_HOOK: Cell<bool> = const { Cell::new(false) };
  static ON_ALLOC_HOOK: Cell<Option<fn()>> = const { Cell::new(None) };
  /// Where this thread counts the arena backings it frees. Without a destructor, so it can
  /// still be read while the thread's other destructors run.
  static BACKING_FREES: Cell<Option<&'static AtomicUsize>> = const { Cell::new(None) };
}

// SAFETY: delegates directly to System with a reentrancy-guarded test hook.
unsafe impl GlobalAlloc for LeakTestAllocator {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    let _ = IN_HOOK.try_with(|in_hook| {
      if in_hook.get() {
        return;
      }
      if let Ok(Some(hook)) = ON_ALLOC_HOOK.try_with(|h| h.take()) {
        in_hook.set(true);
        hook();
        in_hook.set(false);
      }
    });
    // SAFETY: delegated to System.
    unsafe { System.alloc(layout) }
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    if layout.size() == COUNTED_BACKING_BYTES
      && let Ok(Some(frees)) = BACKING_FREES.try_with(Cell::get)
    {
      frees.fetch_add(1, Ordering::SeqCst);
    }
    // SAFETY: delegated to System.
    unsafe { System.dealloc(ptr, layout) }
  }
}

#[global_allocator]
static GLOBAL: LeakTestAllocator = LeakTestAllocator;

#[test]
fn c3_forgotten_owned_heap_allocation_leaks_backing_safely() {
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(4 * 4096),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096));
  let arena = LocalEpochArena::<12, true, true, ReturnError, DetailedMetrics>::try_new(opts)
    .expect("try_new");
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let p = arena.allocate(l64).expect("alloc");
  // SAFETY: p is live with 64 bytes.
  unsafe { p.cast::<u8>().as_ptr().write_bytes(0xE7, 64) };

  // Drop arena with a live forgotten allocation: LocalCell::drop MUST leak the heap backing
  // so `p` remains valid and dereferenceable without use-after-free!
  drop(arena);
  // SAFETY: backing was intentionally leaked by LocalCell::drop when !can_destroy().
  unsafe {
    let bytes = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), 64);
    assert!(bytes.iter().all(|&b| b == 0xE7));
  }
}

#[test]
fn c3_r64_retained_region_and_fallback_frees_and_shrink_to_zero() {
  type Handle = LocalEpochArenaHandle<'static, 12, true, true, FallbackGlobal, DetailedMetrics>;

  struct Ctx {
    handle: Handle,
    reg1: NonNull<u8>,
    reg2: NonNull<u8>,
    fb1: NonNull<u8>,
  }

  thread_local! {
    static CTX: RefCell<Option<Ctx>> = const { RefCell::new(None) };
  }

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
  let handle = LocalEpochArena::<12, true, true, FallbackGlobal, DetailedMetrics>::try_new(opts)
    .unwrap()
    .into_handle();

  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l8k = Layout::from_size_align(8192, 8).unwrap();

  let reg1 = handle.allocate(l64).unwrap();
  let reg2 = handle.allocate(l64).unwrap();
  let fb1 = handle.allocate(l8k).unwrap();

  CTX.with(|c| {
    *c.borrow_mut() = Some(Ctx {
      handle: handle.clone(),
      reg1: reg1.cast(),
      reg2: reg2.cast(),
      fb1: fb1.cast(),
    });
  });

  fn retain_hook() {
    CTX.with(|c| {
      let ctx = c.borrow_mut().take().unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let l8k = Layout::from_size_align(8192, 8).unwrap();
      let z0 = Layout::from_size_align(0, 8).unwrap();

      // 1. Direct reentrant region deallocate -> retained_region_frees += 1.
      // SAFETY: reg1 is live with l64; reentrant free is retained without mutating backend.
      unsafe { ctx.handle.deallocate(ctx.reg1, l64) };
      // 2. Reentrant mixed shrink(nonzero -> 0) on region ptr -> Ok(dangling), retained_region_frees += 1,
      //    dealloc_count unchanged (R6.4)!
      // SAFETY: reg2 is live with l64.
      let s0 = unsafe { ctx.handle.shrink(ctx.reg2, l64, z0) }.expect("shrink to 0 Ok");
      assert_eq!(s0.len(), 0);
      // 3. Direct reentrant fallback deallocate -> retained_fallback_frees += 1.
      // SAFETY: fb1 is live on Global with l8k; reentrant free is retained safely.
      unsafe { ctx.handle.deallocate(ctx.fb1, l8k) };
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(retain_hook)));
  let fb2 = handle.allocate(l8k).expect("trigger PinnedExternal");

  let st = handle.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.region_live_allocs(), 2);
  assert_eq!(st.fallback_live_allocs(), 2);
  assert_eq!(st.retained_region_frees(), 2);
  assert_eq!(st.retained_fallback_frees(), 1);
  // Backend DetailedMetrics was NEVER accessed during reentrancy!
  assert_eq!(m.dealloc_count(), 0);
  let diag = handle.take_diagnostics().unwrap();
  assert_eq!(diag.reentry_rejected_events(), 3);

  // Free fb2 normally; retained blocks keep backing safely leaked on drop.
  // SAFETY: fb2 is live on Global with l8k.
  unsafe { handle.deallocate(fb2.cast(), l8k) };
  drop(handle);
}

#[test]
fn c3_tlsf_forgotten_owned_heap_allocation_leaks_backing_safely() {
  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(4 * 4096),
  );
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_new(opts)
    .expect("try_new");
  let l64 = Layout::from_size_align(64, 16).unwrap();
  let p = arena.allocate(l64).expect("alloc");
  // SAFETY: p is live with 64 bytes.
  unsafe { p.cast::<u8>().as_ptr().write_bytes(0xE8, 64) };

  drop(arena);
  // SAFETY: backing was intentionally leaked by LocalCell::drop when !can_destroy().
  unsafe {
    let bytes = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), 64);
    assert!(bytes.iter().all(|&b| b == 0xE8));
  }
}

#[test]
fn c3_r64_tlsf_retained_region_and_fallback_frees() {
  type Handle = LocalTlsfArenaHandle<'static, DefaultTlsfProfile, FallbackGlobal, DetailedMetrics>;

  struct Ctx {
    handle: Handle,
    reg1: NonNull<u8>,
    reg2: NonNull<u8>,
    fb1: NonNull<u8>,
  }

  thread_local! {
    static TLSF_CTX: RefCell<Option<Ctx>> = const { RefCell::new(None) };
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
  let l8k = Layout::from_size_align(8192, 8).unwrap();

  let reg1 = handle.allocate(l64).unwrap();
  let reg2 = handle.allocate(l64).unwrap();
  let fb1 = handle.allocate(l8k).unwrap();

  TLSF_CTX.with(|c| {
    *c.borrow_mut() = Some(Ctx {
      handle: handle.clone(),
      reg1: reg1.cast(),
      reg2: reg2.cast(),
      fb1: fb1.cast(),
    });
  });

  fn tlsf_retain_hook() {
    TLSF_CTX.with(|c| {
      let ctx = c.borrow_mut().take().unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let l8k = Layout::from_size_align(8192, 8).unwrap();
      let z0 = Layout::from_size_align(0, 8).unwrap();

      // SAFETY: reg1, reg2, fb1 are live; reentrant frees are retained safely without touching metrics.
      unsafe {
        ctx.handle.deallocate(ctx.reg1, l64);
        assert_eq!(ctx.handle.shrink(ctx.reg2, l64, z0).unwrap().len(), 0);
        ctx.handle.deallocate(ctx.fb1, l8k);
      }
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(tlsf_retain_hook)));
  let fb2 = handle.allocate(l8k).expect("trigger PinnedExternal");

  let st = handle.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.region_live_allocs(), 2);
  assert_eq!(st.fallback_live_allocs(), 2);
  assert_eq!(st.retained_region_frees(), 2);
  assert_eq!(st.retained_fallback_frees(), 1);
  assert_eq!(m.dealloc_count(), 0);
  assert_eq!(
    handle.take_diagnostics().unwrap().reentry_rejected_events(),
    3
  );

  // SAFETY: fb2 is live on Global with l8k.
  unsafe { handle.deallocate(fb2.cast(), l8k) };
  drop(handle);
}

#[test]
fn slab_forgotten_owned_heap_allocation_leaks_backing_safely() {
  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(256 * 1024),
  );
  let l64 = Layout::from_size_align(64, 8).unwrap();

  let fl = LocalSlabArena::<
    DefaultSlabClasses,
    IntrusiveFreelist,
    16,
    13,
    ReturnError,
    DetailedMetrics,
  >::try_new(opts)
  .expect("freelist try_new");
  let pf = fl.allocate(l64).expect("alloc");
  // SAFETY: pf is live over 0..64.
  unsafe { pf.cast::<u8>().as_ptr().write_bytes(0xE9, 64) };
  drop(fl);
  // SAFETY: LocalCell::drop leaked owned heap backing when !can_destroy().
  unsafe {
    assert!(
      core::slice::from_raw_parts(pf.cast::<u8>().as_ptr(), 64)
        .iter()
        .all(|&b| b == 0xE9)
    );
  }

  let bm = LocalSlabArena::<
    DefaultSlabClasses,
    BitmapTracker,
    16,
    13,
    ReturnError,
    DetailedMetrics,
  >::try_new(opts)
  .expect("bitmap try_new");
  let pb = bm.allocate(l64).expect("alloc");
  // SAFETY: pb is live over 0..64.
  unsafe { pb.cast::<u8>().as_ptr().write_bytes(0xEA, 64) };
  drop(bm);
  // SAFETY: LocalCell::drop leaked owned heap backing when !can_destroy().
  unsafe {
    assert!(
      core::slice::from_raw_parts(pb.cast::<u8>().as_ptr(), 64)
        .iter()
        .all(|&b| b == 0xEA)
    );
  }
}

#[test]
fn slab_retained_region_and_fallback_frees() {
  type Handle = LocalSlabArenaHandle<
    'static,
    DefaultSlabClasses,
    IntrusiveFreelist,
    16,
    13,
    FallbackGlobal,
    DetailedMetrics,
  >;

  struct Ctx {
    handle: Handle,
    reg1: NonNull<u8>,
    reg2: NonNull<u8>,
    fb1: NonNull<u8>,
  }

  thread_local! {
    static SLAB_CTX: RefCell<Option<Ctx>> = const { RefCell::new(None) };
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

  let reg1 = handle.allocate(l64).unwrap();
  let reg2 = handle.allocate(l64).unwrap();
  let fb1 = handle.allocate(l16k).unwrap();

  SLAB_CTX.with(|c| {
    *c.borrow_mut() = Some(Ctx {
      handle: handle.clone(),
      reg1: reg1.cast(),
      reg2: reg2.cast(),
      fb1: fb1.cast(),
    });
  });

  fn slab_retain_hook() {
    SLAB_CTX.with(|c| {
      let ctx = c.borrow_mut().take().unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let l16k = Layout::from_size_align(16 * 1024, 8).unwrap();
      let z0 = Layout::from_size_align(0, 8).unwrap();

      // SAFETY: reg1, reg2, fb1 are live; reentrant frees are retained safely without touching metrics.
      unsafe {
        ctx.handle.deallocate(ctx.reg1, l64);
        assert_eq!(ctx.handle.shrink(ctx.reg2, l64, z0).unwrap().len(), 0);
        ctx.handle.deallocate(ctx.fb1, l16k);
      }
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(slab_retain_hook)));
  let fb2 = handle.allocate(l16k).expect("trigger PinnedExternal");

  let st = handle.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.region_live_allocs(), 2);
  assert_eq!(st.fallback_live_allocs(), 2);
  assert_eq!(st.retained_region_frees(), 2);
  assert_eq!(st.retained_fallback_frees(), 1);
  assert_eq!(m.dealloc_count(), 0);
  assert_eq!(
    handle.take_diagnostics().unwrap().reentry_rejected_events(),
    3
  );

  // SAFETY: fb2 is live on Global with l16k.
  unsafe { handle.deallocate(fb2.cast(), l16k) };
  drop(handle);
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
fn c8_tls_retained_on_thread_teardown_with_live_alloc_and_late_free() {
  use rarena_allocator::mem::{LocalEpochInner, NoMetrics, tls::define_tls_arena};

  define_tls_arena!(struct TlsRetain: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);

  struct LateFree {
    ptr: NonNull<u8>,
    layout: Layout,
  }

  impl Drop for LateFree {
    fn drop(&mut self) {
      // Even after TlsSlot::drop() moved the slot to Retained, reading the leaked block is
      // still valid and calling deallocate() is a safe no-op!
      // SAFETY: TlsSlot::drop() leaked Box<A> and its backing when !can_destroy().
      unsafe {
        let bytes = core::slice::from_raw_parts(self.ptr.as_ptr(), self.layout.size());
        assert!(bytes.iter().all(|&b| b == 0xB4));
        TlsRetain::new().deallocate(self.ptr, self.layout);
      }
    }
  }

  std::thread::spawn(|| {
    std::thread_local! {
      static LATE: RefCell<Option<LateFree>> = const { RefCell::new(None) };
    }
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(256 * 1024),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
    LATE.with(|_| {}); // touch before TlsRetain so LateFree drops AFTER TlsRetain in LIFO order
    TlsRetain::init(opts).expect("init");
    let layout = Layout::from_size_align(128, 8).unwrap();
    let blk = TlsRetain::new().allocate(layout).expect("alloc");
    // SAFETY: blk is live with 128 bytes.
    unsafe { blk.cast::<u8>().as_ptr().write_bytes(0xB4, 128) };
    LATE.with(|cell| {
      *cell.borrow_mut() = Some(LateFree {
        ptr: blk.cast(),
        layout,
      });
    });
  })
  .join()
  .expect("retained TLS teardown thread panicked");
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
mod tls_exit {
  use super::*;
  use rarena_allocator::mem::{
    InitError, LocalEpochInner, NoMetrics, TlsControlError, tls::define_tls_arena,
  };

  fn counted_opts() -> Options {
    Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(COUNTED_BACKING_BYTES),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
  }

  /// Runs `body` on a thread of its own and returns how many counted backings that thread
  /// freed while it ended.
  fn freed_at_exit(frees: &'static AtomicUsize, body: fn()) -> usize {
    std::thread::spawn(move || {
      body();
      BACKING_FREES.with(|counter| counter.set(Some(frees)));
    })
    .join()
    .expect("the thread ends without a panic");
    frees.load(Ordering::SeqCst)
  }

  #[test]
  fn c8_every_empty_arena_of_a_thread_is_released() {
    define_tls_arena!(struct First: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
    define_tls_arena!(struct Second: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
    static FREES: AtomicUsize = AtomicUsize::new(0);

    let freed = freed_at_exit(&FREES, || {
      let layout = Layout::from_size_align(64, 8).unwrap();
      First::init(counted_opts()).expect("init first");
      Second::init(counted_opts()).expect("init second");
      let block = First::new().allocate(layout).expect("alloc first");
      // SAFETY: block is live with layout.
      unsafe { First::new().deallocate(block.cast(), layout) };
      let block = Second::new().allocate(layout).expect("alloc second");
      // SAFETY: block is live with layout.
      unsafe { Second::new().deallocate(block.cast(), layout) };
    });
    assert_eq!(freed, 2);
  }

  #[test]
  fn c8_asking_another_handle_does_not_leak_an_arena() {
    define_tls_arena!(struct Held: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
    define_tls_arena!(struct Asked: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
    static FREES: AtomicUsize = AtomicUsize::new(0);

    let freed = freed_at_exit(&FREES, || {
      Held::init(counted_opts()).expect("init");
      // This slot is used last, so it is dropped first. It never held an arena.
      assert_eq!(Asked::stats(), Err(TlsControlError::NotInitialized));
      assert!(Asked::new().allocate(Layout::new::<u64>()).is_err());
    });
    assert_eq!(freed, 1);
  }

  #[test]
  fn c8_a_late_free_reaches_an_arena_that_is_still_alive() {
    define_tls_arena!(struct Early: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
    define_tls_arena!(struct Late: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
    static FREES: AtomicUsize = AtomicUsize::new(0);

    struct Kept(NonNull<u8>, Layout);

    impl Drop for Kept {
      fn drop(&mut self) {
        assert_eq!(Early::stats().unwrap().region_live_allocs(), 1);
        assert_eq!(
          Early::init(counted_opts()),
          Err(InitError::AlreadyInitialized)
        );
        // SAFETY: the block is live with this layout, and its arena has not been dropped yet.
        unsafe { Early::new().deallocate(self.0, self.1) };
        assert_eq!(Early::stats().unwrap().region_live_allocs(), 0);
        assert_eq!(Late::stats(), Err(TlsControlError::ThreadTeardown));
      }
    }

    std::thread_local! {
      static KEPT: RefCell<Option<Kept>> = const { RefCell::new(None) };
    }

    // Dropped in reverse: the late arena, then the kept block, then the early arena.
    let freed = freed_at_exit(&FREES, || {
      let layout = Layout::from_size_align(64, 8).unwrap();
      Early::init(counted_opts()).expect("init early");
      let block = Early::new().allocate(layout).expect("alloc");
      KEPT.with(|kept| *kept.borrow_mut() = Some(Kept(block.cast(), layout)));
      Late::init(counted_opts()).expect("init late");
    });
    assert_eq!(freed, 2);
  }
}

#[test]
fn hybrid_forgotten_alloc_and_cross_view_retained_frees() {
  use rarena_allocator::mem::SizeClassTable;

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 4096),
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

  // Forgotten allocations across Slab, TLSF, HugeSpan, and Epoch safely leak owned backing.
  let arena = LocalHybridArena::<
    Small4K,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >::try_new(opts)
  .unwrap();
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l3000 = Layout::from_size_align(3000, 16).unwrap();
  let l8192 = Layout::from_size_align(8192, 4096).unwrap();
  let ps = arena.allocate(l64).unwrap();
  let pt = arena.allocate(l3000).unwrap();
  let ph = arena.allocate(l8192).unwrap();
  let pe = arena.epoch().allocate(l64).unwrap();
  // SAFETY: All four blocks are live with their layouts.
  unsafe {
    ps.cast::<u8>().as_ptr().write_bytes(0xD1, 64);
    pt.cast::<u8>().as_ptr().write_bytes(0xD2, 3000);
    ph.cast::<u8>().as_ptr().write_bytes(0xD3, 8192);
    pe.cast::<u8>().as_ptr().write_bytes(0xD4, 64);
  }
  drop(arena);
  // SAFETY: LocalCell::drop leaked owned heap backing when !can_destroy().
  unsafe {
    assert!(
      core::slice::from_raw_parts(ps.cast::<u8>().as_ptr(), 64)
        .iter()
        .all(|&b| b == 0xD1)
    );
    assert!(
      core::slice::from_raw_parts(pt.cast::<u8>().as_ptr(), 3000)
        .iter()
        .all(|&b| b == 0xD2)
    );
    assert!(
      core::slice::from_raw_parts(ph.cast::<u8>().as_ptr(), 8192)
        .iter()
        .all(|&b| b == 0xD3)
    );
    assert!(
      core::slice::from_raw_parts(pe.cast::<u8>().as_ptr(), 64)
        .iter()
        .all(|&b| b == 0xD4)
    );
  }

  // Cross-view retained frees through LocalHybridEpochHandle during PinnedExternal.
  type EpochHandle = LocalHybridEpochHandle<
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

  struct Ctx {
    epoch: EpochHandle,
    reg: NonNull<u8>,
    fb: NonNull<u8>,
  }

  thread_local! {
    static HYB_CTX: RefCell<Option<Ctx>> = const { RefCell::new(None) };
  }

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
  let l64k = Layout::from_size_align(64 * 1024, 64).unwrap();
  let reg = handle.allocate(l64).unwrap();
  let fb1 = handle.allocate(l64k).unwrap();

  HYB_CTX.with(|c| {
    *c.borrow_mut() = Some(Ctx {
      epoch: handle.epoch(),
      reg: reg.cast(),
      fb: fb1.cast(),
    });
  });

  fn hybrid_retain_hook() {
    HYB_CTX.with(|c| {
      let ctx = c.borrow_mut().take().unwrap();
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let l64k = Layout::from_size_align(64 * 1024, 64).unwrap();
      // SAFETY: reg and fb are live; reentrant frees are retained safely without touching metrics.
      unsafe {
        ctx.epoch.deallocate(ctx.reg, l64);
        ctx.epoch.deallocate(ctx.fb, l64k);
      }
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(hybrid_retain_hook)));
  let fb2 = handle.allocate(l64k).expect("trigger PinnedExternal");
  let st = handle.stats().unwrap();
  assert_eq!(st.retained_region_frees(), 1);
  assert_eq!(st.retained_fallback_frees(), 1);
  assert_eq!(st.metrics().unwrap().dealloc_count(), 0);
  // SAFETY: fb2 is live on Global with l64k.
  unsafe { handle.deallocate(fb2.cast(), l64k) };
  drop(handle);
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[test]
fn sync_hybrid_box_leak_escaping_worker_thread_keeps_backing_valid() {
  use rarena_allocator::mem::{SizeClassTable, SyncHybridArena, SyncOptions};

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[8, 16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(24 * 4096),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let handle = SyncHybridArena::<
    12,
    11,
    Small4K,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >::try_new(opts)
  .unwrap()
  .into_handle();

  let worker_handle = handle.clone();
  let leaked: &'static mut [u64; 8] = std::thread::spawn(move || {
    let boxed = Box::new_in([0xCAFE_BABE_1234_5678u64; 8], worker_handle);
    Box::leak(boxed)
  })
  .join()
  .unwrap();

  // Dropping the final handle with a live leaked allocation must leak the owned backing so
  // `leaked` remains valid without use-after-free.
  drop(handle);
  assert!(leaked.iter().all(|&v| v == 0xCAFE_BABE_1234_5678));
  leaked[0] = 0xDEAD_BEEF_8765_4321;
  assert_eq!(leaked[0], 0xDEAD_BEEF_8765_4321);
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[test]
fn sync_external_slice_forgotten_box_leaves_backing_accessible() {
  use core::mem::MaybeUninit;
  use rarena_allocator::mem::{SizeClassTable, SyncHybridArena, SyncOptions};

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[8, 16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  #[derive(Clone, Copy)]
  #[repr(C, align(4096))]
  struct Page4K([MaybeUninit<u8>; 4096]);

  let mut pages = vec![Page4K([MaybeUninit::new(0); 4096]); 24];
  let byte_len = pages.len() * 4096;
  {
    // SAFETY: Contiguous `Page4K` array reinterpreted as `[MaybeUninit<u8>]`.
    let slice = unsafe {
      core::slice::from_raw_parts_mut(pages.as_mut_ptr().cast::<MaybeUninit<u8>>(), byte_len)
    };
    let opts = Options::new()
      .with_epoch(EpochOptions::new().with_chunk_size(4096))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(4096)
          .with_huge_direct_threshold(8192),
      )
      .with_sync(SyncOptions::new().with_max_shards(2));

    let arena = SyncHybridArena::<12, 11, Small4K>::try_from_slice(slice, opts).unwrap();
    let boxed = Box::new_in([0x5Au8; 64], &arena);
    core::mem::forget(boxed);
    drop(arena);
  }

  // Borrowed backing is never poisoned under ASan and stays readable/writable after `'a` ends.
  for page in &mut pages {
    page.0[0] = MaybeUninit::new(0x33);
    page.0[4095] = MaybeUninit::new(0x44);
  }
}
