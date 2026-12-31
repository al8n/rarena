#![cfg(all(
  feature = "mem",
  feature = "std",
  not(target_family = "wasm"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! Additional coverage for closed, destroyed, dropped, reset, and purged `mem` arenas
//! and `static_arena!`.

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  ptr::NonNull,
};
use std::{
  sync::{Arc, Barrier},
  thread,
};

use rarena_allocator::{
  mem::{
    BackingKind, Epoch, EpochOptions, Hybrid, InitError, LocalArena, MemoryOptions, Options,
    PurgeMode, Slab, SyncArena, SyncEpochArena, SyncHybridArena, SyncOptions, SyncSlabArena,
    SyncSlabEpochArena, SyncSlabTlsfArena, SyncTlsfArena, SyncTlsfEpochArena, TlsfOptions, losses,
  },
  static_arena,
};

struct SendPtr(NonNull<u8>);

// SAFETY: Ownership of the live allocated block moves with `SendPtr`.
unsafe impl Send for SendPtr {}

mod support;

use support::config::{Detailed, Fallback, Pages4K};

const MIB: usize = 1 << 20;

fn heap_opts(capacity: usize) -> Options {
  support::leave_low_addresses();
  Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(capacity),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(16 << 10)
        .with_initial_chunks(1),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(32 << 10)
        .with_huge_direct_threshold(64 << 10),
    )
    .with_sync(SyncOptions::new().with_max_shards(4))
}

fn layout(size: usize) -> Layout {
  Layout::from_size_align(size, 8).unwrap()
}

#[test]
fn static_arena_uninitialized_concurrent_init_and_cross_thread_lifecycle() {
  static_arena! {
    /// Static arena for runtime lifecycle testing.
    struct SharedTest: Detailed<Pages4K<Hybrid>>;
  }

  fn assert_traits<T: Copy + Send + Sync + core::fmt::Debug + Allocator + 'static>() {}
  assert_traits::<SharedTest>();
  assert_eq!(size_of::<SharedTest>(), 0);
  assert_eq!(size_of_val(&SharedTest.epoch()), 0);

  let zst = Layout::from_size_align(0, 8).unwrap();
  let l64 = layout(64);
  let l128 = layout(128);

  // Uninitialized state.
  assert!(SharedTest.get().is_none());
  assert_eq!(SharedTest.with(|_| 1), None);
  assert_eq!(SharedTest.allocate(zst).unwrap().len(), 0);
  // SAFETY: ZST deallocate requires no backing.
  unsafe { SharedTest.deallocate(zst.dangling_ptr(), zst) };
  assert!(SharedTest.allocate(l64).is_err());
  assert!(SharedTest.epoch().allocate(l64).is_err());

  let late_before = losses().late_frees();
  // SAFETY: Uninitialized handle records a late free and does nothing.
  unsafe { SharedTest.deallocate(l64.dangling_ptr(), l64) };
  assert!(losses().late_frees() > late_before);

  // Concurrent racing `init`: exactly 1 succeeds, others get `AlreadyInitialized`, 0 lost regions.
  let regions_before = losses().regions();
  let threads = if cfg!(miri) { 3 } else { 6 };
  let barrier = Barrier::new(threads);
  let opts = heap_opts(512 << 10);
  let results: Vec<Result<(), InitError>> = thread::scope(|scope| {
    let handles: Vec<_> = (0..threads)
      .map(|_| {
        scope.spawn(|| {
          barrier.wait();
          SharedTest.init(opts)
        })
      })
      .collect();
    handles.into_iter().map(|h| h.join().unwrap()).collect()
  });
  let ok_count = results.iter().filter(|r| r.is_ok()).count();
  let already_count = results
    .iter()
    .filter(|r| matches!(r, Err(InitError::AlreadyInitialized)))
    .count();
  assert_eq!(ok_count, 1);
  assert_eq!(already_count, threads - 1);
  assert_eq!(losses().regions(), regions_before);

  // Initialized state: `get`, `with`, `epoch`, and cross-thread alloc/resize/dealloc.
  let arena_ref: &'static SyncArena<'static, Detailed<Pages4K<Hybrid>>> = SharedTest.get().unwrap();
  assert_eq!(SharedTest.with(|a| a.bounds()), Some(arena_ref.bounds()));

  let mut v = Vec::new_in(SharedTest);
  v.extend_from_slice(&[10u64, 20, 30, 40]);
  let ep_block = SharedTest.epoch().allocate_zeroed(l64).unwrap();
  // SAFETY: Just zero-allocated with `l64`.
  unsafe {
    assert!(ep_block.as_ref().iter().all(|&b| b == 0));
  }
  let ep_ptr = ep_block.cast::<u8>();

  thread::spawn(move || {
    assert_eq!(v, [10, 20, 30, 40]);
    drop(v);
    let p = SharedTest.allocate(l64).unwrap();
    // SAFETY: `p` is live with `l64`.
    unsafe {
      p.cast::<u8>().as_ptr().write_bytes(0x5B, 64);
      let grown = SharedTest.grow_zeroed(p.cast(), l64, l128).unwrap();
      assert!(grown.as_ref()[..64].iter().all(|&b| b == 0x5B));
      assert!(grown.as_ref()[64..128].iter().all(|&b| b == 0));
      let shrunk = SharedTest.shrink(grown.cast(), l128, l64).unwrap();
      SharedTest.deallocate(shrunk.cast(), l64);
    }
  })
  .join()
  .unwrap();

  // SAFETY: `ep_ptr` is live with `l64`.
  unsafe { SharedTest.deallocate(ep_ptr, l64) };
  assert_eq!(SharedTest.with(|a| a.stats().region_live_allocs()), Some(0));
  assert_eq!(losses().regions(), regions_before);
}

#[test]
fn static_arena_macro_cfg_and_attrs() {
  #[derive(Clone, Copy)]
  struct HiddenStatic;

  static_arena! {
    #[cfg(any())]
    struct HiddenStatic: Epoch;
  }

  static_arena! {
    /// Documented static arena with attributes in mixed order.
    #[cfg(all())]
    #[allow(dead_code)]
    /// Second doc line.
    struct AttrStatic: Slab;
  }

  let _ = HiddenStatic;
  assert!(AttrStatic.get().is_none());
}

#[test]
fn all_seven_sync_arenas_return_busy_and_destroy_cleanly() {
  macro_rules! check {
    ($($arena:ident),+ $(,)?) => {$(
      let arena = <$arena<'static>>::try_new(
        Options::new()
          .with_memory(
            MemoryOptions::new()
              .with_backing(BackingKind::AlignedHeap)
              .with_virtual_capacity(4 * MIB),
          )
          .with_epoch(EpochOptions::new().with_chunk_size(256 << 10))
          .with_tlsf(
            TlsfOptions::new()
              .with_span_size(512 << 10)
              .with_huge_direct_threshold(512 << 10),
          )
          .with_sync(SyncOptions::new().with_max_shards(2)),
      )
      .unwrap();
      let a = arena.allocate(layout(64)).unwrap().cast::<u8>();
      let b = arena.allocate(layout(16)).unwrap().cast::<u8>();
      // SAFETY: Both blocks are freshly allocated.
      unsafe {
        a.write_bytes(0xC1, 64);
        b.write_bytes(0xC2, 16);
      }
      let busy = arena.try_destroy().unwrap_err();
      assert_eq!(busy.live_allocs(), 2);
      let arena = busy.into_arena();
      // SAFETY: Both blocks remain live and intact after `Busy::into_arena`.
      unsafe {
        assert!(core::slice::from_raw_parts(a.as_ptr(), 64).iter().all(|&x| x == 0xC1));
        assert!(core::slice::from_raw_parts(b.as_ptr(), 16).iter().all(|&x| x == 0xC2));
        arena.deallocate(a, layout(64));
        arena.deallocate(b, layout(16));
      }
      assert!(arena.try_destroy().is_ok());
    )+};
  }

  check!(
    SyncSlabArena,
    SyncTlsfArena,
    SyncEpochArena,
    SyncSlabTlsfArena,
    SyncTlsfEpochArena,
    SyncSlabEpochArena,
    SyncHybridArena,
  );
}

#[test]
fn sync_try_destroy_counts_all_engines_huge_and_fallback_and_drains_remote_frees() {
  // 1. Slab + TLSF + HugeSpan + Epoch + FallbackGlobal all counted in `Busy::live_allocs()`.
  let cap = 256 << 10;
  let opts = heap_opts(cap)
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(0),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(16 << 10),
    );
  let arena = SyncArena::<Fallback<Pages4K<Hybrid>>>::try_new(opts).unwrap();
  let l_slab = layout(64);
  let l_tlsf = layout(3000);
  let l_huge = layout(16 << 10);
  let l_epoch = layout(128);
  let l_fb = layout(cap + 4096);

  let p_slab = arena.allocate(l_slab).unwrap().cast::<u8>();
  let p_tlsf = arena.allocate(l_tlsf).unwrap().cast::<u8>();
  let p_huge = arena.allocate(l_huge).unwrap().cast::<u8>();
  let p_epoch = arena.epoch().allocate(l_epoch).unwrap().cast::<u8>();
  let p_fb = arena.allocate(l_fb).unwrap().cast::<u8>();

  let busy = arena.try_destroy().unwrap_err();
  assert_eq!(busy.live_allocs(), 5);
  let arena = busy.into_arena();

  // Free all 4 region blocks, leaving only the FallbackGlobal block.
  // SAFETY: All four region blocks are live with their layouts.
  unsafe {
    arena.deallocate(p_slab, l_slab);
    arena.deallocate(p_tlsf, l_tlsf);
    arena.deallocate(p_huge, l_huge);
    arena.deallocate(p_epoch, l_epoch);
  }
  let busy = arena.try_destroy().unwrap_err();
  assert_eq!(busy.live_allocs(), 1);
  let arena = busy.into_arena();
  // SAFETY: Fallback block is live with `l_fb`.
  unsafe { arena.deallocate(p_fb, l_fb) };
  assert!(arena.try_destroy().is_ok());

  // 2. Remote-freed blocks sitting undrained on a shard's remote stack (thread_cache = false)
  // must be drained by `try_destroy` so destruction succeeds with zero lost regions.
  let regions_before = losses().regions();
  let no_tc = heap_opts(256 << 10)
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(32 << 10),
    )
    .with_sync(
      SyncOptions::new()
        .with_max_shards(4)
        .with_thread_cache(false),
    );
  let arena = Arc::new(SyncArena::<Pages4K<Hybrid>>::try_new(no_tc).unwrap());
  let s = SendPtr(arena.allocate(l_slab).unwrap().cast::<u8>());
  let t = SendPtr(arena.allocate(l_tlsf).unwrap().cast::<u8>());

  let worker_arena = Arc::clone(&arena);
  thread::spawn(move || {
    let (s, t) = (s, t);
    // SAFETY: Exclusively owned live blocks transferred to worker thread.
    unsafe {
      worker_arena.deallocate(s.0, l_slab);
      worker_arena.deallocate(t.0, l_tlsf);
    }
  })
  .join()
  .unwrap();

  // Do NOT call `stats()` or `purge()` first: `try_destroy()` alone must drain remote stacks.
  let owned = Arc::into_inner(arena).unwrap();
  assert!(owned.try_destroy().is_ok());
  assert_eq!(losses().regions(), regions_before);
}

#[cfg(any(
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
))]
#[test]
fn tls_hybrid_thread_exit_with_cached_slots_loses_no_region() {
  rarena_allocator::thread_local_arena! { struct TlsHybridExit: Pages4K<Hybrid>; }

  let regions_before = losses().regions();
  thread::spawn(|| {
    TlsHybridExit.init(heap_opts(256 << 10)).unwrap();
    let ptrs: Vec<_> = (0..8)
      .map(|_| TlsHybridExit.allocate(layout(64)).unwrap())
      .collect();
    for p in ptrs {
      // SAFETY: Live block allocated with `layout(64)`.
      unsafe { TlsHybridExit.deallocate(p.cast(), layout(64)) };
    }
    let st = TlsHybridExit.with(|a| a.stats()).unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert_eq!(st.slab().unwrap().cached_slots(), 8);
    // Exit thread without calling `purge` or `try_destroy`: slot drop must release cleanly.
  })
  .join()
  .unwrap();
  assert_eq!(losses().regions(), regions_before);
}

#[cfg(any(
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
))]
#[test]
fn tls_try_destroy_reports_busy_for_fallback_block() {
  use rarena_allocator::mem::DestroyError;

  rarena_allocator::thread_local_arena! { struct TlsFallback: Fallback<Pages4K<Hybrid>>; }

  thread::spawn(|| {
    let cap = 256 << 10;
    TlsFallback.init(heap_opts(cap)).unwrap();
    let big = layout(cap + 4096);
    let block = TlsFallback.allocate(big).unwrap();
    match TlsFallback.try_destroy() {
      Err(DestroyError::Busy(busy)) => assert_eq!(busy.live_allocs(), 1),
      other => panic!("expected Busy(1), got {other:?}"),
    }
    // SAFETY: Live fallback block with `big`.
    unsafe { TlsFallback.deallocate(block.cast(), big) };
    TlsFallback.try_destroy().unwrap();
  })
  .join()
  .unwrap();
}

#[test]
fn reset_preserves_cumulative_metrics_and_cache_limits_and_clears_remote_state() {
  // 1. LocalArena
  {
    let mut arena = LocalArena::<Detailed<Pages4K<Hybrid>>>::try_new(heap_opts(256 << 10)).unwrap();
    arena.set_slab_empty_page_cache_limit(3);
    arena.set_tlsf_empty_span_cache_limit(1);

    let a = arena.allocate(layout(64)).unwrap();
    let _forgotten = arena.allocate(layout(3000)).unwrap();
    // SAFETY: `a` is live with `layout(64)`.
    unsafe { arena.deallocate(a.cast(), layout(64)) };

    let before = arena.stats().metrics().unwrap();
    assert_eq!(before.alloc_count(), 2);
    assert_eq!(before.dealloc_count(), 1);
    assert!(before.peak_live_returned_bytes() >= 3000);

    arena.reset();
    let after = arena.stats();
    assert_eq!(after.region_live_allocs(), 0);
    assert_eq!(after.slab().unwrap().empty_page_cache_limit(), 3);
    assert_eq!(after.tlsf().unwrap().empty_span_cache_limit(), 1);
    let m = after.metrics().unwrap();
    assert_eq!(m.live_returned_bytes(), 0);
    assert_eq!(m.alloc_count(), before.alloc_count());
    assert_eq!(m.dealloc_count(), before.dealloc_count());
    assert_eq!(
      m.peak_live_returned_bytes(),
      before.peak_live_returned_bytes()
    );
  }

  // 2. SyncArena: preserves metrics & limits, clears undrained remote frees & abandoned shard state
  {
    let opts = heap_opts(512 << 10)
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(512 << 10)
          .with_zero_on_free(true),
      )
      .with_sync(
        SyncOptions::new()
          .with_max_shards(4)
          .with_thread_cache(false),
      );
    let mut arena = SyncArena::<Detailed<Pages4K<Hybrid>>>::try_new(opts).unwrap();
    arena.set_slab_empty_page_cache_limit(2);
    arena.set_tlsf_empty_span_cache_limit(1);

    let main_blk = SendPtr(arena.allocate(layout(64)).unwrap().cast::<u8>());
    let _forgotten_huge = arena.allocate(layout(64 << 10)).unwrap();
    // SAFETY: Write sentinel pattern into forgotten huge block.
    unsafe {
      _forgotten_huge
        .cast::<u8>()
        .as_ptr()
        .write_bytes(0xEE, 4096)
    };

    // Worker frees main's block remotely (leaving it on main's remote stack) AND forgets a block
    // on its own shard before exiting (leaving an abandoned shard).
    thread::scope(|scope| {
      let a = &arena;
      scope
        .spawn(move || {
          let main_blk = main_blk;
          // SAFETY: Live block owned by main thread, freed once here.
          unsafe { a.deallocate(main_blk.0, layout(64)) };
          let _abandoned_live = a.allocate(layout(256)).unwrap();
        })
        .join()
        .unwrap();
    });

    let before = arena.stats();
    let m_before = before.metrics().unwrap();
    assert!(m_before.alloc_count() >= 3);
    assert!(m_before.peak_live_returned_bytes() >= 64 << 10);

    arena.reset();
    let after = arena.stats();
    assert_eq!(after.region_live_allocs(), 0);
    assert_eq!(after.slab().unwrap().empty_page_cache_limit(), 2);
    assert_eq!(after.tlsf().unwrap().empty_span_cache_limit(), 1);
    let m_after = after.metrics().unwrap();
    assert_eq!(m_after.live_returned_bytes(), 0);
    assert_eq!(m_after.alloc_count(), m_before.alloc_count());
    assert_eq!(
      m_after.peak_live_returned_bytes(),
      m_before.peak_live_returned_bytes()
    );

    // Subsequent allocations and purge/destroy work cleanly with zero stale remote entries.
    let fresh = arena.allocate(layout(64)).unwrap();
    // SAFETY: Live block with `layout(64)`.
    unsafe { arena.deallocate(fresh.cast(), layout(64)) };
    arena.purge(PurgeMode::ToPool);
    assert!(arena.try_destroy().is_ok());
  }
}

#[test]
fn purge_report_invariants_for_heap_and_borrowed_slice_arenas() {
  #[derive(Clone, Copy)]
  #[repr(C, align(4096))]
  struct Page([MaybeUninit<u8>; 4096]);

  fn check_non_mapped<A: Allocator>(
    arena: &A,
    purge: impl Fn(&A, PurgeMode) -> rarena_allocator::mem::PurgeReport,
    free_bytes: impl Fn(&A) -> usize,
  ) {
    let b = arena.allocate(layout(64)).unwrap();
    // SAFETY: Live block with `layout(64)`.
    unsafe { arena.deallocate(b.cast(), layout(64)) };

    let to_pool = purge(arena, PurgeMode::ToPool);
    assert_eq!(to_pool.scanned_free_bytes(), 0);
    assert_eq!(to_pool.advised_attempted_bytes(), 0);
    assert_eq!(to_pool.advised_succeeded_bytes(), 0);
    assert_eq!(to_pool.skipped_bytes(), 0);
    assert_eq!(to_pool.failed_bytes(), 0);

    let phys = purge(arena, PurgeMode::ReleasePhysical);
    let expected = free_bytes(arena);
    assert_eq!(phys.scanned_free_bytes(), expected);
    assert_eq!(phys.skipped_bytes(), expected);
    assert_eq!(phys.advised_attempted_bytes(), 0);
    assert_eq!(phys.advised_succeeded_bytes(), 0);
    assert_eq!(phys.failed_bytes(), 0);
  }

  let slice_opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(0),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
    .with_sync(SyncOptions::new().with_max_shards(2));

  // LocalArena on borrowed slice
  let mut pages = vec![Page([MaybeUninit::uninit(); 4096]); 32];
  // SAFETY: Contiguous 4 KiB pages.
  let slice =
    unsafe { core::slice::from_raw_parts_mut(pages.as_mut_ptr().cast(), size_of_val(&*pages)) };
  let local_slice = LocalArena::<Pages4K<Hybrid>>::try_from_slice(slice, slice_opts).unwrap();
  check_non_mapped(
    &local_slice,
    |a, m| a.purge(m),
    |a| a.stats().pool().free_granules() as usize * 4096,
  );
  drop(local_slice);

  // SyncArena on borrowed slice
  // SAFETY: Previous arena dropped; exclusive borrow of pages.
  let slice =
    unsafe { core::slice::from_raw_parts_mut(pages.as_mut_ptr().cast(), size_of_val(&*pages)) };
  let sync_slice = SyncArena::<Pages4K<Hybrid>>::try_from_slice(slice, slice_opts).unwrap();
  check_non_mapped(
    &sync_slice,
    |a, m| a.purge(m),
    |a| a.stats().pool().free_granules() as usize * 4096,
  );
  drop(sync_slice);

  // SyncArena on AlignedHeap
  let sync_heap = SyncArena::<Pages4K<Hybrid>>::try_new(heap_opts(256 << 10)).unwrap();
  check_non_mapped(
    &sync_heap,
    |a, m| a.purge(m),
    |a| a.stats().pool().free_granules() as usize * 4096,
  );
}

#[test]
fn sync_epoch_purge_with_initial_chunks_and_release_excess_chunks() {
  // 1. `release_excess_chunks(false)` keeps empty chunks until `purge(ToPool)` returns them.
  let opts_keep = heap_opts(256 << 10)
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1)
        .with_release_excess_chunks(false),
    )
    .with_sync(SyncOptions::new().with_max_shards(2));
  let arena = SyncArena::<Pages4K<Epoch>>::try_new(opts_keep).unwrap();
  let mut held = Vec::new();
  for _ in 0..3 {
    held.push(arena.allocate(layout(64)).unwrap());
    arena.advance_epoch();
  }
  for b in held {
    // SAFETY: Live epoch block with `layout(64)`.
    unsafe { arena.deallocate(b.cast(), layout(64)) };
  }
  let before = arena.stats().epoch().unwrap();
  assert!(before.idle_chunks() >= 3);
  let rep = arena.purge(PurgeMode::ToPool);
  assert!(rep.returned_to_pool_bytes() >= 3 * 4096);
  assert_eq!(arena.stats().epoch().unwrap().idle_chunks(), 0);
  assert!(arena.try_destroy().is_ok());

  // 2. `release_excess_chunks(true)` with `initial_chunks(2)` keeps 2 idle chunks across `purge`.
  let opts_release = heap_opts(256 << 10)
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(2)
        .with_release_excess_chunks(true),
    )
    .with_sync(SyncOptions::new().with_max_shards(2));
  let arena = SyncArena::<Pages4K<Epoch>>::try_new(opts_release).unwrap();
  let mut held = Vec::new();
  for _ in 0..4 {
    held.push(arena.allocate(layout(64)).unwrap());
    arena.advance_epoch();
  }
  for b in held {
    // SAFETY: Live epoch block with `layout(64)`.
    unsafe { arena.deallocate(b.cast(), layout(64)) };
  }
  assert_eq!(arena.stats().epoch().unwrap().idle_chunks(), 2);
  let rep = arena.purge(PurgeMode::ToPool);
  assert_eq!(rep.returned_to_pool_bytes(), 0);
  assert_eq!(arena.stats().epoch().unwrap().idle_chunks(), 2);
  assert!(arena.try_destroy().is_ok());
}
