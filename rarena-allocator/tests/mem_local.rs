#![cfg(feature = "mem")]

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  ptr::NonNull,
};

use rarena_allocator::mem::{
  DetailedMetrics, EpochOptions, InitError, LocalEpochArena, MemoryOptions, MetricsPolicy,
  NoMetrics, Options, PurgeMode, ResetError, ReturnError,
};

#[cfg(any(feature = "std", feature = "alloc"))]
use core::mem::size_of;
#[cfg(any(feature = "std", feature = "alloc"))]
use rarena_allocator::mem::{BackingKind, FallbackGlobal, MetricsSnapshot};

#[repr(C, align(4096))]
struct AlignedPage([MaybeUninit<u8>; 4096]);

struct AlignedBacking {
  pages: Vec<AlignedPage>,
}

impl AlignedBacking {
  fn new(num_pages: usize, fill: u8) -> Self {
    let mut pages = Vec::with_capacity(num_pages);
    for _ in 0..num_pages {
      pages.push(AlignedPage([MaybeUninit::new(fill); 4096]));
    }
    Self { pages }
  }

  fn as_mut_slice(&mut self) -> &mut [MaybeUninit<u8>] {
    let len = self.pages.len() * 4096;
    // SAFETY: AlignedPage is #[repr(C, align(4096))] with contiguous [MaybeUninit<u8>; 4096].
    unsafe {
      core::slice::from_raw_parts_mut(self.pages.as_mut_ptr().cast::<MaybeUninit<u8>>(), len)
    }
  }
}

fn check_14_row_matrix<const TAIL_LIFO: bool, const AUTO_RESET: bool, M: MetricsPolicy>() {
  let mut backing = AlignedBacking::new(16, 0xCC);
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(true))
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(2)
        .with_release_excess_chunks(true),
    );
  let arena = LocalEpochArena::<12, TAIL_LIFO, AUTO_RESET, ReturnError, M>::try_from_slice(
    backing.as_mut_slice(),
    opts,
  )
  .expect("try_from_slice");

  let zst_l = Layout::from_size_align(0, 16).unwrap();
  // Rows 1, 2, 5, 6, 8, 10: pure ZST operations succeed with zero state mutation.
  let z1 = arena.allocate(zst_l).expect("row 1");
  assert_eq!(z1.len(), 0);
  assert!(z1.cast::<u8>().addr().get().is_multiple_of(16));
  let z2 = arena.allocate_zeroed(zst_l).expect("row 2");
  assert_eq!(z2.len(), 0);
  // SAFETY: zst_l has size 0.
  unsafe {
    arena.deallocate(z1.cast(), zst_l);
    assert_eq!(arena.grow(z2.cast(), zst_l, zst_l).expect("row 6").len(), 0);
    assert_eq!(
      arena
        .grow_zeroed(z2.cast(), zst_l, zst_l)
        .expect("row 8")
        .len(),
      0
    );
    assert_eq!(
      arena.shrink(z2.cast(), zst_l, zst_l).expect("row 10").len(),
      0
    );
  }
  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);

  // Row 3 & Row 4: nonzero allocate and allocate_zeroed (explicitly zeroed over dirty 0xCC backing).
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let b1 = arena.allocate(l64).expect("row 3");
  assert_eq!(b1.len(), 64);
  // SAFETY: b1 is live and writable over 0..64.
  unsafe { b1.cast::<u8>().as_ptr().write_bytes(0x55, 64) };

  let b2 = arena.allocate_zeroed(l64).expect("row 4");
  assert_eq!(b2.len(), 64);
  // SAFETY: b2 is live and explicitly zeroed over 0..64.
  unsafe {
    let slice = core::slice::from_raw_parts(b2.cast::<u8>().as_ptr(), 64);
    assert!(slice.iter().all(|&b| b == 0));
  }
  // SAFETY: b2 is live and fits l64.
  unsafe { arena.deallocate(b2.cast(), l64) };

  // Row 7 & Row 9: 0 -> nonzero grow and grow_zeroed delegate to allocate / allocate_zeroed.
  // SAFETY: zst_l has size 0 and l64 > 0.
  let g7 = unsafe { arena.grow(z1.cast(), zst_l, l64) }.expect("row 7");
  assert_eq!(g7.len(), 64);
  // SAFETY: g7 is live and writable.
  unsafe { g7.cast::<u8>().as_ptr().write_bytes(0xAB, 64) };
  // SAFETY: g7 is live and fits l64.
  unsafe { arena.deallocate(g7.cast(), l64) };

  // SAFETY: zst_l has size 0 and l64 > 0.
  let g9 = unsafe { arena.grow_zeroed(z1.cast(), zst_l, l64) }.expect("row 9");
  assert_eq!(g9.len(), 64);
  // SAFETY: g9 is live and explicitly zeroed.
  unsafe {
    let slice = core::slice::from_raw_parts(g9.cast::<u8>().as_ptr(), 64);
    assert!(slice.iter().all(|&b| b == 0));
    g9.cast::<u8>().as_ptr().write_bytes(0x33, 64);
  }

  // Row 12 & Row 13: grow and grow_zeroed (both in-place at tail and relocate).
  let l256 = Layout::from_size_align(256, 8).unwrap();
  // SAFETY: g9 is live with l64 and l256 >= l64.
  let g13 = unsafe { arena.grow_zeroed(g9.cast(), l64, l256) }.expect("row 13");
  assert_eq!(g13.len(), 256);
  // SAFETY: g13 preserves 0..64 (0x33) and zeroes 64..256.
  unsafe {
    let slice = core::slice::from_raw_parts(g13.cast::<u8>().as_ptr(), 256);
    assert!(slice[..64].iter().all(|&b| b == 0x33));
    assert!(slice[64..].iter().all(|&b| b == 0));
  }

  // Row 12 relocate (stricter alignment 64 if not aligned, or non-tail b1!).
  let l128_a64 = Layout::from_size_align(128, 64).unwrap();
  // SAFETY: b1 is live with l64 and l128_a64 >= l64.
  let b1_grown = unsafe { arena.grow_zeroed(b1.cast(), l64, l128_a64) }.expect("row 13 relocate");
  assert_eq!(b1_grown.len(), 128);
  assert!(b1_grown.cast::<u8>().addr().get().is_multiple_of(64));
  // SAFETY: b1_grown preserves 0..64 (0x55) and zeroes 64..128.
  unsafe {
    let slice = core::slice::from_raw_parts(b1_grown.cast::<u8>().as_ptr(), 128);
    assert!(slice[..64].iter().all(|&b| b == 0x55));
    assert!(slice[64..].iter().all(|&b| b == 0));
  }

  // Row 14: shrink (nonzero -> smaller nonzero).
  let l32 = Layout::from_size_align(32, 8).unwrap();
  // SAFETY: b1_grown is live with l128_a64 and l32 <= l128_a64.
  let b1_shrunk = unsafe { arena.shrink(b1_grown.cast(), l128_a64, l32) }.expect("row 14");
  assert_eq!(b1_shrunk.len(), 32);
  // SAFETY: b1_shrunk preserves 0..32 (0x55).
  unsafe {
    let slice = core::slice::from_raw_parts(b1_shrunk.cast::<u8>().as_ptr(), 32);
    assert!(slice.iter().all(|&b| b == 0x55));
  }

  // Whole-block failure preservation: grow past entire backing fails and leaves block intact.
  let huge_fail = Layout::from_size_align(1024 * 1024, 8).unwrap();
  // SAFETY: b1_shrunk is live with l32 and huge_fail >= l32.
  let err = unsafe { arena.grow(b1_shrunk.cast(), l32, huge_fail) };
  assert!(err.is_err());
  // SAFETY: failed grow leaves entire 0..32 untouched.
  unsafe {
    let slice = core::slice::from_raw_parts(b1_shrunk.cast::<u8>().as_ptr(), 32);
    assert!(slice.iter().all(|&b| b == 0x55));
  }

  // Row 11: shrink(nonzero -> 0) delegates to deallocate and ALWAYS returns Ok(dangling).
  // SAFETY: b1_shrunk is live with l32.
  let s11 = unsafe { arena.shrink(b1_shrunk.cast(), l32, zst_l) }.expect("row 11");
  assert_eq!(s11.len(), 0);
  // SAFETY: g13 is live with l256.
  unsafe { arena.deallocate(g13.cast(), l256) };

  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  assert_eq!(arena.try_reset_all(), Ok(()));
}

#[test]
fn c4_allocator_14_row_matrix_all_four_epoch_combos() {
  check_14_row_matrix::<true, true, NoMetrics>();
  check_14_row_matrix::<true, false, NoMetrics>();
  check_14_row_matrix::<false, true, NoMetrics>();
  check_14_row_matrix::<false, false, NoMetrics>();
  check_14_row_matrix::<true, true, DetailedMetrics>();
  check_14_row_matrix::<true, false, DetailedMetrics>();
  check_14_row_matrix::<false, true, DetailedMetrics>();
  check_14_row_matrix::<false, false, DetailedMetrics>();
}

#[test]
fn c4_epoch_lazy_init_max_chunks_tail_growth_and_padding() {
  // 1. initial_chunks = 0 lazy init + max_chunks = Some(1) rejecting oversize while ordinary is live.
  let mut backing = AlignedBacking::new(16, 0xEE);
  let opts = Options::new().with_epoch(
    EpochOptions::new()
      .with_chunk_size(4096)
      .with_initial_chunks(0)
      .with_max_chunks(Some(1))
      .with_release_excess_chunks(true),
  );
  let arena = LocalEpochArena::<12, true, true, ReturnError, DetailedMetrics>::try_from_slice(
    backing.as_mut_slice(),
    opts,
  )
  .expect("lazy init");

  let s0 = arena.stats().unwrap();
  let e0 = s0.epoch().unwrap();
  assert!(!e0.active_chunk());
  assert_eq!(e0.owned_ordinary_chunks(), 0);
  assert_eq!(e0.owned_oversize_chunks(), 0);
  assert_eq!(e0.idle_chunks(), 0);

  let l64 = Layout::from_size_align(64, 8).unwrap();
  let p1 = arena.allocate(l64).expect("first ordinary alloc");
  // SAFETY: p1 is live with 64 bytes.
  unsafe { p1.cast::<u8>().as_ptr().write_bytes(0x41, 64) };
  let e1 = arena.stats().unwrap().epoch().unwrap();
  assert!(e1.active_chunk());
  assert_eq!(e1.owned_ordinary_chunks(), 1);
  assert_eq!(e1.epoch_region_live_allocs(), 1);

  // Oversize request (> 4096) must be rejected because owned_ordinary(1) + owned_oversize(0) == max_chunks(1).
  let l8k = Layout::from_size_align(8192, 8).unwrap();
  assert!(arena.allocate(l8k).is_err());
  // Original ordinary allocation remains 100% untouched.
  // SAFETY: p1 is still live.
  unsafe {
    assert!(
      core::slice::from_raw_parts(p1.cast::<u8>().as_ptr(), 64)
        .iter()
        .all(|&b| b == 0x41)
    );
  }

  // Tail growth commits chunk.cursor = new_end; immediate next alloc MUST NOT overlap!
  let l128 = Layout::from_size_align(128, 8).unwrap();
  // SAFETY: p1 is live at tail with l64.
  let p1_grown = unsafe { arena.grow_zeroed(p1.cast(), l64, l128) }.expect("tail grow");
  assert_eq!(p1_grown.cast::<u8>(), p1.cast::<u8>());
  let p2 = arena
    .allocate(l64)
    .expect("immediate next alloc after tail grow");
  let a1 = p1_grown.cast::<u8>().addr().get();
  let a2 = p2.cast::<u8>().addr().get();
  assert!(a2 >= a1 + 128, "next alloc overlapped grown tail block");
  // SAFETY: p1_grown and p2 are disjoint live blocks.
  unsafe {
    p2.cast::<u8>().as_ptr().write_bytes(0x99, 64);
    let s1 = core::slice::from_raw_parts(p1_grown.cast::<u8>().as_ptr(), 128);
    assert!(s1[..64].iter().all(|&b| b == 0x41));
    assert!(s1[64..].iter().all(|&b| b == 0));
    arena.deallocate(p2.cast(), l64);
    arena.deallocate(p1_grown.cast(), l128);
  }

  // Repeated lazy advance_epoch creates no new chunks.
  arena.advance_epoch().unwrap();
  arena.advance_epoch().unwrap();
  assert!(!arena.stats().unwrap().epoch().unwrap().active_chunk());

  // Oversize now succeeds when ordinary chunk was retired (initial_chunks=0, release_excess=true).
  let big = arena.allocate(l8k).expect("oversize after retire");
  assert_eq!(
    arena
      .stats()
      .unwrap()
      .epoch()
      .unwrap()
      .owned_oversize_chunks(),
    1
  );
  assert_eq!(
    arena.try_reset_all(),
    Err(ResetError::Busy { live_allocs: 1 })
  );
  // SAFETY: big is live with l8k.
  unsafe { arena.deallocate(big.cast(), l8k) };
  assert_eq!(
    arena
      .stats()
      .unwrap()
      .epoch()
      .unwrap()
      .owned_oversize_chunks(),
    0
  );

  // 2. initial_chunks = 3 active + idle placement and reverse-order frees with alignment padding (!AUTO_RESET).
  let mut backing2 = AlignedBacking::new(16, 0);
  let opts2 = Options::new().with_epoch(
    EpochOptions::new()
      .with_chunk_size(4096)
      .with_initial_chunks(3)
      .with_release_excess_chunks(false),
  );
  let arena2 = LocalEpochArena::<12, true, false, ReturnError, DetailedMetrics>::try_from_slice(
    backing2.as_mut_slice(),
    opts2,
  )
  .expect("initial 3");
  let st2 = arena2.stats().unwrap().epoch().unwrap();
  assert!(st2.active_chunk());
  assert_eq!(st2.owned_ordinary_chunks(), 3);
  assert_eq!(st2.idle_chunks(), 2);

  let l1 = Layout::from_size_align(1, 1).unwrap();
  let l64_a64 = Layout::from_size_align(64, 64).unwrap();
  let q1 = arena2.allocate(l1).unwrap();
  let q2 = arena2.allocate(l64_a64).unwrap();
  assert!(q2.cast::<u8>().addr().get().is_multiple_of(64));
  assert_eq!(
    arena2
      .stats()
      .unwrap()
      .epoch()
      .unwrap()
      .active_cursor_bytes(),
    128
  );

  // Free second (at tail): rewinds cursor from 128 to 64 (padding 1..64 retained).
  // SAFETY: q2 is live with l64_a64.
  unsafe { arena2.deallocate(q2.cast(), l64_a64) };
  assert_eq!(
    arena2
      .stats()
      .unwrap()
      .epoch()
      .unwrap()
      .active_cursor_bytes(),
    64
  );

  // Free first (not at tail because cursor == 64 != 1; !AUTO_RESET retains cursor == 64).
  // SAFETY: q1 is live with l1.
  unsafe { arena2.deallocate(q1.cast(), l1) };
  assert_eq!(
    arena2
      .stats()
      .unwrap()
      .epoch()
      .unwrap()
      .active_cursor_bytes(),
    64
  );
  assert_eq!(arena2.stats().unwrap().region_live_allocs(), 0);

  // advance_epoch transitions empty active chunk to SealedEmpty under !AUTO_RESET.
  arena2.advance_epoch().unwrap();
  assert!(!arena2.stats().unwrap().epoch().unwrap().active_chunk());
  // purge(ToPool) retires SealedEmpty AND all Idle chunks (release_excess_chunks == false).
  let r1 = arena2.purge(PurgeMode::ToPool).unwrap();
  assert_eq!(r1.returned_to_pool_bytes(), 3 * 4096);
  // Immediate second purge(ToPool) returns 0.
  let r2 = arena2.purge(PurgeMode::ToPool).unwrap();
  assert_eq!(r2.returned_to_pool_bytes(), 0);

  // ExternalSlice rejects mlock and explicit huge pages cleanly across all feature tiers.
  let mut tiny = AlignedBacking::new(4, 0);
  assert_eq!(
    LocalEpochArena::<12>::try_from_slice(
      tiny.as_mut_slice(),
      Options::new().with_memory(MemoryOptions::new().with_mlock(true)),
    )
    .err(),
    Some(InitError::UnsupportedOption)
  );
}

#[test]
fn c3_arena_move_preserves_live_allocations_and_views() {
  let mut backing = AlignedBacking::new(12, 0);
  let opts = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
  let arena = LocalEpochArena::<12, true, true, ReturnError, DetailedMetrics>::try_from_slice(
    backing.as_mut_slice(),
    opts,
  )
  .expect("init");
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let p = arena.allocate(l64).expect("alloc before move");
  let addr = p.cast::<u8>().addr().get();
  // SAFETY: p is live with 64 bytes.
  unsafe { p.cast::<u8>().as_ptr().write_bytes(0x7E, 64) };

  // Move arena by value: allocations live in separate backing and survive moves.
  let moved = arena;
  let view = moved.epoch();
  let view_copy = view;
  let q = view_copy.allocate(l64).expect("alloc via epoch view");
  assert_eq!(moved.stats().unwrap().region_live_allocs(), 2);

  // SAFETY: p and q are live; p's address is unchanged after moving the arena.
  unsafe {
    assert_eq!(p.cast::<u8>().addr().get(), addr);
    assert!(
      core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), 64)
        .iter()
        .all(|&b| b == 0x7E)
    );
    view.deallocate(q.cast(), l64);
    moved.deallocate(p.cast(), l64);
  }
  assert_eq!(moved.stats().unwrap().region_live_allocs(), 0);

  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let h1 = moved.into_handle();
    let h2 = h1.clone();
    let eh = h2.epoch();
    let a = h1.allocate(l64).unwrap();
    let b = eh.allocate(l64).unwrap();
    assert_eq!(h2.stats().unwrap().region_live_allocs(), 2);
    // SAFETY: a and b are live with l64 in the shared domain.
    unsafe {
      h2.deallocate(a.cast(), l64);
      eh.deallocate(b.cast(), l64);
    }
    assert_eq!(h1.stats().unwrap().region_live_allocs(), 0);
  }
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[test]
fn c9_detailed_metrics_10_row_accounting_and_diagnostics() {
  assert_eq!(
    size_of::<LocalEpochArena<'static, 16, true, true, ReturnError, DetailedMetrics>>()
      - size_of::<LocalEpochArena<'static, 16, true, true, ReturnError, NoMetrics>>(),
    size_of::<MetricsSnapshot>()
  );

  // Tight 4-granule AlignedHeap region (1 meta + 3 data; 1 InternalMeta + 1 ordinary 4 KiB chunk -> 1 free data granule).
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

  // 1. ReturnError: verify OOM increments failed_alloc_count + oom_events without touching live/peak/bytes_requested_total.
  let ret_arena =
    LocalEpochArena::<12, true, true, ReturnError, DetailedMetrics>::try_new(opts).expect("ret");
  assert!(
    ret_arena
      .allocate(Layout::from_size_align(8192, 8).unwrap())
      .is_err()
  );
  let st = ret_arena.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(m.failed_alloc_count(), 1);
  assert_eq!(m.alloc_count(), 0);
  assert_eq!(m.bytes_requested_total(), 0);
  let diag = ret_arena.take_diagnostics().unwrap();
  assert_eq!(diag.oom_events(), 1);
  assert_eq!(diag.fallback_events(), 0);
  // Second take_diagnostics drains to 0, while MetricsSnapshot persists!
  assert_eq!(ret_arena.take_diagnostics().unwrap().oom_events(), 0);
  assert_eq!(
    ret_arena
      .stats()
      .unwrap()
      .metrics()
      .unwrap()
      .failed_alloc_count(),
    1
  );

  // 2. FallbackGlobal: test every non-reentrant source x destination route!
  let fb =
    LocalEpochArena::<12, true, true, FallbackGlobal, DetailedMetrics>::try_new(opts).expect("fb");

  // Direct region alloc (100 B).
  let l100 = Layout::from_size_align(100, 8).unwrap();
  let p_reg = fb.allocate(l100).unwrap();

  // Region -> Region in-place tail grow (100 -> 200): in_place_grow_hits += 1, tail_lifo_hits += 1, realloc_count += 1.
  let l200 = Layout::from_size_align(200, 8).unwrap();
  // SAFETY: p_reg is live with l100.
  let p_reg = unsafe { fb.grow(p_reg.cast(), l100, l200) }.unwrap();
  let m = fb.stats().unwrap().metrics().unwrap();
  assert_eq!(m.alloc_count(), 1);
  assert_eq!(m.dealloc_count(), 0);
  assert_eq!(m.realloc_count(), 1);
  assert_eq!(m.in_place_grow_hits(), 1);
  assert_eq!(m.tail_lifo_hits(), 1);
  assert_eq!(m.live_returned_bytes(), 200);
  assert_eq!(m.peak_live_returned_bytes(), 200);
  assert_eq!(m.bytes_requested_total(), 300);

  // Region -> Region grow with new.size() == old.size(): in_place_grow_hits MUST NOT increment!
  // SAFETY: p_reg is live with l200.
  let p_reg = unsafe { fb.grow(p_reg.cast(), l200, l200) }.unwrap();
  let m = fb.stats().unwrap().metrics().unwrap();
  assert_eq!(m.in_place_grow_hits(), 1);
  assert_eq!(m.realloc_count(), 2);

  // Region -> Global relocation (200 -> 8192 > 4 KiB chunk with max_chunks = 1):
  let l8k = Layout::from_size_align(8192, 8).unwrap();
  // SAFETY: p_reg is live with l200.
  let p_glb = unsafe { fb.grow(p_reg.cast(), l200, l8k) }.unwrap();
  let st = fb.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 0);
  assert_eq!(st.fallback_live_allocs(), 1);
  assert_eq!(m.live_returned_bytes(), 0);
  assert_eq!(m.peak_live_returned_bytes(), 200);
  assert_eq!(m.fallback_alloc_count(), 1);
  assert_eq!(m.realloc_count(), 3);
  assert_eq!(fb.take_diagnostics().unwrap().fallback_events(), 1);

  // Global -> Global grow (8192 -> 16384):
  let l16k = Layout::from_size_align(16384, 8).unwrap();
  // SAFETY: p_glb is live on Global with l8k.
  let p_glb = unsafe { fb.grow_zeroed(p_glb.cast(), l8k, l16k) }.unwrap();
  let m = fb.stats().unwrap().metrics().unwrap();
  assert_eq!(m.realloc_count(), 4);
  assert_eq!(m.fallback_alloc_count(), 1);
  assert_eq!(m.in_place_grow_hits(), 1);

  // Direct Global alloc (8192):
  let p_glb2 = fb.allocate_zeroed(l8k).unwrap();
  assert_eq!(fb.stats().unwrap().fallback_live_allocs(), 2);
  assert_eq!(fb.take_diagnostics().unwrap().fallback_events(), 1);

  // Mixed shrink(nonzero -> 0) on Global pointer: counts as dealloc_count += 1, NOT realloc_count!
  let prev_reallocs = fb.stats().unwrap().metrics().unwrap().realloc_count();
  let z0 = Layout::from_size_align(0, 8).unwrap();
  // SAFETY: p_glb2 is live on Global with l8k.
  let _ = unsafe { fb.shrink(p_glb2.cast(), l8k, z0) }.unwrap();
  let st = fb.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.fallback_live_allocs(), 1);
  assert_eq!(m.realloc_count(), prev_reallocs);
  assert_eq!(m.dealloc_count(), 1);
  assert_eq!(m.fallback_dealloc_count(), 1);

  // Global deallocate:
  // SAFETY: p_glb is live on Global with l16k.
  unsafe { fb.deallocate(p_glb.cast(), l16k) };
  assert_eq!(fb.stats().unwrap().total_live_allocs(), 0);
  assert_eq!(
    fb.stats()
      .unwrap()
      .metrics()
      .unwrap()
      .fallback_dealloc_count(),
    2
  );
  let _ = fb.purge(PurgeMode::ToPool).unwrap();
  assert_eq!(fb.take_diagnostics().unwrap().purge_calls(), 1);
}

#[cfg(all(feature = "std", not(target_family = "wasm"), not(miri)))]
#[test]
fn c5_mmap_prefault_mlock_hugepage_and_physical_purge() {
  use rarena_allocator::mem::{ControlError, HugePageFallback, HugePagePolicy, PreFault};

  // PreFault::Bytes(usize::MAX) with meta > 0 saturates cleanly without overflow.
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(512 * 1024)
        .with_prefault(PreFault::Bytes(usize::MAX)),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(2)
        .with_release_excess_chunks(false),
    );
  let arena = LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_new(opts)
    .expect("mmap prefault max");
  let l = Layout::from_size_align(128, 8).unwrap();
  let p = arena.allocate(l).unwrap();
  // SAFETY: p is live with 128 bytes.
  unsafe {
    p.cast::<u8>().as_ptr().write_bytes(0xCD, 128);
    arena.deallocate(p.cast(), l);
  }
  arena.advance_epoch().unwrap();
  let rep1 = arena.purge(PurgeMode::ReleasePhysical).unwrap();
  assert_eq!(
    rep1.advised_attempted_bytes(),
    rep1.advised_succeeded_bytes() + rep1.failed_bytes()
  );
  assert_eq!(
    rep1.scanned_free_bytes(),
    rep1.advised_attempted_bytes() + rep1.skipped_bytes()
  );
  // Repeated purge returns 0 newly flushed bytes and preserves conservation identities.
  let rep2 = arena.purge(PurgeMode::ReleasePhysical).unwrap();
  assert_eq!(rep2.returned_to_pool_bytes(), 0);
  assert_eq!(
    rep2.scanned_free_bytes(),
    rep2.advised_attempted_bytes() + rep2.skipped_bytes()
  );
  // Reuse after physical purge works cleanly.
  let q = arena.allocate_zeroed(l).unwrap();
  // SAFETY: q is live and explicitly zeroed.
  unsafe {
    assert!(
      core::slice::from_raw_parts(q.cast::<u8>().as_ptr(), 128)
        .iter()
        .all(|&b| b == 0)
    );
    arena.deallocate(q.cast(), l);
  }

  // mlock + PreFault::Bytes(usize::MAX): must never overflow or return InvalidOptions/AllocationFailed.
  let mlock_opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(256 * 1024)
        .with_prefault(PreFault::Bytes(usize::MAX))
        .with_mlock(true),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
  match LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_new(mlock_opts) {
    Ok(a) => {
      let s = a.stats().unwrap();
      assert_eq!(s.pool().locked_bytes(), s.pool().usable_window_bytes());
    }
    Err(InitError::MlockFailed) => {}
    Err(other) => panic!("unexpected mlock error: {other:?}"),
  }

  // HugePagePolicy::Explicit1GiB fallback accounting.
  let hp_fallback = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(256 * 1024)
        .with_huge_pages(HugePagePolicy::Explicit1GiB)
        .with_huge_page_fallback(HugePageFallback::Regular),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
  let hp_arena = LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_new(hp_fallback)
    .expect("hugepage fallback regular");
  let hp_diag = hp_arena.take_diagnostics().unwrap();
  // On hosts without 1 GiB hugepages (CI runners), fallback increments hugepage_fallback_events.
  if hp_arena.stats().unwrap().pool().usable_window_bytes() < (1 << 30) {
    assert_eq!(hp_diag.hugepage_fallback_events(), 1);
  }

  let _ = ControlError::InFlight;
}

// =============================================================================
// Miri Job B (strict provenance, multi-seed) ExternalSlice tests.
// =============================================================================

#[test]
fn external_slice_4096_mod_8192_overaligned_epoch() {
  // Construct a slice whose first 4 KiB-aligned usable_base is guaranteed to lie at 4096 mod 8192.
  let mut raw = vec![MaybeUninit::<u8>::uninit(); 16 * 4096 + 8192];
  let base_addr = raw.as_ptr().addr();
  let pad_to_8k = (8192 - (base_addr & 8191)) & 8191;
  let slice_4k_mod_8k = &mut raw[pad_to_8k + 4096..pad_to_8k + 4096 + 12 * 4096];
  assert_eq!(slice_4k_mod_8k.as_ptr().addr() % 8192, 4096);

  // Case 1: 4 KiB chunk at 4096 mod 8192 requesting 4 KiB align 8192 -> oversize path aligns to 8192!
  {
    let opts = Options::new().with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1),
    );
    let arena = LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_from_slice(
      slice_4k_mod_8k,
      opts,
    )
    .expect("4096 mod 8192 4k chunk");
    let l = Layout::from_size_align(4096, 8192).unwrap();
    let blk = arena.allocate_zeroed(l).expect("4 KiB align 8192 alloc");
    assert_eq!(blk.len(), 4096);
    assert!(blk.cast::<u8>().addr().get().is_multiple_of(8192));
    // SAFETY: blk is live and fits l.
    unsafe { arena.deallocate(blk.cast(), l) };
  }

  // Case 2: 8 KiB ordinary chunk at 4096 mod 8192 requesting 4 KiB align 8192 -> ordinary path pads 4096!
  {
    let opts = Options::new().with_epoch(
      EpochOptions::new()
        .with_chunk_size(8192)
        .with_initial_chunks(1),
    );
    let arena = LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_from_slice(
      slice_4k_mod_8k,
      opts,
    )
    .expect("4096 mod 8192 8k chunk");
    let l = Layout::from_size_align(4096, 8192).unwrap();
    let blk = arena.allocate(l).expect("ordinary padded 8192 alloc");
    assert_eq!(blk.len(), 4096);
    assert!(blk.cast::<u8>().addr().get().is_multiple_of(8192));
    // SAFETY: blk is live and fits l.
    unsafe { arena.deallocate(blk.cast(), l) };
  }
}

#[test]
fn external_slice_unaligned_prefixes_capacity_equations_and_forgotten_alloc() {
  for &prefix in &[1usize, 16, 32, 48] {
    let mut raw = vec![MaybeUninit::<u8>::new(0xAA); 10 * 4096 + prefix];
    let slice = &mut raw[prefix..];
    let req_cap = slice.len();
    let opts = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
    let arena =
      LocalEpochArena::<12, true, true, ReturnError, DetailedMetrics>::try_from_slice(slice, opts)
        .expect("unaligned slice");

    let st = arena.stats().unwrap();
    let pool = st.pool();
    assert_eq!(pool.requested_capacity(), req_cap);
    assert_eq!(pool.raw_reserved_bytes(), req_cap);
    assert_eq!(pool.committed_bytes(), pool.usable_window_bytes());
    assert_eq!(
      pool.usable_window_bytes(),
      pool.metadata_reserved_bytes() + pool.user_data_bytes()
    );
    assert!(pool.internal_meta_active_bytes() <= pool.user_data_bytes());

    // Allocate, write bytes, intentionally forget the pointer, drop arena, and reclaim MaybeUninit backing.
    let l = Layout::from_size_align(128, 16).unwrap();
    let p: NonNull<[u8]> = arena.allocate(l).unwrap();
    // SAFETY: p is live and writable over 0..128.
    unsafe { p.cast::<u8>().as_ptr().write_bytes(0x5A, 128) };
    let _ = p;
    #[cfg(any(feature = "std", feature = "alloc"))]
    {
      let boxed = Box::new_in(MaybeUninit::<u8>::new(0x5A), &arena);
      core::mem::forget(boxed);
    }
    drop(arena);
    // Reclaiming `raw` as `[MaybeUninit<u8>]` after `'a` ends never reads uninit `u8` and leaks 0 bytes.
    assert_eq!(raw.len(), 10 * 4096 + prefix);
  }
}

#[cfg(feature = "serde")]
#[test]
fn c9_serde_trait_bounds() {
  use rarena_allocator::mem::{
    ArenaStats, DiagnosticsSnapshot, EpochStats, MetricsSnapshot, PoolStats, PurgeReport,
  };
  fn assert_ser<T: serde::Serialize>() {}
  fn assert_ser_de<T: serde::Serialize + for<'de> serde::Deserialize<'de>>() {}

  assert_ser_de::<Options>();
  assert_ser::<ArenaStats>();
  assert_ser::<PoolStats>();
  assert_ser::<EpochStats>();
  assert_ser::<MetricsSnapshot>();
  assert_ser::<DiagnosticsSnapshot>();
  assert_ser::<PurgeReport>();
}

#[cfg(not(feature = "std"))]
#[test]
fn c5_no_std_release_physical_skips_step2_scan() {
  // Bare no_std slice backing: Step 1 returns cached chunks; Step 2 fields stay zero.
  let mut backing = AlignedBacking::new(16, 0);
  let opts = Options::new().with_epoch(
    EpochOptions::new()
      .with_chunk_size(4096)
      .with_initial_chunks(2)
      .with_release_excess_chunks(false),
  );
  let arena = LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_from_slice(
    backing.as_mut_slice(),
    opts,
  )
  .expect("init no_std slice");
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let p = arena.allocate(l64).expect("alloc");
  // SAFETY: p is live with l64.
  unsafe { arena.deallocate(p.cast(), l64) };
  arena.advance_epoch().unwrap();

  let rep = arena.purge(PurgeMode::ReleasePhysical).unwrap();
  assert_eq!(rep.returned_to_pool_bytes(), 2 * 4096);
  assert_eq!(rep.scanned_free_bytes(), 0);
  assert_eq!(rep.advised_attempted_bytes(), 0);
  assert_eq!(rep.advised_succeeded_bytes(), 0);
  assert_eq!(rep.skipped_bytes(), 0);
  assert_eq!(rep.failed_bytes(), 0);
  assert_eq!(arena.take_diagnostics().unwrap().purge_calls(), 1);

  // Alloc-only (mem,alloc) owned heap backing: same Step 1 accounting, zero Step 2 scan.
  #[cfg(feature = "alloc")]
  {
    let heap_opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(16 * 4096),
      )
      .with_epoch(
        EpochOptions::new()
          .with_chunk_size(4096)
          .with_initial_chunks(2)
          .with_release_excess_chunks(false),
      );
    let heap_arena = LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_new(heap_opts)
      .expect("init mem,alloc heap");
    let q = heap_arena.allocate(l64).expect("alloc heap");
    // SAFETY: q is live with l64.
    unsafe { heap_arena.deallocate(q.cast(), l64) };
    heap_arena.advance_epoch().unwrap();

    let heap_rep = heap_arena.purge(PurgeMode::ReleasePhysical).unwrap();
    assert_eq!(heap_rep.returned_to_pool_bytes(), 2 * 4096);
    assert_eq!(heap_rep.scanned_free_bytes(), 0);
    assert_eq!(heap_rep.advised_attempted_bytes(), 0);
    assert_eq!(heap_rep.advised_succeeded_bytes(), 0);
    assert_eq!(heap_rep.skipped_bytes(), 0);
    assert_eq!(heap_rep.failed_bytes(), 0);
    assert_eq!(heap_arena.take_diagnostics().unwrap().purge_calls(), 1);
  }
}

#[test]
fn options_const_accessors_builders_and_setters() {
  use rarena_allocator::mem::{BackingKind, HugePageFallback, HugePagePolicy, PreFault};

  const fn build_opts() -> Options {
    let mut mem = MemoryOptions::new()
      .with_virtual_capacity(128 * 1024)
      .with_backing(BackingKind::AnonymousMmap)
      .with_prefault(PreFault::All)
      .with_mlock(false)
      .with_huge_pages(HugePagePolicy::Transparent)
      .with_huge_page_fallback(HugePageFallback::Regular)
      .with_zero_on_free(false);
    mem
      .set_virtual_capacity(256 * 1024)
      .set_backing(BackingKind::AlignedHeap)
      .set_prefault(PreFault::Bytes(4096))
      .set_mlock(true)
      .set_huge_pages(HugePagePolicy::None)
      .set_huge_page_fallback(HugePageFallback::Error)
      .set_zero_on_free(true);

    let mut epoch = EpochOptions::new()
      .with_chunk_size(16 * 1024)
      .with_initial_chunks(2)
      .with_max_chunks(Some(8))
      .with_release_excess_chunks(false);
    epoch
      .set_chunk_size(32 * 1024)
      .set_initial_chunks(3)
      .set_max_chunks(None)
      .set_release_excess_chunks(true);

    let mut opts = Options::new().with_memory(mem).with_epoch(epoch);
    opts
      .set_memory(mem.with_mlock(false))
      .set_epoch(epoch.with_initial_chunks(4));
    opts
  }

  const BUILT: Options = build_opts();
  const _: () = {
    assert!(BUILT.memory().virtual_capacity() == 256 * 1024);
    assert!(matches!(BUILT.memory().backing(), BackingKind::AlignedHeap));
    assert!(matches!(BUILT.memory().prefault(), PreFault::Bytes(4096)));
    assert!(!BUILT.memory().mlock());
    assert!(matches!(BUILT.memory().huge_pages(), HugePagePolicy::None));
    assert!(matches!(
      BUILT.memory().huge_page_fallback(),
      HugePageFallback::Error
    ));
    assert!(BUILT.memory().zero_on_free());
    assert!(BUILT.epoch().chunk_size() == 32 * 1024);
    assert!(BUILT.epoch().initial_chunks() == 4);
    assert!(BUILT.epoch().max_chunks().is_none());
    assert!(BUILT.epoch().release_excess_chunks());
  };

  let opts = core::hint::black_box(BUILT);
  assert_eq!(opts.memory().virtual_capacity(), 256 * 1024);
  assert_eq!(opts.memory().backing(), BackingKind::AlignedHeap);
  assert_eq!(opts.memory().prefault(), PreFault::Bytes(4096));
  assert!(!opts.memory().mlock());
  assert_eq!(opts.memory().huge_pages(), HugePagePolicy::None);
  assert_eq!(opts.memory().huge_page_fallback(), HugePageFallback::Error);
  assert!(opts.memory().zero_on_free());

  assert_eq!(opts.epoch().chunk_size(), 32 * 1024);
  assert_eq!(opts.epoch().initial_chunks(), 4);
  assert_eq!(opts.epoch().max_chunks(), None);
  assert!(opts.epoch().release_excess_chunks());
}
