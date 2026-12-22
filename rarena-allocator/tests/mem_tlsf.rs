#![cfg(feature = "mem")]

use core::{
  alloc::{Allocator, Layout},
  mem::{MaybeUninit, size_of},
  ptr::NonNull,
};

use rarena_allocator::mem::{
  DefaultTlsfProfile, DetailedMetrics, InitError, LocalTlsfArena, MemoryOptions, MetricsPolicy,
  NoMetrics, Options, PurgeMode, ReturnError, TlsfOptions, TlsfProfile,
};

#[cfg(any(feature = "std", feature = "alloc"))]
use rarena_allocator::mem::{BackingKind, FallbackGlobal, MetricsSnapshot};

#[repr(C, align(64))]
struct Aligned64([MaybeUninit<u8>; 64]);

struct AlignedBacking {
  blocks: Vec<Aligned64>,
}

impl AlignedBacking {
  fn new(bytes: usize, fill: u8) -> Self {
    let count = bytes.div_ceil(64);
    let mut blocks = Vec::with_capacity(count);
    for _ in 0..count {
      blocks.push(Aligned64([MaybeUninit::new(fill); 64]));
    }
    Self { blocks }
  }

  fn as_mut_slice(&mut self) -> &mut [MaybeUninit<u8>] {
    let len = self.blocks.len() * 64;
    // SAFETY: Aligned64 is #[repr(C, align(64))] wrapping contiguous [MaybeUninit<u8>; 64].
    unsafe {
      core::slice::from_raw_parts_mut(self.blocks.as_mut_ptr().cast::<MaybeUninit<u8>>(), len)
    }
  }
}

fn check_14_row_tlsf_matrix<M: MetricsPolicy>(in_place_grow: bool, zero_on_free: bool) {
  let mut backing = AlignedBacking::new(16 * 1024, 0xCC);
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(zero_on_free))
    .with_tlsf(TlsfOptions::new().with_in_place_grow(in_place_grow));
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, M>::try_from_slice(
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

  // Row 3 & Row 4: nonzero allocate and allocate_zeroed (explicitly zeroed over dirty 0xCC).
  let l17 = Layout::from_size_align(17, 8).unwrap();
  let b1 = arena.allocate(l17).expect("row 3");
  assert!(b1.len() >= 17);
  // SAFETY: b1 is live and writable over its full returned length.
  unsafe { b1.cast::<u8>().as_ptr().write_bytes(0x55, b1.len()) };

  let b2 = arena.allocate_zeroed(l17).expect("row 4");
  assert!(b2.len() >= 17);
  // SAFETY: b2 is live and explicitly zeroed over its full returned length.
  unsafe {
    let slice = core::slice::from_raw_parts(b2.cast::<u8>().as_ptr(), b2.len());
    assert!(slice.iter().all(|&b| b == 0));
  }
  // SAFETY: b2 is live and fits l17.
  unsafe { arena.deallocate(b2.cast(), l17) };

  // Row 7 & Row 9: 0 -> nonzero grow and grow_zeroed delegate to allocate / allocate_zeroed.
  let l64 = Layout::from_size_align(64, 8).unwrap();
  // SAFETY: zst_l has size 0 and l64 > 0.
  let g7 = unsafe { arena.grow(z1.cast(), zst_l, l64) }.expect("row 7");
  assert!(g7.len() >= 64);
  // SAFETY: g7 is live and writable.
  unsafe { g7.cast::<u8>().as_ptr().write_bytes(0xAB, g7.len()) };
  // SAFETY: g7 is live and fits l64.
  unsafe { arena.deallocate(g7.cast(), l64) };

  // SAFETY: zst_l has size 0 and l64 > 0.
  let g9 = unsafe { arena.grow_zeroed(z1.cast(), zst_l, l64) }.expect("row 9");
  assert!(g9.len() >= 64);
  // SAFETY: g9 is live and explicitly zeroed over its full returned length.
  unsafe {
    let slice = core::slice::from_raw_parts(g9.cast::<u8>().as_ptr(), g9.len());
    assert!(slice.iter().all(|&b| b == 0));
    g9.cast::<u8>().as_ptr().write_bytes(0x33, 64);
  }

  // Row 12 & Row 13: grow_zeroed (Case 2 in-place when enabled, Case 3 relocate otherwise).
  let l256 = Layout::from_size_align(256, 8).unwrap();
  // SAFETY: g9 is live with l64 and l256 >= l64.
  let g13 = unsafe { arena.grow_zeroed(g9.cast(), l64, l256) }.expect("row 13");
  assert!(g13.len() >= 256);
  // SAFETY: g13 preserves 0..64 (0x33) and zeroes 64..returned_len.
  unsafe {
    let slice = core::slice::from_raw_parts(g13.cast::<u8>().as_ptr(), g13.len());
    assert!(slice[..64].iter().all(|&b| b == 0x33));
    assert!(slice[64..].iter().all(|&b| b == 0));
  }

  // Row 13 with stricter alignment (256) forcing alignment check / relocation.
  let l128_a256 = Layout::from_size_align(128, 256).unwrap();
  // SAFETY: b1 is live with l17 and l128_a256 >= l17.
  let b1_grown = unsafe { arena.grow_zeroed(b1.cast(), l17, l128_a256) }.expect("row 13 align");
  assert!(b1_grown.len() >= 128);
  assert!(b1_grown.cast::<u8>().addr().get().is_multiple_of(256));
  // SAFETY: b1_grown preserves 0..17 (0x55) and zeroes 17..returned_len.
  unsafe {
    let slice = core::slice::from_raw_parts(b1_grown.cast::<u8>().as_ptr(), b1_grown.len());
    assert!(slice[..17].iter().all(|&b| b == 0x55));
    assert!(slice[17..].iter().all(|&b| b == 0));
  }

  // Row 14: shrink (nonzero -> smaller nonzero) with tail split.
  let l32 = Layout::from_size_align(32, 8).unwrap();
  // SAFETY: g13 is live with l256 and l32 <= l256.
  let g14 = unsafe { arena.shrink(g13.cast(), l256, l32) }.expect("row 14 shrink");
  assert!(g14.len() >= 32);
  assert!(g14.len() < g13.len());
  // SAFETY: g14 preserves 0..32 (0x33).
  unsafe {
    let slice = core::slice::from_raw_parts(g14.cast::<u8>().as_ptr(), 32);
    assert!(slice.iter().all(|&b| b == 0x33));
  }

  // Whole-block failure preservation: grow past backing fails and leaves full block intact.
  let full_len = b1_grown.len();
  // SAFETY: b1_grown is live over 0..full_len.
  unsafe { b1_grown.cast::<u8>().as_ptr().write_bytes(0x7A, full_len) };
  let huge_fail = Layout::from_size_align(64 * 1024, 256).unwrap();
  // SAFETY: b1_grown is live with l128_a256 and huge_fail >= l128_a256.
  assert!(unsafe { arena.grow(b1_grown.cast(), l128_a256, huge_fail) }.is_err());
  // SAFETY: failed grow leaves ENTIRE 0..full_len untouched.
  unsafe {
    let slice = core::slice::from_raw_parts(b1_grown.cast::<u8>().as_ptr(), full_len);
    assert!(slice.iter().all(|&b| b == 0x7A));
  }

  // Row 11: shrink(nonzero -> 0) delegates to deallocate and ALWAYS returns Ok(dangling).
  // SAFETY: b1_grown is live with l128_a256.
  let s11 = unsafe { arena.shrink(b1_grown.cast(), l128_a256, zst_l) }.expect("row 11");
  assert_eq!(s11.len(), 0);
  // SAFETY: g14 is live with l32.
  unsafe { arena.deallocate(g14.cast(), l32) };

  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
}

#[test]
fn c6_allocator_14_row_matrix_standalone_tlsf() {
  for in_place_grow in [false, true] {
    for zero_on_free in [false, true] {
      check_14_row_tlsf_matrix::<NoMetrics>(in_place_grow, zero_on_free);
      check_14_row_tlsf_matrix::<DetailedMetrics>(in_place_grow, zero_on_free);
    }
  }
}

fn check_profile_smoke<P: TlsfProfile>() {
  let mut backing = AlignedBacking::new(8192, 0xA5);
  let arena = LocalTlsfArena::<P, ReturnError, NoMetrics>::try_from_slice(
    backing.as_mut_slice(),
    Options::new(),
  )
  .expect("profile try_from_slice");
  let l1 = Layout::from_size_align(1, 1).unwrap();
  let l2 = Layout::from_size_align(300, 64).unwrap();
  let p = arena.allocate_zeroed(l1).expect("1B alloc");
  assert!(p.cast::<u8>().addr().get().is_multiple_of(P::MIN_ALIGN));
  // SAFETY: p is live and zeroed over its full returned length.
  unsafe {
    assert!(
      core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), p.len())
        .iter()
        .all(|&b| b == 0)
    );
    let q = arena.grow_zeroed(p.cast(), l1, l2).expect("grow");
    assert!(q.cast::<u8>().addr().get().is_multiple_of(64));
    assert!(
      core::slice::from_raw_parts(q.cast::<u8>().as_ptr(), q.len())
        .iter()
        .all(|&b| b == 0)
    );
    arena.deallocate(q.cast(), l2);
  }
  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
}

#[test]
fn c6_n2_all_width_profiles_and_2gib_rejection() {
  #[cfg(target_pointer_width = "64")]
  {
    use rarena_allocator::mem::{TlsfSl4Align16Fl28, TlsfSl5Align16Fl32};
    check_profile_smoke::<TlsfSl4Align16Fl28>();
    check_profile_smoke::<TlsfSl5Align16Fl32>();
    #[cfg(any(feature = "std", feature = "alloc"))]
    {
      let opts = Options::new().with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(2 * 1024 * 1024 * 1024),
      );
      assert_eq!(
        LocalTlsfArena::<TlsfSl4Align16Fl28>::try_new(opts).err(),
        Some(InitError::ExceedsProfileLimit)
      );
    }
  }

  #[cfg(target_pointer_width = "32")]
  {
    use rarena_allocator::mem::{TlsfSl4Align8Fl28, TlsfSl5Align8Fl28};
    check_profile_smoke::<TlsfSl4Align8Fl28>();
    check_profile_smoke::<TlsfSl5Align8Fl28>();
    #[cfg(any(feature = "std", feature = "alloc"))]
    {
      let opts = Options::new().with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(2usize << 30),
      );
      assert_eq!(
        LocalTlsfArena::<TlsfSl4Align8Fl28>::try_new(opts).err(),
        Some(InitError::ExceedsProfileLimit)
      );
    }
  }
}

#[test]
fn c6_zero_on_free_scrubs_payload_and_shrink_tail() {
  let mut backing = AlignedBacking::new(4096, 0xEE);
  let opts = Options::new().with_memory(MemoryOptions::new().with_zero_on_free(true));
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
    backing.as_mut_slice(),
    opts,
  )
  .expect("init");

  let l512 = Layout::from_size_align(512, 8).unwrap();
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let blk = arena.allocate(l512).expect("alloc 512");
  let old_len = blk.len();
  // SAFETY: blk is live over 0..old_len.
  unsafe { blk.cast::<u8>().as_ptr().write_bytes(0xDD, old_len) };

  // Shrink splits off tail; zero_on_free scrubs [new_len..old_len) before linking the tail.
  // SAFETY: blk is live with l512 and l64 <= l512.
  let shrunk = unsafe { arena.shrink(blk.cast(), l512, l64) }.expect("shrink");
  assert!(shrunk.len() < old_len);
  // Allocate from the newly split tail and verify bytes past the 2 free-link words were scrubbed.
  let l256 = Layout::from_size_align(256, 8).unwrap();
  let reused = arena.allocate(l256).expect("realloc tail");
  let link_words = 2 * size_of::<usize>();
  // SAFETY: reused came from the scrubbed split tail; bytes past the overwritten free-list links
  // and before the footer remain zero.
  unsafe {
    let slice = core::slice::from_raw_parts(reused.cast::<u8>().as_ptr(), reused.len());
    assert!(
      slice[link_words..reused.len() - size_of::<usize>()]
        .iter()
        .all(|&b| b == 0)
    );
    reused.cast::<u8>().as_ptr().write_bytes(0xCC, reused.len());
    arena.deallocate(reused.cast(), l256);
    arena.deallocate(shrunk.cast(), l64);
  }
  // Verify zero_on_free scrubs payload on deallocate as well (bounded by a live guard block).
  // Subtracting one header word gives an exact power-of-two 512-byte physical block on both
  // 32-bit and 64-bit profiles so Step A maps directly to the freed block's exact bucket.
  let l_exact = Layout::from_size_align(512 - size_of::<usize>(), 8).unwrap();
  let victim = arena.allocate(l_exact).expect("alloc victim");
  let guard = arena.allocate(l64).expect("alloc guard");
  // SAFETY: victim is live over 0..victim.len().
  unsafe {
    victim.cast::<u8>().as_ptr().write_bytes(0xEE, victim.len());
    arena.deallocate(victim.cast(), l_exact);
  }
  let again = arena.allocate(l_exact).expect("realloc victim slot");
  assert_eq!(again.cast::<u8>(), victim.cast::<u8>());
  // SAFETY: again reuses victim's scrubbed slot; bytes between free links and footer are zero.
  unsafe {
    let slice = core::slice::from_raw_parts(again.cast::<u8>().as_ptr(), again.len());
    assert!(
      slice[link_words..again.len() - size_of::<usize>()]
        .iter()
        .all(|&b| b == 0)
    );
    arena.deallocate(again.cast(), l_exact);
    arena.deallocate(guard.cast(), l64);
  }
  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
}

#[test]
fn c3_tlsf_arena_move_and_shared_handles() {
  let mut backing = AlignedBacking::new(8192, 0);
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_from_slice(
    backing.as_mut_slice(),
    Options::new(),
  )
  .expect("init");
  let l64 = Layout::from_size_align(64, 16).unwrap();
  let p = arena.allocate(l64).expect("alloc before move");
  let addr = p.cast::<u8>().addr().get();
  // SAFETY: p is live over 0..64.
  unsafe { p.cast::<u8>().as_ptr().write_bytes(0x7E, 64) };

  let moved = arena;
  let q = moved.allocate(l64).expect("alloc after move");
  assert_eq!(moved.stats().unwrap().region_live_allocs(), 2);
  // SAFETY: p and q are live; p's address is unchanged after moving the arena.
  unsafe {
    assert_eq!(p.cast::<u8>().addr().get(), addr);
    assert!(
      core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), 64)
        .iter()
        .all(|&b| b == 0x7E)
    );
    moved.deallocate(q.cast(), l64);
    moved.deallocate(p.cast(), l64);
  }
  assert_eq!(moved.stats().unwrap().region_live_allocs(), 0);

  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let h1 = moved.into_handle();
    let h2 = h1.clone();
    let a = h1.allocate(l64).unwrap();
    let b = h2.allocate(l64).unwrap();
    assert_eq!(h2.stats().unwrap().region_live_allocs(), 2);
    // SAFETY: a and b are live with l64 in the shared handle domain.
    unsafe {
      h2.deallocate(a.cast(), l64);
      h1.deallocate(b.cast(), l64);
    }
    assert_eq!(h1.stats().unwrap().region_live_allocs(), 0);
  }
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[test]
fn c9_tlsf_detailed_metrics_10_row_accounting_and_diagnostics() {
  assert_eq!(
    size_of::<LocalTlsfArena<'static, DefaultTlsfProfile, ReturnError, DetailedMetrics>>()
      - size_of::<LocalTlsfArena<'static, DefaultTlsfProfile, ReturnError, NoMetrics>>(),
    size_of::<MetricsSnapshot>()
  );

  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(4096),
  );

  // 1. ReturnError OOM increments failed_alloc_count + oom_events without changing live/peak/requested.
  let ret_arena =
    LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_new(opts).expect("ret");
  assert!(
    ret_arena
      .allocate(Layout::from_size_align(8192, 8).unwrap())
      .is_err()
  );
  let m = ret_arena.stats().unwrap().metrics().unwrap();
  assert_eq!(m.failed_alloc_count(), 1);
  assert_eq!(m.alloc_count(), 0);
  assert_eq!(m.bytes_requested_total(), 0);
  let diag = ret_arena.take_diagnostics().unwrap();
  assert_eq!(diag.oom_events(), 1);
  assert_eq!(diag.fallback_events(), 0);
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

  // 2. FallbackGlobal: verify every source x destination route with exact physical prev_phys!
  let fb =
    LocalTlsfArena::<DefaultTlsfProfile, FallbackGlobal, DetailedMetrics>::try_new(opts).unwrap();
  let l17 = Layout::from_size_align(17, 8).unwrap();
  let p_reg = fb.allocate(l17).unwrap();
  let phys1 = p_reg.len();
  assert!(phys1 >= 17);
  assert_eq!(
    fb.stats().unwrap().metrics().unwrap().live_returned_bytes(),
    phys1
  );

  // Case 1 in-place grow inside existing physical block (17 -> phys1): in_place_grow_hits += 1.
  let l_same_phys = Layout::from_size_align(phys1, 8).unwrap();
  // SAFETY: p_reg is live with l17.
  let p_reg = unsafe { fb.grow(p_reg.cast(), l17, l_same_phys) }.unwrap();
  assert_eq!(p_reg.len(), phys1);
  let m = fb.stats().unwrap().metrics().unwrap();
  assert_eq!(m.in_place_grow_hits(), if phys1 > 17 { 1 } else { 0 });
  assert_eq!(m.tail_lifo_hits(), 0);
  assert_eq!(m.live_returned_bytes(), phys1);

  // Grow with new.size() == old.size(): in_place_grow_hits MUST NOT increment.
  let prev_hits = m.in_place_grow_hits();
  // SAFETY: p_reg is live with l_same_phys.
  let p_reg = unsafe { fb.grow(p_reg.cast(), l_same_phys, l_same_phys) }.unwrap();
  assert_eq!(
    fb.stats().unwrap().metrics().unwrap().in_place_grow_hits(),
    prev_hits
  );

  // Case 2 in-place grow into free successor (phys1 -> 256): in_place_grow_hits += 1, tail_lifo_hits == 0.
  let l256 = Layout::from_size_align(256, 8).unwrap();
  // SAFETY: p_reg is live with l_same_phys.
  let p_reg = unsafe { fb.grow_zeroed(p_reg.cast(), l_same_phys, l256) }.unwrap();
  let phys2 = p_reg.len();
  assert!(phys2 >= 256);
  let m = fb.stats().unwrap().metrics().unwrap();
  assert_eq!(m.in_place_grow_hits(), prev_hits + 1);
  assert_eq!(m.tail_lifo_hits(), 0);
  assert_eq!(m.live_returned_bytes(), phys2);
  assert_eq!(m.peak_live_returned_bytes(), phys2);

  // Region -> Global relocation (256 -> 8192 > 4096 region): live_returned_bytes drops to 0!
  let l8k = Layout::from_size_align(8192, 8).unwrap();
  // SAFETY: p_reg is live with l256.
  let p_glb = unsafe { fb.grow(p_reg.cast(), l256, l8k) }.unwrap();
  let st = fb.stats().unwrap();
  let m = st.metrics().unwrap();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.fallback_live_allocs(), 1);
  assert_eq!(m.live_returned_bytes(), 0);
  assert_eq!(m.peak_live_returned_bytes(), phys2);
  assert_eq!(m.fallback_alloc_count(), 1);
  assert_eq!(fb.take_diagnostics().unwrap().fallback_events(), 1);

  // Global -> Global grow_zeroed (8192 -> 16384):
  let l16k = Layout::from_size_align(16384, 8).unwrap();
  // SAFETY: p_glb is live on Global with l8k.
  let p_glb = unsafe { fb.grow_zeroed(p_glb.cast(), l8k, l16k) }.unwrap();

  // Direct Global alloc (8192) + mixed shrink(nonzero -> 0):
  let p_glb2 = fb.allocate_zeroed(l8k).unwrap();
  assert_eq!(fb.take_diagnostics().unwrap().fallback_events(), 1);
  let reallocs_before = fb.stats().unwrap().metrics().unwrap().realloc_count();
  let z0 = Layout::from_size_align(0, 8).unwrap();
  // SAFETY: p_glb2 is live on Global with l8k.
  let _ = unsafe { fb.shrink(p_glb2.cast(), l8k, z0) }.unwrap();
  let m = fb.stats().unwrap().metrics().unwrap();
  assert_eq!(m.realloc_count(), reallocs_before);
  assert_eq!(m.dealloc_count(), 1);
  assert_eq!(m.fallback_dealloc_count(), 1);

  // Free remaining Global block and verify purge returns empty report + increments purge_calls.
  // SAFETY: p_glb is live on Global with l16k.
  unsafe { fb.deallocate(p_glb.cast(), l16k) };
  assert_eq!(fb.stats().unwrap().total_live_allocs(), 0);
  assert_eq!(fb.purge(PurgeMode::ToPool).unwrap().scanned_free_bytes(), 0);
  assert_eq!(
    fb.purge(PurgeMode::ReleasePhysical)
      .unwrap()
      .scanned_free_bytes(),
    0
  );
  assert_eq!(fb.take_diagnostics().unwrap().purge_calls(), 2);
}

#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
  fn next(&mut self) -> u64 {
    self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = self.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
  }
}

struct LiveSlot {
  ptr: NonNull<u8>,
  req_size: usize,
  align: usize,
  returned_len: usize,
  fill: u8,
}

fn run_shadow_fuzz<M: MetricsPolicy>(seed: u64, steps: usize, in_place_grow: bool) {
  let mut backing = AlignedBacking::new(64 * 1024, 0xAA);
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(true))
    .with_tlsf(TlsfOptions::new().with_in_place_grow(in_place_grow));
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, M>::try_from_slice(
    backing.as_mut_slice(),
    opts,
  )
  .expect("fuzz init");

  let mut rng = SplitMix64(seed);
  let mut live: Vec<LiveSlot> = Vec::with_capacity(64);
  let mut exp_live_bytes = 0usize;
  let mut exp_peak_bytes = 0usize;
  let mut exp_allocs = 0u64;
  let mut exp_deallocs = 0u64;
  let mut exp_reallocs = 0u64;
  let mut exp_failed = 0u64;

  let aligns = [1usize, 8, 16, 32, 64, 256];

  for step in 0..steps {
    let op = rng.next() % 10;
    if live.is_empty() || (op < 4 && live.len() < 48) {
      let sz = 1 + (rng.next() % 1500) as usize;
      let align = aligns[(rng.next() % aligns.len() as u64) as usize];
      let layout = Layout::from_size_align(sz, align).unwrap();
      let zeroed = (rng.next() & 1) == 0;
      let res = if zeroed {
        arena.allocate_zeroed(layout)
      } else {
        arena.allocate(layout)
      };
      match res {
        Ok(blk) => {
          assert!(blk.len() >= sz);
          assert!(blk.cast::<u8>().addr().get().is_multiple_of(align));
          let fill = ((step & 0xFE) as u8).wrapping_add(1);
          // SAFETY: blk is exclusively owned over 0..blk.len().
          unsafe {
            if zeroed {
              assert!(
                core::slice::from_raw_parts(blk.cast::<u8>().as_ptr(), blk.len())
                  .iter()
                  .all(|&b| b == 0)
              );
            }
            blk.cast::<u8>().as_ptr().write_bytes(fill, blk.len());
          }
          exp_live_bytes += blk.len();
          exp_peak_bytes = exp_peak_bytes.max(exp_live_bytes);
          exp_allocs += 1;
          live.push(LiveSlot {
            ptr: blk.cast(),
            req_size: sz,
            align,
            returned_len: blk.len(),
            fill,
          });
        }
        Err(_) => {
          exp_failed += 1;
        }
      }
    } else if op < 7 {
      // Resize (grow, grow_zeroed, or shrink) using an independent fitting old.size()!
      let idx = (rng.next() % live.len() as u64) as usize;
      let slot = &mut live[idx];
      let fitting_old_size =
        slot.req_size + ((rng.next() as usize) % (slot.returned_len - slot.req_size + 1));
      let old_layout = Layout::from_size_align(fitting_old_size, slot.align).unwrap();
      let new_align = aligns[(rng.next() % aligns.len() as u64) as usize];
      let is_shrink = rng.next().is_multiple_of(3) && fitting_old_size > 1;
      let new_size = if is_shrink {
        1 + (rng.next() as usize) % fitting_old_size
      } else {
        fitting_old_size + (rng.next() as usize) % 2048
      };
      let new_layout = Layout::from_size_align(new_size, new_align).unwrap();
      let grow_zeroed = !is_shrink && (rng.next() & 1) == 0;

      // SAFETY: slot is live and old_layout fits [req_size..=returned_len] with matching align.
      let res = unsafe {
        if is_shrink {
          arena.shrink(slot.ptr, old_layout, new_layout)
        } else if grow_zeroed {
          arena.grow_zeroed(slot.ptr, old_layout, new_layout)
        } else {
          arena.grow(slot.ptr, old_layout, new_layout)
        }
      };
      match res {
        Ok(blk) => {
          assert!(blk.len() >= new_size);
          assert!(blk.cast::<u8>().addr().get().is_multiple_of(new_align));
          let preserved = fitting_old_size.min(new_size);
          let next_fill = ((step & 0xFE) as u8).wrapping_add(1);
          // SAFETY: blk preserves 0..preserved and grow_zeroed zeroes fitting_old_size..blk.len().
          unsafe {
            let bytes = core::slice::from_raw_parts(blk.cast::<u8>().as_ptr(), blk.len());
            assert!(bytes[..preserved].iter().all(|&b| b == slot.fill));
            if grow_zeroed {
              assert!(bytes[fitting_old_size..].iter().all(|&b| b == 0));
            }
            blk.cast::<u8>().as_ptr().write_bytes(next_fill, blk.len());
          }
          exp_live_bytes = exp_live_bytes - slot.returned_len + blk.len();
          exp_peak_bytes = exp_peak_bytes.max(exp_live_bytes);
          exp_reallocs += 1;
          slot.ptr = blk.cast();
          slot.req_size = new_size;
          slot.align = new_align;
          slot.returned_len = blk.len();
          slot.fill = next_fill;
        }
        Err(_) => {
          // Whole-block failure survival: ENTIRE 0..returned_len must remain intact!
          // SAFETY: failed resize leaves entire previous allocation unchanged.
          unsafe {
            let bytes = core::slice::from_raw_parts(slot.ptr.as_ptr(), slot.returned_len);
            assert!(bytes.iter().all(|&b| b == slot.fill));
          }
          exp_failed += 1;
        }
      }
    } else {
      // Deallocate (or shrink to 0) with independent fitting old.size().
      let idx = (rng.next() % live.len() as u64) as usize;
      let slot = live.swap_remove(idx);
      let fitting_old_size =
        slot.req_size + ((rng.next() as usize) % (slot.returned_len - slot.req_size + 1));
      let old_layout = Layout::from_size_align(fitting_old_size, slot.align).unwrap();
      // SAFETY: slot is live and intact over 0..returned_len.
      unsafe {
        let bytes = core::slice::from_raw_parts(slot.ptr.as_ptr(), slot.returned_len);
        assert!(bytes.iter().all(|&b| b == slot.fill));
        if (rng.next() & 3) == 0 {
          let z0 = Layout::from_size_align(0, 8).unwrap();
          assert_eq!(arena.shrink(slot.ptr, old_layout, z0).unwrap().len(), 0);
        } else {
          arena.deallocate(slot.ptr, old_layout);
        }
      }
      exp_live_bytes -= slot.returned_len;
      exp_deallocs += 1;
    }

    let st = arena.stats().unwrap();
    assert_eq!(st.region_live_allocs(), live.len());
    if let Some(m) = st.metrics() {
      assert_eq!(m.live_returned_bytes(), exp_live_bytes);
      assert_eq!(m.peak_live_returned_bytes(), exp_peak_bytes);
      assert_eq!(m.alloc_count(), exp_allocs);
      assert_eq!(m.dealloc_count(), exp_deallocs);
      assert_eq!(m.realloc_count(), exp_reallocs);
      assert_eq!(m.failed_alloc_count(), exp_failed);
      assert_eq!(m.tail_lifo_hits(), 0);
    }
  }

  for slot in live.drain(..) {
    let old_layout = Layout::from_size_align(slot.req_size, slot.align).unwrap();
    // SAFETY: slot is still live.
    unsafe { arena.deallocate(slot.ptr, old_layout) };
  }
  let st = arena.stats().unwrap();
  assert_eq!(st.region_live_allocs(), 0);
  if let Some(m) = st.metrics() {
    assert_eq!(m.live_returned_bytes(), 0);
  }
}

#[test]
fn c6_shadow_model_differential_fuzz() {
  #[cfg(miri)]
  let steps = 120;
  #[cfg(not(miri))]
  let steps = 1_500;
  run_shadow_fuzz::<DetailedMetrics>(0x5241_5245_4E41_715F, steps, true);
  run_shadow_fuzz::<NoMetrics>(0x5241_5245_4E41_7160, steps, false);
}

#[cfg(all(feature = "std", not(target_family = "wasm"), not(miri)))]
#[test]
fn c5_tlsf_mmap_prefault_and_hugepage_fallback() {
  use rarena_allocator::mem::{HugePageFallback, HugePagePolicy, PreFault};

  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(512 * 1024)
      .with_prefault(PreFault::Bytes(usize::MAX)),
  );
  let arena =
    LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(opts).expect("mmap tlsf");
  let l = Layout::from_size_align(128, 64).unwrap();
  let p = arena.allocate_zeroed(l).unwrap();
  assert!(p.cast::<u8>().addr().get().is_multiple_of(64));
  // SAFETY: p is live and zeroed.
  unsafe {
    assert!(
      core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), p.len())
        .iter()
        .all(|&b| b == 0)
    );
    arena.deallocate(p.cast(), l);
  }
  assert_eq!(
    arena
      .purge(PurgeMode::ReleasePhysical)
      .unwrap()
      .scanned_free_bytes(),
    0
  );

  let hp_opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(256 * 1024)
      .with_huge_pages(HugePagePolicy::Explicit1GiB)
      .with_huge_page_fallback(HugePageFallback::Regular),
  );
  let hp_arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(hp_opts)
    .expect("hugepage fallback regular");
  let diag = hp_arena.take_diagnostics().unwrap();
  if hp_arena.stats().unwrap().pool().usable_window_bytes() < (1 << 30) {
    assert_eq!(diag.hugepage_fallback_events(), 1);
  }
}

// =============================================================================
// Miri Job B (strict provenance, multi-seed) ExternalSlice tests.
// =============================================================================

#[test]
fn external_slice_tlsf_base_residues_16_32_48_mod_64() {
  let mut raw = vec![MaybeUninit::<u8>::new(0xAA); 16 * 1024 + 128];
  let base_addr = raw.as_ptr().addr();
  let pad_to_64 = (64 - (base_addr & 63)) & 63;

  for &residue in &[0usize, 16, 32, 48] {
    let slice = &mut raw[pad_to_64 + residue..pad_to_64 + residue + 12 * 1024];
    assert_eq!(slice.as_ptr().addr() % 64, residue);
    let req_cap = slice.len();
    let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_from_slice(
      slice,
      Options::new(),
    )
    .expect("residue slice init");

    let st = arena.stats().unwrap();
    let pool = st.pool();
    assert_eq!(pool.requested_capacity(), req_cap);
    assert_eq!(pool.raw_reserved_bytes(), req_cap);
    assert_eq!(pool.committed_bytes(), pool.usable_window_bytes());
    assert_eq!(pool.metadata_reserved_bytes(), 0);
    assert_eq!(pool.user_data_bytes(), pool.usable_window_bytes());

    let first = arena.allocate(Layout::new::<u8>()).unwrap();
    let effective_usable_base = first.cast::<u8>().addr().get() - DefaultTlsfProfile::MIN_ALIGN;
    assert_eq!(effective_usable_base % 64, residue);

    let mut live = vec![(first, Layout::new::<u8>())];
    for &align in &[16usize, 32, 64, 128, 256, 512, 1024] {
      let l = Layout::from_size_align(73, align).unwrap();
      let blk = arena.allocate_zeroed(l).expect("aligned alloc");
      assert!(blk.cast::<u8>().addr().get().is_multiple_of(align));
      // SAFETY: blk is live and zeroed over its full returned length.
      unsafe {
        assert!(
          core::slice::from_raw_parts(blk.cast::<u8>().as_ptr(), blk.len())
            .iter()
            .all(|&b| b == 0)
        );
        blk.cast::<u8>().as_ptr().write_bytes(0x5C, 73);
      }
      let grown_l = Layout::from_size_align(192, align.min(256)).unwrap();
      // SAFETY: blk is live with l and grown_l >= l.
      let grown = unsafe { arena.grow_zeroed(blk.cast(), l, grown_l) }.expect("grow");
      assert!(
        grown
          .cast::<u8>()
          .addr()
          .get()
          .is_multiple_of(grown_l.align())
      );
      // SAFETY: grown preserves 0..73 and zeroes 73..returned_len.
      unsafe {
        let s = core::slice::from_raw_parts(grown.cast::<u8>().as_ptr(), grown.len());
        assert!(s[..73].iter().all(|&b| b == 0x5C));
        assert!(s[73..].iter().all(|&b| b == 0));
      }
      let shrunk_l = Layout::from_size_align(40, 16).unwrap();
      // SAFETY: grown is live with grown_l.
      let shrunk = unsafe { arena.shrink(grown.cast(), grown_l, shrunk_l) }.expect("shrink");
      live.push((shrunk, shrunk_l));
    }
    for (blk, layout) in live {
      // SAFETY: blk is live with layout.
      unsafe { arena.deallocate(blk.cast(), layout) };
    }
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }
}

#[test]
fn external_slice_tlsf_forgotten_alloc_reclaim() {
  let mut raw = vec![MaybeUninit::<u8>::new(0xBB); 8192 + 17];
  let slice = &mut raw[17..];
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
    slice,
    Options::new(),
  )
  .expect("unaligned slice");
  let l = Layout::from_size_align(128, 32).unwrap();
  let p = arena.allocate(l).unwrap();
  // SAFETY: p is live over 0..128.
  unsafe { p.cast::<u8>().as_ptr().write_bytes(0x42, 128) };
  let _ = p;
  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let boxed = Box::new_in(MaybeUninit::<u8>::new(0x42), &arena);
    core::mem::forget(boxed);
  }
  drop(arena);
  assert_eq!(raw.len(), 8192 + 17);
}

#[cfg(feature = "serde")]
#[test]
fn c9_tlsf_serde_bounds() {
  use rarena_allocator::mem::TlsfStats;
  fn assert_ser<T: serde::Serialize>() {}
  fn assert_ser_de<T: serde::Serialize + for<'de> serde::Deserialize<'de>>() {}

  assert_ser_de::<TlsfOptions>();
  assert_ser_de::<Options>();
  assert_ser::<TlsfStats>();
}

#[cfg(feature = "serde")]
#[test]
fn c9_options_serde_defaults_missing_tlsf_for_epoch_only_payloads() {
  use rarena_allocator::mem::{EpochOptions, HugePageFallback, HugePagePolicy, PreFault};
  use serde::de::{
    self, Deserialize, Deserializer, MapAccess, Visitor,
    value::{Error as ValueError, StrDeserializer},
  };

  #[derive(Clone, Copy)]
  enum Val {
    Bool(bool),
    Usize(usize),
    Str(&'static str),
    None,
    Map(&'static [(&'static str, Val)]),
  }

  struct MapAcc {
    entries: &'static [(&'static str, Val)],
    next_val: Option<Val>,
  }

  impl<'de> MapAccess<'de> for MapAcc {
    type Error = ValueError;

    fn next_key_seed<K: de::DeserializeSeed<'de>>(
      &mut self,
      seed: K,
    ) -> Result<Option<K::Value>, Self::Error> {
      let Some(((k, v), rest)) = self.entries.split_first() else {
        return Ok(None);
      };
      self.entries = rest;
      self.next_val = Some(*v);
      seed
        .deserialize(StrDeserializer::<ValueError>::new(k))
        .map(Some)
    }

    fn next_value_seed<V: de::DeserializeSeed<'de>>(
      &mut self,
      seed: V,
    ) -> Result<V::Value, Self::Error> {
      let v = self.next_val.take().expect("value follows key");
      seed.deserialize(v)
    }
  }

  impl<'de> Deserializer<'de> for Val {
    type Error = ValueError;

    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
      match self {
        Self::Bool(b) => visitor.visit_bool(b),
        Self::Usize(u) => visitor.visit_u64(u as u64),
        Self::Str(s) => visitor.visit_str(s),
        Self::None => visitor.visit_none(),
        Self::Map(entries) => visitor.visit_map(MapAcc {
          entries,
          next_val: None,
        }),
      }
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
      match self {
        Self::None => visitor.visit_none(),
        other => visitor.visit_some(other),
      }
    }

    fn deserialize_enum<V: Visitor<'de>>(
      self,
      name: &'static str,
      variants: &'static [&'static str],
      visitor: V,
    ) -> Result<V::Value, Self::Error> {
      match self {
        Self::Str(s) => {
          StrDeserializer::<ValueError>::new(s).deserialize_enum(name, variants, visitor)
        }
        other => other.deserialize_any(visitor),
      }
    }

    serde::forward_to_deserialize_any! {
      bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
      bytes byte_buf unit unit_struct newtype_struct seq tuple
      tuple_struct map struct identifier ignored_any
    }
  }

  const LEGACY_MEM: &[(&str, Val)] = &[
    ("virtual_capacity", Val::Usize(2 * 1024 * 1024)),
    ("backing", Val::Str("AlignedHeap")),
    ("prefault", Val::Str("None")),
    ("mlock", Val::Bool(false)),
    ("huge_pages", Val::Str("None")),
    ("huge_page_fallback", Val::Str("Regular")),
    ("zero_on_free", Val::Bool(true)),
  ];
  const LEGACY_EPOCH: &[(&str, Val)] = &[
    ("chunk_size", Val::Usize(256 * 1024)),
    ("initial_chunks", Val::Usize(2)),
    ("max_chunks", Val::None),
    ("release_excess_chunks", Val::Bool(false)),
  ];
  const LEGACY_OPTS: &[(&str, Val)] = &[
    ("memory", Val::Map(LEGACY_MEM)),
    ("epoch", Val::Map(LEGACY_EPOCH)),
  ];

  let decoded = Options::deserialize(Val::Map(LEGACY_OPTS))
    .expect("epoch-only Options payload must deserialize with default TlsfOptions");
  assert_eq!(
    decoded.memory(),
    MemoryOptions::new()
      .with_virtual_capacity(2 * 1024 * 1024)
      .with_backing(rarena_allocator::mem::BackingKind::AlignedHeap)
      .with_prefault(PreFault::None)
      .with_mlock(false)
      .with_huge_pages(HugePagePolicy::None)
      .with_huge_page_fallback(HugePageFallback::Regular)
      .with_zero_on_free(true)
  );
  assert_eq!(
    decoded.epoch(),
    EpochOptions::new()
      .with_chunk_size(256 * 1024)
      .with_initial_chunks(2)
      .with_max_chunks(None)
      .with_release_excess_chunks(false)
  );
  assert_eq!(decoded.tlsf(), TlsfOptions::default());
}

#[cfg(feature = "std")]
#[test]
fn c10_w4_op_counter_scaling() {
  let mut expected_tlsf_ops = None;
  for granules in [1u32, 4, 16, 64, 256] {
    let (tlsf_ops, map_writes) = rarena_allocator::mem::measure_tlsf_vs_pagemap_ops(granules);
    assert!(tlsf_ops > 0);
    assert_eq!(*expected_tlsf_ops.get_or_insert(tlsf_ops), tlsf_ops);
    assert_eq!(map_writes, 2 * granules as usize);
  }
}

#[cfg(any(feature = "std", feature = "alloc"))]
#[test]
fn c11_long_running_pool_reclamation_and_purge_idempotency() {
  let capacity = if cfg!(miri) { 128 * 1024 } else { 1024 * 1024 };
  let waves: usize = if cfg!(miri) { 6 } else { 48 };
  let burst: usize = if cfg!(miri) { 20 } else { 160 };

  #[cfg(all(
    feature = "std",
    not(miri),
    not(target_family = "wasm"),
    any(unix, windows)
  ))]
  let backing = BackingKind::AnonymousMmap;
  #[cfg(not(all(
    feature = "std",
    not(miri),
    not(target_family = "wasm"),
    any(unix, windows)
  )))]
  let backing = BackingKind::AlignedHeap;

  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(backing)
      .with_virtual_capacity(capacity),
  );
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_new(opts)
    .expect("preallocated TLSF arena");

  let init_stats = arena.stats().expect("initial stats");
  let init_tlsf = init_stats.tlsf().expect("tlsf stats");
  let init_committed = init_stats.pool().committed_bytes();
  assert_eq!(init_tlsf.free_blocks(), 1);
  let init_free_bytes = init_tlsf.largest_free_block_bytes();
  assert_eq!(init_tlsf.free_bytes(), init_free_bytes);

  let mut rng = SplitMix64(0x0C11_5EED_CAFE_BABE);
  let mut prev_anchors: Vec<(NonNull<u8>, Layout, u8)> = Vec::new();
  let mut curr_anchors: Vec<(NonNull<u8>, Layout, u8)> = Vec::new();
  let mut warmup_peak_live = 0usize;

  for wave in 0..waves {
    let mut wave_live: Vec<(NonNull<u8>, Layout, u8)> = Vec::with_capacity(burst);
    for i in 0..burst {
      let sz = 24 + (rng.next() as usize % if cfg!(miri) { 512 } else { 2048 });
      let align = match i % 5 {
        0 => 8,
        1 => 16,
        2 => 64,
        3 => 256,
        _ => 512,
      };
      let l = Layout::from_size_align(sz, align).unwrap();
      let pat = ((wave + i) & 0xFF) as u8;
      let blk = arena.allocate(l).expect("wave alloc");
      assert!(blk.cast::<u8>().addr().get().is_multiple_of(align));
      // SAFETY: blk is exclusively owned over 0..blk.len() >= sz.
      unsafe {
        blk.cast::<u8>().as_ptr().write_bytes(pat, sz);
      }

      // Exercise in-place and relocating grow/shrink inside the wave.
      let (ptr, layout) = if i.is_multiple_of(4) {
        let grow_l = Layout::from_size_align(sz + 128, align.max(64)).unwrap();
        // SAFETY: blk is live with l and grow_l.size() >= l.size().
        let grown = unsafe { arena.grow_zeroed(blk.cast(), l, grow_l) }.expect("wave grow");
        // SAFETY: preserved prefix matches pat and new suffix is zeroed.
        unsafe {
          let s = core::slice::from_raw_parts(grown.cast::<u8>().as_ptr(), grown.len());
          assert!(s[..sz].iter().all(|&b| b == pat));
          assert!(s[sz..].iter().all(|&b| b == 0));
        }
        let shrink_l = Layout::from_size_align(sz / 2 + 8, align.min(64)).unwrap();
        // SAFETY: grown is live with grow_l and shrink_l.size() <= grow_l.size().
        let shrunk = unsafe { arena.shrink(grown.cast(), grow_l, shrink_l) }.expect("wave shrink");
        (shrunk.cast(), shrink_l)
      } else {
        (blk.cast(), l)
      };

      if i < 4 {
        curr_anchors.push((ptr, layout, pat));
      } else {
        wave_live.push((ptr, layout, pat));
      }
    }

    // Release anchors from two waves ago so live footprints overlap across waves.
    for (ptr, layout, pat) in prev_anchors.drain(..) {
      // SAFETY: ptr is live with layout and initialized to pat.
      unsafe {
        let s = core::slice::from_raw_parts(ptr.as_ptr(), layout.size());
        assert!(s.iter().all(|&b| b == pat));
        arena.deallocate(ptr, layout);
      }
    }

    // Drain current wave in interleaved order to stress both backward and forward coalescing.
    let mut drain_idx = 0usize;
    while !wave_live.is_empty() {
      let take = if drain_idx.is_multiple_of(2) {
        0
      } else {
        wave_live.len() - 1
      };
      let (ptr, layout, pat) = wave_live.swap_remove(take);
      // SAFETY: ptr is live with layout and initialized to pat.
      unsafe {
        let s = core::slice::from_raw_parts(ptr.as_ptr(), layout.size());
        assert!(s.iter().all(|&b| b == pat));
        arena.deallocate(ptr, layout);
      }
      drain_idx += 1;
    }

    let st = arena.stats().expect("wave stats");
    let metrics = st.metrics().expect("detailed metrics");
    assert_eq!(st.pool().committed_bytes(), init_committed);
    assert_eq!(st.fallback_live_allocs(), 0);
    assert_eq!(st.region_live_allocs(), curr_anchors.len());
    if wave < 3 {
      warmup_peak_live = warmup_peak_live.max(metrics.live_returned_bytes());
    } else {
      // Steady-state anchor footprint remains tightly bounded (no monotonic leak/creep).
      assert!(
        metrics.live_returned_bytes() <= warmup_peak_live.saturating_mul(2).max(16 * 1024),
        "steady-state live bytes crept upward at wave {wave}: {} vs warmup {warmup_peak_live}",
        metrics.live_returned_bytes()
      );
    }

    core::mem::swap(&mut prev_anchors, &mut curr_anchors);

    // Mid-run full drain check proves temporary anchor overlap never wedges the pool.
    if wave == waves / 2 {
      for (ptr, layout, pat) in prev_anchors.drain(..) {
        // SAFETY: ptr is live with layout.
        unsafe {
          let s = core::slice::from_raw_parts(ptr.as_ptr(), layout.size());
          assert!(s.iter().all(|&b| b == pat));
          arena.deallocate(ptr, layout);
        }
      }
      let mid = arena.stats().expect("mid stats");
      let mid_tlsf = mid.tlsf().expect("mid tlsf");
      assert_eq!(mid.region_live_allocs(), 0);
      assert_eq!(mid.metrics().unwrap().live_returned_bytes(), 0);
      assert_eq!(mid_tlsf.free_blocks(), 1);
      assert_eq!(mid_tlsf.free_bytes(), init_free_bytes);
      assert_eq!(mid_tlsf.largest_free_block_bytes(), init_free_bytes);
    }
  }

  // Final drain: every live handle drops and all freed blocks coalesce into one clean span.
  for (ptr, layout, pat) in prev_anchors.drain(..).chain(curr_anchors.drain(..)) {
    // SAFETY: ptr is live with layout.
    unsafe {
      let s = core::slice::from_raw_parts(ptr.as_ptr(), layout.size());
      assert!(s.iter().all(|&b| b == pat));
      arena.deallocate(ptr, layout);
    }
  }

  let drained = arena.stats().expect("drained stats");
  let drained_tlsf = drained.tlsf().expect("drained tlsf");
  let drained_metrics = drained.metrics().expect("drained metrics");
  assert_eq!(drained.region_live_allocs(), 0);
  assert_eq!(drained.fallback_live_allocs(), 0);
  assert_eq!(drained_metrics.live_returned_bytes(), 0);
  assert_eq!(drained_tlsf.free_blocks(), 1);
  assert_eq!(drained_tlsf.free_bytes(), init_free_bytes);
  assert_eq!(drained_tlsf.largest_free_block_bytes(), init_free_bytes);

  // Explicit purge calls are safe, idempotent, and preserve full-capacity reuse.
  for mode in [PurgeMode::ToPool, PurgeMode::ReleasePhysical] {
    let r1 = arena.purge(mode).expect("purge 1");
    let r2 = arena.purge(mode).expect("purge 2");
    assert_eq!(r1.returned_to_pool_bytes(), 0);
    assert_eq!(r2.returned_to_pool_bytes(), 0);
    assert_eq!(r1.failed_bytes(), 0);
    assert_eq!(r2.failed_bytes(), 0);
  }
  assert_eq!(
    arena.stats().expect("post-purge stats").tlsf(),
    Some(init_tlsf)
  );

  // Near-full-capacity single allocation succeeds after full churn + purge.
  let full_layout = Layout::from_size_align(
    init_free_bytes - size_of::<usize>(),
    DefaultTlsfProfile::MIN_ALIGN,
  )
  .unwrap();
  let full = arena
    .allocate(full_layout)
    .expect("near-full-capacity allocation must succeed after churn and purge");
  assert_eq!(full.len(), full_layout.size());
  // SAFETY: full is live over 0..full.len().
  unsafe {
    full.cast::<u8>().as_ptr().write(0xA5);
    full
      .cast::<u8>()
      .byte_add(full.len() - 1)
      .as_ptr()
      .write(0x5A);
    assert_eq!(full.cast::<u8>().as_ptr().read(), 0xA5);
    assert_eq!(
      full.cast::<u8>().byte_add(full.len() - 1).as_ptr().read(),
      0x5A
    );
    arena.deallocate(full.cast(), full_layout);
  }
  let final_stats = arena.stats().expect("final stats");
  assert_eq!(final_stats.region_live_allocs(), 0);
  assert_eq!(final_stats.metrics().unwrap().live_returned_bytes(), 0);
  assert_eq!(final_stats.tlsf(), Some(init_tlsf));
}

#[test]
fn tlsf_options_and_stats_const_accessors_builders_and_setters() {
  const fn build_opts() -> Options {
    let mut tlsf = TlsfOptions::new()
      .with_span_size(2 * 1024 * 1024)
      .with_huge_direct_threshold(512 * 1024)
      .with_split_threshold(64)
      .with_in_place_grow(false)
      .with_empty_span_cache_limit(4);
    tlsf
      .set_span_size(8 * 1024 * 1024)
      .set_huge_direct_threshold(2 * 1024 * 1024)
      .set_split_threshold(128)
      .set_in_place_grow(true)
      .set_empty_span_cache_limit(3);

    let mut opts = Options::new().with_tlsf(tlsf);
    opts.set_tlsf(tlsf.with_empty_span_cache_limit(5));
    opts
  }

  const BUILT: Options = build_opts();
  const _: () = {
    assert!(BUILT.tlsf().span_size() == 8 * 1024 * 1024);
    assert!(BUILT.tlsf().huge_direct_threshold() == 2 * 1024 * 1024);
    assert!(BUILT.tlsf().split_threshold() == 128);
    assert!(BUILT.tlsf().in_place_grow());
    assert!(BUILT.tlsf().empty_span_cache_limit() == 5);
  };

  let opts = core::hint::black_box(BUILT);
  assert_eq!(opts.tlsf().span_size(), 8 * 1024 * 1024);
  assert_eq!(opts.tlsf().huge_direct_threshold(), 2 * 1024 * 1024);
  assert_eq!(opts.tlsf().split_threshold(), 128);
  assert!(opts.tlsf().in_place_grow());
  assert_eq!(opts.tlsf().empty_span_cache_limit(), 5);

  let mut backing = AlignedBacking::new(4096, 0);
  let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
    backing.as_mut_slice(),
    Options::new(),
  )
  .expect("init");
  let st = arena.stats().unwrap();
  let t = st.tlsf().expect("tlsf stats");
  assert_eq!(t.free_blocks(), 1);
  assert!(t.free_bytes() > 0);
  assert_eq!(t.largest_free_block_bytes(), t.free_bytes());
  assert_eq!(t.active_spans(), 1);
  assert_eq!(t.empty_cached_spans(), 0);
  assert_eq!(t.empty_span_cache_limit(), 0);

  #[cfg(all(feature = "std", not(target_family = "wasm")))]
  {
    use rarena_allocator::mem::HugePagePolicy;
    for bad_shift in [0u8, 11, (usize::BITS as u8) - 1, 64] {
      let bad_opts = Options::new().with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AnonymousMmap)
          .with_virtual_capacity(64 * 1024)
          .with_huge_pages(HugePagePolicy::ExplicitShift(bad_shift)),
      );
      assert_eq!(
        bad_opts.validate_tlsf_standalone::<DefaultTlsfProfile>(),
        Err(InitError::InvalidOptions)
      );
    }
  }
}

#[cfg(all(feature = "std", rarena_asan_poison, not(miri)))]
#[test]
fn c6_asan_uaf_and_redzone_overrun_negative_controls() {
  if let Ok(mode) = std::env::var("RARENA_ASAN_NEG_CONTROL") {
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(4096),
    );
    let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(opts)
      .expect("asan arena");
    let l = Layout::from_size_align(32, 8).unwrap();
    match mode.as_str() {
      "uaf" => {
        let blk = arena.allocate(l).expect("alloc");
        // SAFETY: blk is live over 0..32.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x11, 32);
          arena.deallocate(blk.cast(), l);
          // Intentional negative control: reading freed payload must trigger ASan use-after-poison.
          let _ = core::hint::black_box(blk.cast::<u8>().as_ptr().read_volatile());
        }
      }
      "overrun" => {
        let first = arena.allocate(l).expect("alloc first");
        let _second = arena.allocate(l).expect("alloc second");
        // SAFETY: Intentional negative control: writing 1 byte past first.len() hits the
        // poisoned header redzone of the adjacent block and must trigger ASan use-after-poison.
        unsafe {
          first
            .cast::<u8>()
            .byte_add(first.len())
            .as_ptr()
            .write_volatile(0xFF);
        }
      }
      other => panic!("unknown negative control mode: {other}"),
    }
    panic!("ASan negative control ({mode}) unexpectedly survived without ASan abort!");
  }

  let exe = std::env::current_exe().expect("current_exe");
  for mode in ["uaf", "overrun"] {
    let out = std::process::Command::new(&exe)
      .args([
        "--exact",
        "c6_asan_uaf_and_redzone_overrun_negative_controls",
        "--nocapture",
      ])
      .env("RARENA_ASAN_NEG_CONTROL", mode)
      .env(
        "ASAN_OPTIONS",
        "detect_odr_violation=0:detect_leaks=0:abort_on_error=0:exitcode=77",
      )
      .output()
      .expect("spawn ASan negative control child");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
      !out.status.success(),
      "ASan negative control ({mode}) must fail; stdout={}",
      String::from_utf8_lossy(&out.stdout)
    );
    assert!(
      stderr.contains("AddressSanitizer") && stderr.contains("use-after-poison"),
      "ASan negative control ({mode}) stderr missing expected ASan report:\n{stderr}"
    );
  }
}
