#![cfg(feature = "mem")]

use core::{
  alloc::{Allocator, Layout},
  mem::{MaybeUninit, size_of},
  ptr::NonNull,
};

use rarena_allocator::mem::{
  BitmapTracker, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics, EpochOptions,
  FreeTracker, IntrusiveFreelist, LocalHybridArena, LocalSlabEpochArena, LocalSlabTlsfArena,
  LocalTlsfEpochArena, MemoryOptions, MetricsPolicy, MetricsSnapshot, NoMetrics, Options,
  PurgeMode, ResetError, ReturnError, SizeClassTable, SlabOptions, TlsfOptions,
};

#[cfg(any(feature = "std", feature = "alloc"))]
use rarena_allocator::mem::{BackingKind, FallbackGlobal};

#[repr(C, align(4096))]
struct Aligned4K([MaybeUninit<u8>; 4096]);

struct AlignedBacking {
  pages: Vec<Aligned4K>,
}

impl AlignedBacking {
  fn new(bytes: usize, fill: u8) -> Self {
    let count = bytes.div_ceil(4096);
    let mut pages = Vec::with_capacity(count);
    for _ in 0..count {
      pages.push(Aligned4K([MaybeUninit::new(fill); 4096]));
    }
    Self { pages }
  }

  fn as_mut_slice(&mut self) -> &mut [MaybeUninit<u8>] {
    let len = self.pages.len() * 4096;
    // SAFETY: Aligned4K is #[repr(C, align(4096))] wrapping contiguous [MaybeUninit<u8>; 4096].
    unsafe {
      core::slice::from_raw_parts_mut(self.pages.as_mut_ptr().cast::<MaybeUninit<u8>>(), len)
    }
  }
}

struct Small4KClasses;
impl SizeClassTable for Small4KClasses {
  const SLOTS: &'static [usize] = &[8, 16, 32, 64, 128, 256, 512, 1024, 2048];
}

fn composite_4k_opts(zero_on_free: bool) -> Options {
  Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(zero_on_free))
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1),
    )
    .with_slab(SlabOptions::new().with_empty_page_cache_limit(2))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(8192)
        .with_empty_span_cache_limit(2),
    )
}

fn exercise_allocator_contract<A: Allocator>(alloc: &A, small: usize, medium: usize, large: usize) {
  let z0 = Layout::from_size_align(0, 1).unwrap();
  let z16 = Layout::from_size_align(0, 16).unwrap();
  let ls = Layout::from_size_align(small, 8).unwrap();
  let lm = Layout::from_size_align(medium, 16).unwrap();
  let ll = Layout::from_size_align(large, 64).unwrap();

  // Pure ZST operations succeed without backing consumption.
  let p0 = alloc.allocate(z0).unwrap();
  assert_eq!(p0.len(), 0);
  let p0z = alloc.allocate_zeroed(z16).unwrap();
  assert_eq!(p0z.len(), 0);
  assert!(p0z.cast::<u8>().addr().get().is_multiple_of(16));
  // SAFETY: Both layouts have zero size.
  unsafe {
    let g0 = alloc.grow(p0.cast(), z0, z16).unwrap();
    assert_eq!(g0.len(), 0);
    let gz0 = alloc.grow_zeroed(g0.cast(), z16, z16).unwrap();
    assert_eq!(gz0.len(), 0);
    let s0 = alloc.shrink(gz0.cast(), z16, z0).unwrap();
    assert_eq!(s0.len(), 0);
    alloc.deallocate(s0.cast(), z0);
  }

  // Mixed grow(0 -> N) and grow_zeroed(0 -> N).
  // SAFETY: z0 has zero size and ls has nonzero size.
  let p = unsafe { alloc.grow(z0.dangling_ptr(), z0, ls) }.unwrap();
  assert!(p.len() >= ls.size());
  // SAFETY: p is live over 0..ls.size().
  unsafe { p.cast::<u8>().as_ptr().write_bytes(0x3C, ls.size()) };

  // SAFETY: p is live with ls; grow_zeroed preserves 0..ls.size() and zeroes ls.size()..len.
  let p = unsafe { alloc.grow_zeroed(p.cast(), ls, lm) }.unwrap();
  assert!(p.len() >= lm.size());
  assert!(p.cast::<u8>().addr().get().is_multiple_of(lm.align()));
  // SAFETY: p is live over 0..p.len() with prefix 0..ls.size() preserved and suffix zeroed.
  unsafe {
    let s = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), p.len());
    assert!(s[..ls.size()].iter().all(|&b| b == 0x3C));
    assert!(s[ls.size()..].iter().all(|&b| b == 0));
  }

  // Grow across tier boundary to large layout, then shrink back, then shrink(N -> 0).
  // SAFETY: p is live with lm.
  let p = unsafe { alloc.grow_zeroed(p.cast(), lm, ll) }.unwrap();
  assert!(p.len() >= ll.size());
  assert!(p.cast::<u8>().addr().get().is_multiple_of(ll.align()));
  // SAFETY: p is live over 0..p.len().
  unsafe {
    let s = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), p.len());
    assert!(s[..ls.size()].iter().all(|&b| b == 0x3C));
    assert!(s[lm.size()..].iter().all(|&b| b == 0));
  }

  // SAFETY: p is live with ll and ls.size() <= ll.size().
  let p = unsafe { alloc.shrink(p.cast(), ll, ls) }.unwrap();
  assert!(p.len() >= ls.size());
  // SAFETY: prefix 0..ls.size() survived shrink.
  unsafe {
    let s = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), ls.size());
    assert!(s.iter().all(|&b| b == 0x3C));
    let s0 = alloc.shrink(p.cast(), ls, z0).unwrap();
    assert_eq!(s0.len(), 0);
  }

  // Mixed grow_zeroed(0 -> N) produces zeroed bytes.
  // SAFETY: z0 has zero size and lm has nonzero size.
  let q = unsafe { alloc.grow_zeroed(z0.dangling_ptr(), z0, lm) }.unwrap();
  // SAFETY: q is exclusively owned and zeroed across 0..q.len().
  unsafe {
    assert!(
      core::slice::from_raw_parts(q.cast::<u8>().as_ptr(), q.len())
        .iter()
        .all(|&b| b == 0)
    );
    alloc.deallocate(q.cast(), lm);
  }
}

#[test]
fn composite_four_arenas_allocator_contract_matrix() {
  // Verify exact 0-byte NoMetrics overhead across all four composite arenas.
  assert_eq!(
    size_of::<
      LocalSlabTlsfArena<
        'static,
        DefaultSlabClasses,
        IntrusiveFreelist,
        DefaultTlsfProfile,
        16,
        13,
        ReturnError,
        DetailedMetrics,
      >,
    >()
      - size_of::<
        LocalSlabTlsfArena<
          'static,
          DefaultSlabClasses,
          IntrusiveFreelist,
          DefaultTlsfProfile,
          16,
          13,
          ReturnError,
          NoMetrics,
        >,
      >(),
    size_of::<MetricsSnapshot>()
  );
  assert_eq!(
    size_of::<
      LocalTlsfEpochArena<
        'static,
        DefaultTlsfProfile,
        16,
        true,
        true,
        ReturnError,
        DetailedMetrics,
      >,
    >()
      - size_of::<
        LocalTlsfEpochArena<'static, DefaultTlsfProfile, 16, true, true, ReturnError, NoMetrics>,
      >(),
    size_of::<MetricsSnapshot>()
  );
  assert_eq!(
    size_of::<
      LocalSlabEpochArena<
        'static,
        DefaultSlabClasses,
        IntrusiveFreelist,
        16,
        13,
        true,
        true,
        ReturnError,
        DetailedMetrics,
      >,
    >()
      - size_of::<
        LocalSlabEpochArena<
          'static,
          DefaultSlabClasses,
          IntrusiveFreelist,
          16,
          13,
          true,
          true,
          ReturnError,
          NoMetrics,
        >,
      >(),
    size_of::<MetricsSnapshot>()
  );
  assert_eq!(
    size_of::<
      LocalHybridArena<
        'static,
        DefaultSlabClasses,
        IntrusiveFreelist,
        DefaultTlsfProfile,
        16,
        13,
        true,
        true,
        ReturnError,
        DetailedMetrics,
      >,
    >()
      - size_of::<
        LocalHybridArena<
          'static,
          DefaultSlabClasses,
          IntrusiveFreelist,
          DefaultTlsfProfile,
          16,
          13,
          true,
          true,
          ReturnError,
          NoMetrics,
        >,
      >(),
    size_of::<MetricsSnapshot>()
  );

  fn run_matrix<T: FreeTracker, M: MetricsPolicy>(zero_on_free: bool) {
    let opts = composite_4k_opts(zero_on_free);

    let mut b1 = AlignedBacking::new(32 * 4096, 0xA5);
    let slab_tlsf = LocalSlabTlsfArena::<
      Small4KClasses,
      T,
      DefaultTlsfProfile,
      12,
      11,
      ReturnError,
      M,
    >::try_from_slice(b1.as_mut_slice(), opts)
    .unwrap();
    exercise_allocator_contract(&slab_tlsf, 64, 3000, 10_000);
    let st = slab_tlsf.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert!(st.slab().is_some() && st.tlsf().is_some() && st.epoch().is_none());

    let mut b2 = AlignedBacking::new(32 * 4096, 0xA5);
    let tlsf_epoch =
      LocalTlsfEpochArena::<DefaultTlsfProfile, 12, true, true, ReturnError, M>::try_from_slice(
        b2.as_mut_slice(),
        opts,
      )
      .unwrap();
    exercise_allocator_contract(&tlsf_epoch, 64, 3000, 10_000);
    exercise_allocator_contract(&tlsf_epoch.epoch(), 64, 3000, 10_000);
    let st = tlsf_epoch.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert!(st.slab().is_none() && st.tlsf().is_some() && st.epoch().is_some());

    let mut b3 = AlignedBacking::new(32 * 4096, 0xA5);
    let slab_epoch =
      LocalSlabEpochArena::<Small4KClasses, T, 12, 11, true, true, ReturnError, M>::try_from_slice(
        b3.as_mut_slice(),
        opts,
      )
      .unwrap();
    exercise_allocator_contract(&slab_epoch, 32, 256, 1024);
    exercise_allocator_contract(&slab_epoch.epoch(), 64, 3000, 10_000);
    let st = slab_epoch.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert!(st.slab().is_some() && st.tlsf().is_none() && st.epoch().is_some());

    let mut b4 = AlignedBacking::new(40 * 4096, 0xA5);
    let hybrid = LocalHybridArena::<
      Small4KClasses,
      T,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      M,
    >::try_from_slice(b4.as_mut_slice(), opts)
    .unwrap();
    exercise_allocator_contract(&hybrid, 64, 3000, 10_000);
    exercise_allocator_contract(&hybrid.epoch(), 64, 3000, 10_000);
    let st = hybrid.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert!(st.slab().is_some() && st.tlsf().is_some() && st.epoch().is_some());
    if let Some(m) = st.metrics() {
      assert_eq!(m.live_returned_bytes(), 0);
      assert!(m.peak_live_returned_bytes() >= 12_288);
    }
  }

  for zof in [false, true] {
    run_matrix::<IntrusiveFreelist, NoMetrics>(zof);
    run_matrix::<IntrusiveFreelist, DetailedMetrics>(zof);
    run_matrix::<BitmapTracker, DetailedMetrics>(zof);
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let opts = composite_4k_opts(true).with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 4096)
        .with_zero_on_free(true),
    );
    let hybrid = LocalHybridArena::<
      Small4KClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      FallbackGlobal,
      DetailedMetrics,
    >::try_new(opts)
    .unwrap();
    // Oversized request exceeding remaining pool falls back to Global cleanly.
    let huge_fb = Layout::from_size_align(128 * 1024, 64).unwrap();
    let p = hybrid.allocate_zeroed(huge_fb).unwrap();
    // SAFETY: p is zeroed over 0..p.len().
    unsafe {
      assert!(
        core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), p.len())
          .iter()
          .all(|&b| b == 0)
      );
      hybrid.deallocate(p.cast(), huge_fb);
    }
    let st = hybrid.stats().unwrap();
    assert_eq!(st.total_live_allocs(), 0);
    assert_eq!(st.metrics().unwrap().fallback_alloc_count(), 1);
    assert_eq!(st.metrics().unwrap().fallback_dealloc_count(), 1);
    assert_eq!(hybrid.take_diagnostics().unwrap().fallback_events(), 1);
  }
}

#[test]
fn hugespan_four_path_nonzero_start_and_rollback() {
  fn verify_four_paths<A: Allocator>(
    arena: &A,
    get_stats: impl Fn(&A) -> rarena_allocator::mem::ArenaStats,
    get_diag: impl Fn(&A) -> rarena_allocator::mem::DiagnosticsSnapshot,
    guard_layout: Layout,
  ) {
    // Occupy leading granules so the HugeSpan starts at nonzero granule index s >= 2.
    let g0 = arena.allocate(guard_layout).unwrap();
    let g1 = arena.allocate(guard_layout).unwrap();

    let l1 = Layout::from_size_align(4096, 4096).unwrap();
    let l1_part = Layout::from_size_align(3000, 4096).unwrap();
    let l2 = Layout::from_size_align(8192, 4096).unwrap();
    let l4 = Layout::from_size_align(16_384, 4096).unwrap();
    let l3 = Layout::from_size_align(12_288, 4096).unwrap();

    let h = arena.allocate(l1).unwrap();
    assert_eq!(h.len(), 4096);
    let base = h.cast::<u8>();
    // SAFETY: h is live over 0..4096.
    unsafe { base.as_ptr().write_bytes(0x5A, 4096) };

    // Path 1: same granule count (3000 -> 4096) zeroes 3000..4096 in place with 0 PageMap edits.
    // SAFETY: l1_part fits inside the 4096-byte live HugeSpan.
    let h1 = unsafe { arena.grow_zeroed(base, l1_part, l1) }.unwrap();
    assert_eq!(h1.cast::<u8>(), base);
    assert_eq!(h1.len(), 4096);
    // SAFETY: 0..3000 preserved and 3000..4096 zeroed.
    unsafe {
      let s = core::slice::from_raw_parts(base.as_ptr(), 4096);
      assert!(s[..3000].iter().all(|&b| b == 0x5A));
      assert!(s[3000..].iter().all(|&b| b == 0));
    }

    // Path 3: in-place grow 1 -> 2 granules at s >= 2 must return exact len == 8192 (rel_end - rel_start).
    // SAFETY: base is live with l1.
    let h2 = unsafe { arena.grow_zeroed(base, l1, l2) }.unwrap();
    assert_eq!(h2.cast::<u8>(), base);
    assert_eq!(h2.len(), 8192);
    // SAFETY: 0..3000 preserved and 4096..8192 zeroed.
    unsafe {
      let s = core::slice::from_raw_parts(base.as_ptr(), 8192);
      assert!(s[..3000].iter().all(|&b| b == 0x5A));
      assert!(s[3000..].iter().all(|&b| b == 0));
      base.byte_add(4096).as_ptr().write_bytes(0x7B, 4096);
    }

    // Path 3 again: 2 -> 4 granules, then Path 2 shrink 4 -> 3 granules with zero_on_free = true.
    // SAFETY: base is live with l2.
    let h4 = unsafe { arena.grow_zeroed(base, l2, l4) }.unwrap();
    assert_eq!(h4.cast::<u8>(), base);
    assert_eq!(h4.len(), 16_384);
    // SAFETY: Write marker into the 4th granule so Path 2 zero_on_free scrubs it.
    unsafe { base.byte_add(12_288).as_ptr().write_bytes(0xE1, 4096) };

    // SAFETY: base is live with l4.
    let h3 = unsafe { arena.shrink(base, l4, l3) }.unwrap();
    assert_eq!(h3.cast::<u8>(), base);
    assert_eq!(h3.len(), 12_288);
    // SAFETY: 0..3000 and 4096..8192 remain intact after shrink.
    unsafe {
      let s = core::slice::from_raw_parts(base.as_ptr(), 12_288);
      assert!(s[..3000].iter().all(|&b| b == 0x5A));
      assert!(s[4096..8192].iter().all(|&b| b == 0x7B));
    }

    // Place a live guard allocation immediately after h3 (or in the freed 4th granule)
    // to force Path 4 relocation and also test failed Path 4 rollback.
    let guard_after = arena.allocate(l1).unwrap();
    // SAFETY: guard_after is live over 0..4096.
    unsafe { guard_after.cast::<u8>().as_ptr().write_bytes(0x99, 4096) };

    // Path 4 failure (exceeds entire pool) MUST leave 0..12_288 completely intact.
    let st_before = get_stats(arena);
    let too_big = Layout::from_size_align(256 * 4096, 4096).unwrap();
    // SAFETY: base is live with l3.
    assert!(unsafe { arena.grow(base, l3, too_big) }.is_err());
    let st_after = get_stats(arena);
    assert_eq!(
      st_after.region_live_allocs(),
      st_before.region_live_allocs()
    );
    assert_eq!(
      st_after.metrics().unwrap().live_returned_bytes(),
      st_before.metrics().unwrap().live_returned_bytes()
    );
    assert_eq!(
      st_after.metrics().unwrap().failed_alloc_count(),
      st_before.metrics().unwrap().failed_alloc_count() + 1
    );
    assert_eq!(get_diag(arena).oom_events(), 1);
    // SAFETY: Failed Path 4 grow leaves the entire source intact.
    unsafe {
      let s = core::slice::from_raw_parts(base.as_ptr(), 12_288);
      assert!(s[..3000].iter().all(|&b| b == 0x5A));
      assert!(s[4096..8192].iter().all(|&b| b == 0x7B));
    }

    // Path 4 successful relocation (higher alignment or occupied successor).
    let l_reloc = Layout::from_size_align(16_384, 8192).unwrap();
    // SAFETY: base is live with l3.
    let h_reloc = unsafe { arena.grow_zeroed(base, l3, l_reloc) }.unwrap();
    assert!(h_reloc.cast::<u8>().addr().get().is_multiple_of(8192));
    assert_eq!(h_reloc.len(), 16_384);
    // SAFETY: Relocated block preserves 0..12_288 and zeroes 12_288..16_384.
    unsafe {
      let s = core::slice::from_raw_parts(h_reloc.cast::<u8>().as_ptr(), 16_384);
      assert!(s[..3000].iter().all(|&b| b == 0x5A));
      assert!(s[4096..8192].iter().all(|&b| b == 0x7B));
      assert!(s[12_288..].iter().all(|&b| b == 0));
    }

    // Verify guards survived intact and deallocate everything cleanly.
    // SAFETY: All four pointers are live with their respective layouts.
    unsafe {
      assert!(
        core::slice::from_raw_parts(guard_after.cast::<u8>().as_ptr(), 4096)
          .iter()
          .all(|&b| b == 0x99)
      );
      arena.deallocate(h_reloc.cast(), l_reloc);
      arena.deallocate(guard_after.cast(), l1);
      arena.deallocate(g1.cast(), guard_layout);
      arena.deallocate(g0.cast(), guard_layout);
    }
    let st_end = get_stats(arena);
    assert_eq!(st_end.region_live_allocs(), 0);
    assert_eq!(st_end.metrics().unwrap().live_returned_bytes(), 0);
    assert!(st_end.metrics().unwrap().in_place_grow_hits() >= 3);
  }

  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(true))
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(4096),
    );
  let l_guard_huge = Layout::from_size_align(4096, 4096).unwrap();

  let mut b1 = AlignedBacking::new(24 * 4096, 0xCC);
  let slab_tlsf = LocalSlabTlsfArena::<
    Small4KClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    ReturnError,
    DetailedMetrics,
  >::try_from_slice(b1.as_mut_slice(), opts)
  .unwrap();
  verify_four_paths(
    &slab_tlsf,
    |a| a.stats().unwrap(),
    |a| a.take_diagnostics().unwrap(),
    l_guard_huge,
  );

  let mut b2 = AlignedBacking::new(24 * 4096, 0xCC);
  let tlsf_epoch = LocalTlsfEpochArena::<
    DefaultTlsfProfile,
    12,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >::try_from_slice(b2.as_mut_slice(), opts)
  .unwrap();
  verify_four_paths(
    &tlsf_epoch,
    |a| a.stats().unwrap(),
    |a| a.take_diagnostics().unwrap(),
    l_guard_huge,
  );

  let mut b3 = AlignedBacking::new(24 * 4096, 0xCC);
  let hybrid = LocalHybridArena::<
    Small4KClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >::try_from_slice(b3.as_mut_slice(), opts)
  .unwrap();
  verify_four_paths(
    &hybrid,
    |a| a.stats().unwrap(),
    |a| a.take_diagnostics().unwrap(),
    l_guard_huge,
  );
}

#[test]
fn slab_epoch_strict_isolation_and_cross_view_routing() {
  let opts = composite_4k_opts(false);
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l3000 = Layout::from_size_align(3000, 16).unwrap();
  let l8192 = Layout::from_size_align(8192, 4096).unwrap();

  // LocalSlabEpochArena primary view MUST reject sizes exceeding Slab's max class
  // and never route them into Epoch.
  {
    let mut backing = AlignedBacking::new(24 * 4096, 0);
    let arena = LocalSlabEpochArena::<
      Small4KClasses,
      IntrusiveFreelist,
      12,
      11,
      true,
      true,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(backing.as_mut_slice(), opts)
    .unwrap();

    assert!(arena.allocate(l3000).is_err());
    let st = arena.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 0);
    assert_eq!(arena.take_diagnostics().unwrap().oom_events(), 1);

    // Same layout succeeds through the explicit Epoch view.
    let ep = arena.epoch().allocate(l3000).unwrap();
    assert_eq!(
      arena
        .stats()
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      1
    );
    // SAFETY: ep is live with l3000.
    unsafe { arena.deallocate(ep.cast(), l3000) };
    assert_eq!(
      arena
        .stats()
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      0
    );

    // Cross-view Slab -> Epoch relocation via epoch().grow_zeroed updates epoch_region_live_allocs.
    let slab_p = arena.allocate(l64).unwrap();
    // SAFETY: slab_p is live over 0..64.
    unsafe { slab_p.cast::<u8>().as_ptr().write_bytes(0x41, 64) };
    assert_eq!(
      arena
        .stats()
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      0
    );
    arena.try_reset_all().unwrap();

    // SAFETY: slab_p is live with l64.
    let moved_ep = unsafe { arena.epoch().grow_zeroed(slab_p.cast(), l64, l3000) }.unwrap();
    let st = arena.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 1);
    assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 1);
    assert_eq!(
      arena.try_reset_all(),
      Err(ResetError::Busy { live_allocs: 1 })
    );
    // SAFETY: 0..64 preserved and 64..3000 zeroed.
    unsafe {
      let s = core::slice::from_raw_parts(moved_ep.cast::<u8>().as_ptr(), 3000);
      assert!(s[..64].iter().all(|&b| b == 0x41));
      assert!(s[64..].iter().all(|&b| b == 0));
    }

    // Relocate back Epoch -> Slab via primary view: epoch_region_live_allocs drops to 0.
    // SAFETY: moved_ep is live with l3000; shrinking to 64 on primary view relocates to Slab
    // after blocking in-place tail shrink with another Epoch allocation.
    let ep_tail = arena.epoch().allocate(l64).unwrap();
    // SAFETY: moved_ep is no longer at active tail, so primary shrink relocates into Slab.
    let back_slab = unsafe { arena.shrink(moved_ep.cast(), l3000, l64) }.unwrap();
    // SAFETY: ep_tail is live with l64.
    unsafe { arena.epoch().deallocate(ep_tail.cast(), l64) };
    let st = arena.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 1);
    assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 0);
    assert_eq!(st.slab().unwrap().live_slots(), 1);
    arena.try_reset_all().unwrap();

    // SAFETY: back_slab preserves 0..64 and is live with l64.
    unsafe {
      assert!(
        core::slice::from_raw_parts(back_slab.cast::<u8>().as_ptr(), 64)
          .iter()
          .all(|&b| b == 0x41)
      );
      arena.epoch().deallocate(back_slab.cast(), l64);
    }
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }

  // FallbackGlobal on LocalSlabEpochArena routes non-fitting primary requests to Global, never Epoch.
  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let fb_opts = opts.with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 4096),
    );
    let arena = LocalSlabEpochArena::<
      Small4KClasses,
      IntrusiveFreelist,
      12,
      11,
      true,
      true,
      FallbackGlobal,
      DetailedMetrics,
    >::try_new(fb_opts)
    .unwrap();
    let fb = arena.allocate(l3000).unwrap();
    let st = arena.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert_eq!(st.fallback_live_allocs(), 1);
    assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 0);
    // SAFETY: fb is live on Global with l3000.
    unsafe { arena.epoch().deallocate(fb.cast(), l3000) };
    assert_eq!(arena.stats().unwrap().total_live_allocs(), 0);
  }

  // LocalHybridArena cross-view relocations: Slab <-> Epoch, Tlsf <-> Epoch, HugeSpan <-> Epoch.
  {
    let mut backing = AlignedBacking::new(40 * 4096, 0);
    let hybrid = LocalHybridArena::<
      Small4KClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(backing.as_mut_slice(), opts)
    .unwrap();

    // TLSF -> Epoch relocation.
    let tlsf_p = hybrid.allocate(l3000).unwrap();
    // SAFETY: tlsf_p is live over 0..3000.
    unsafe { tlsf_p.cast::<u8>().as_ptr().write_bytes(0x52, 3000) };
    assert_eq!(
      hybrid
        .stats()
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      0
    );
    // SAFETY: tlsf_p is live with l3000; growing past TLSF span forces relocation via epoch view.
    let ep_from_tlsf = unsafe { hybrid.epoch().grow(tlsf_p.cast(), l3000, l8192) }.unwrap();
    assert_eq!(
      hybrid
        .stats()
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      1
    );
    // SAFETY: 0..3000 survived relocation into Epoch.
    unsafe {
      assert!(
        core::slice::from_raw_parts(ep_from_tlsf.cast::<u8>().as_ptr(), 3000)
          .iter()
          .all(|&b| b == 0x52)
      );
      hybrid.deallocate(ep_from_tlsf.cast(), l8192);
    }
    assert_eq!(
      hybrid
        .stats()
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      0
    );

    // HugeSpan -> Epoch relocation via alignment mismatch forcing Path 4 into Epoch view.
    let huge_p = hybrid.allocate(l8192).unwrap();
    // SAFETY: huge_p is live over 0..8192.
    unsafe { huge_p.cast::<u8>().as_ptr().write_bytes(0x63, 8192) };
    let l16k_aligned = Layout::from_size_align(16_384, 16_384).unwrap();
    // Block successor so Path 3 cannot expand in place even if aligned.
    let block_succ = hybrid.allocate(l8192).unwrap();
    // SAFETY: huge_p is live with l8192.
    let ep_from_huge = unsafe {
      hybrid
        .epoch()
        .grow_zeroed(huge_p.cast(), l8192, l16k_aligned)
    }
    .unwrap();
    assert!(
      ep_from_huge
        .cast::<u8>()
        .addr()
        .get()
        .is_multiple_of(16_384)
    );
    assert_eq!(
      hybrid
        .stats()
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      1
    );
    // SAFETY: 0..8192 preserved and 8192..16384 zeroed.
    unsafe {
      let s = core::slice::from_raw_parts(ep_from_huge.cast::<u8>().as_ptr(), 16_384);
      assert!(s[..8192].iter().all(|&b| b == 0x63));
      assert!(s[8192..].iter().all(|&b| b == 0));
      hybrid.deallocate(ep_from_huge.cast(), l16k_aligned);
      hybrid.deallocate(block_succ.cast(), l8192);
    }
    assert_eq!(hybrid.stats().unwrap().region_live_allocs(), 0);
  }
}

#[test]
fn composite_tlsf_span_cache_and_cross_engine_purge() {
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1)
        .with_release_excess_chunks(false),
    )
    .with_slab(SlabOptions::new().with_empty_page_cache_limit(2))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(16_384)
        .with_empty_span_cache_limit(2),
    );
  let mut backing = AlignedBacking::new(32 * 4096, 0);
  let hybrid = LocalHybridArena::<
    Small4KClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >::try_from_slice(backing.as_mut_slice(), opts)
  .unwrap();

  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l3000 = Layout::from_size_align(3000, 16).unwrap();

  // Populate Slab, two TLSF spans, and two Epoch chunks, then drain into engine caches.
  let s1 = hybrid.allocate(l64).unwrap();
  let t1 = hybrid.allocate(l3000).unwrap();
  let t2 = hybrid.allocate(l3000).unwrap();
  let t3 = hybrid.allocate(l3000).unwrap();
  let e1 = hybrid.epoch().allocate(l3000).unwrap();
  hybrid.advance_epoch().unwrap();
  let e2 = hybrid.epoch().allocate(l3000).unwrap();

  // SAFETY: All six blocks are live with their layouts.
  unsafe {
    hybrid.deallocate(s1.cast(), l64);
    hybrid.deallocate(t1.cast(), l3000);
    hybrid.deallocate(t2.cast(), l3000);
    hybrid.deallocate(t3.cast(), l3000);
    hybrid.epoch().deallocate(e1.cast(), l3000);
    hybrid.epoch().deallocate(e2.cast(), l3000);
  }
  hybrid.advance_epoch().unwrap();

  let st = hybrid.stats().unwrap();
  assert_eq!(st.slab().unwrap().empty_cached_pages(), 1);
  assert!(st.tlsf().unwrap().empty_cached_spans() >= 1);

  // Reactivating a cached TLSF span leaves empty_cached_spans reduced without allocating a new span.
  let cached_before = st.tlsf().unwrap().empty_cached_spans();
  let t_reuse = hybrid.allocate(l3000).unwrap();
  let st_reuse = hybrid.stats().unwrap();
  assert_eq!(
    st_reuse.tlsf().unwrap().empty_cached_spans(),
    cached_before - 1
  );
  // SAFETY: t_reuse is live with l3000.
  unsafe { hybrid.deallocate(t_reuse.cast(), l3000) };
  assert_eq!(
    hybrid.stats().unwrap().tlsf().unwrap().empty_cached_spans(),
    cached_before
  );

  // Lowering the TLSF empty-span cache limit evicts excess cached spans immediately.
  hybrid.set_tlsf_empty_span_cache_limit(1).unwrap();
  assert!(hybrid.stats().unwrap().tlsf().unwrap().empty_cached_spans() <= 1);

  // purge(ToPool) flushes Slab, TLSF, and excess Epoch chunks into GranuleSpanPool.
  let r1 = hybrid.purge(PurgeMode::ToPool).unwrap();
  assert!(r1.returned_to_pool_bytes() > 0);
  let r2 = hybrid.purge(PurgeMode::ToPool).unwrap();
  assert_eq!(r2.returned_to_pool_bytes(), 0);
  let st_post = hybrid.stats().unwrap();
  assert_eq!(st_post.slab().unwrap().empty_cached_pages(), 0);
  assert_eq!(st_post.tlsf().unwrap().empty_cached_spans(), 0);
  assert_eq!(hybrid.take_diagnostics().unwrap().purge_calls(), 2);

  // Coalesced pool granules can immediately satisfy a large HugeSpan allocation.
  let l_big = Layout::from_size_align(20 * 4096, 4096).unwrap();
  let big = hybrid.allocate(l_big).unwrap();
  // SAFETY: big is live with l_big.
  unsafe { hybrid.deallocate(big.cast(), l_big) };
}

#[test]
fn cross_engine_phase_shift_anti_hoarding_and_rss_soak() {
  // Phase-shift soak across Slab (small + large classes), TLSF, HugeSpan, and Epoch.
  {
    let total_granules = if cfg!(miri) { 48 } else { 128 };
    let mut backing = AlignedBacking::new(total_granules * 4096, 0);
    let opts = Options::new()
      .with_epoch(
        EpochOptions::new()
          .with_chunk_size(4096)
          .with_initial_chunks(1)
          .with_release_excess_chunks(true),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(4))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(8192)
          .with_huge_direct_threshold(32 * 4096)
          .with_empty_span_cache_limit(4),
      );
    let arena = LocalHybridArena::<
      Small4KClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(backing.as_mut_slice(), opts)
    .unwrap();

    let l32 = Layout::from_size_align(32, 8).unwrap();
    let l2k = Layout::from_size_align(2048, 8).unwrap();
    let l4k_tlsf = Layout::from_size_align(3500, 16).unwrap();
    let l_huge = Layout::from_size_align(32 * 4096, 4096).unwrap();
    let waves = if cfg!(miri) { 2 } else { 4 };

    for wave in 0..waves {
      // Phase 1: 32 B Slab wave.
      let mut live: Vec<(NonNull<u8>, Layout)> = Vec::new();
      let n32 = if cfg!(miri) { 64 } else { 1024 };
      for _ in 0..n32 {
        let p = arena.allocate(l32).unwrap();
        // SAFETY: p is live over 0..32.
        unsafe { p.cast::<u8>().as_ptr().write_bytes(wave as u8, 32) };
        live.push((p.cast(), l32));
      }
      for (p, l) in live.drain(..) {
        // SAFETY: p is live with l.
        unsafe { arena.deallocate(p, l) };
      }
      let _ = arena.purge(PurgeMode::ToPool).unwrap();

      // Phase 2: 2 KiB Slab wave.
      let n2k = if cfg!(miri) { 16 } else { 96 };
      for _ in 0..n2k {
        let p = arena.allocate(l2k).unwrap();
        live.push((p.cast(), l2k));
      }
      for (p, l) in live.drain(..) {
        // SAFETY: p is live with l.
        unsafe { arena.deallocate(p, l) };
      }
      let _ = arena.purge(PurgeMode::ToPool).unwrap();

      // Phase 3: TLSF wave.
      let n_tlsf = if cfg!(miri) { 8 } else { 32 };
      for _ in 0..n_tlsf {
        let p = arena.allocate(l4k_tlsf).unwrap();
        live.push((p.cast(), l4k_tlsf));
      }
      for (p, l) in live.drain(..) {
        // SAFETY: p is live with l.
        unsafe { arena.deallocate(p, l) };
      }
      let _ = arena.purge(PurgeMode::ToPool).unwrap();

      // Phase 4: HugeSpan wave.
      let h = arena.allocate(l_huge).unwrap();
      // SAFETY: h is live over 0..l_huge.size().
      unsafe {
        h.cast::<u8>().as_ptr().write(0xAB);
        arena.deallocate(h.cast(), l_huge);
      }

      // Phase 5: Epoch frames wave.
      for _ in 0..4 {
        let ep = arena.epoch().allocate(l4k_tlsf).unwrap();
        // SAFETY: ep is live with l4k_tlsf.
        unsafe { arena.epoch().deallocate(ep.cast(), l4k_tlsf) };
        arena.advance_epoch().unwrap();
      }
      arena.reset_idle().unwrap();
      let _ = arena.purge(PurgeMode::ToPool).unwrap();

      let st = arena.stats().unwrap();
      assert_eq!(st.region_live_allocs(), 0);
      assert_eq!(st.slab().unwrap().empty_cached_pages(), 0);
      assert_eq!(st.slab().unwrap().partial_pages(), 0);
      assert_eq!(st.slab().unwrap().full_pages(), 0);
      assert_eq!(st.tlsf().unwrap().empty_cached_spans(), 0);
      assert_eq!(st.tlsf().unwrap().active_spans(), 0);
      assert_eq!(st.metrics().unwrap().live_returned_bytes(), 0);
      let meta_g = (st.pool().internal_meta_active_bytes() / 4096) as u32;
      let epoch_g = st.epoch().unwrap().owned_ordinary_chunks() as u32;
      assert_eq!(
        st.pool().free_granules(),
        st.pool().total_data_granules() - meta_g - epoch_g
      );
      assert!(st.pool().largest_free_span_granules() >= (total_granules as u32) / 2);
    }

    // Near-full-capacity HugeSpan proves coalesced pool recovery without hoarding.
    let cap_g = arena.stats().unwrap().pool().largest_free_span_granules();
    let near_full = Layout::from_size_align((cap_g as usize) * 4096, 4096).unwrap();
    let full_blk = arena.allocate(near_full).unwrap();
    // SAFETY: full_blk is live with near_full.
    unsafe { arena.deallocate(full_blk.cast(), near_full) };
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }

  // Native AnonymousMmap phase-shift + ReleasePhysical RSS reclamation while keeping VA intact.
  #[cfg(all(feature = "std", not(miri), not(target_family = "wasm")))]
  {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AnonymousMmap)
          .with_virtual_capacity(16 * 1024 * 1024),
      )
      .with_epoch(
        EpochOptions::new()
          .with_chunk_size(64 * 1024)
          .with_initial_chunks(1)
          .with_release_excess_chunks(true),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(4))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(512 * 1024)
          .with_huge_direct_threshold(1024 * 1024)
          .with_empty_span_cache_limit(2),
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
    >::try_new(opts)
    .unwrap();

    let va_before = arena.stats().unwrap().pool().usable_window_bytes();
    let l32 = Layout::from_size_align(32, 8).unwrap();
    let l4k = Layout::from_size_align(4096, 8).unwrap();
    let l64k = Layout::from_size_align(64 * 1024, 64).unwrap();
    let l8m = Layout::from_size_align(8 * 1024 * 1024, 64 * 1024).unwrap();

    // 32 B Slab -> 4 KiB Slab -> 64 KiB TLSF -> 8 MiB touched HugeSpan spike.
    let mut ptrs = Vec::new();
    for _ in 0..2048 {
      ptrs.push((arena.allocate(l32).unwrap(), l32));
    }
    for (p, l) in ptrs.drain(..) {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p.cast(), l) };
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();

    for _ in 0..256 {
      ptrs.push((arena.allocate(l4k).unwrap(), l4k));
    }
    for (p, l) in ptrs.drain(..) {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p.cast(), l) };
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();

    for _ in 0..16 {
      ptrs.push((arena.allocate(l64k).unwrap(), l64k));
    }
    for (p, l) in ptrs.drain(..) {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p.cast(), l) };
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();

    let spike = arena.allocate(l8m).unwrap();
    // Fault every 4 KiB page in the 8 MiB HugeSpan spike.
    for off in (0..l8m.size()).step_by(4096) {
      // SAFETY: off lies within the live 8 MiB HugeSpan.
      unsafe {
        spike
          .cast::<u8>()
          .byte_add(off)
          .as_ptr()
          .write_volatile(0x55)
      };
    }
    #[cfg(target_os = "linux")]
    let rss_peak = read_linux_rss_pages();

    // SAFETY: spike is live with l8m.
    unsafe { arena.deallocate(spike.cast(), l8m) };

    let r1 = arena.purge(PurgeMode::ReleasePhysical).unwrap();
    assert_eq!(
      r1.advised_attempted_bytes(),
      r1.advised_succeeded_bytes() + r1.failed_bytes()
    );
    assert_eq!(
      r1.scanned_free_bytes(),
      r1.advised_attempted_bytes() + r1.skipped_bytes()
    );
    #[cfg(target_os = "linux")]
    {
      assert!(r1.advised_succeeded_bytes() >= 8 * 1024 * 1024);
      if let (Some(peak), Some(after)) = (rss_peak, read_linux_rss_pages()) {
        assert!(
          after < peak,
          "expected Linux RSS pages to drop after ReleasePhysical (peak={peak}, after={after})"
        );
      }
    }

    // Repeated ReleasePhysical is idempotent and preserves VA reservation.
    let r2 = arena.purge(PurgeMode::ReleasePhysical).unwrap();
    assert_eq!(r2.returned_to_pool_bytes(), 0);
    assert_eq!(
      r2.advised_attempted_bytes(),
      r2.advised_succeeded_bytes() + r2.failed_bytes()
    );
    assert_eq!(
      r2.scanned_free_bytes(),
      r2.advised_attempted_bytes() + r2.skipped_bytes()
    );
    assert_eq!(
      arena.stats().unwrap().pool().usable_window_bytes(),
      va_before
    );

    // Full-capacity zeroed reuse after physical purge.
    let spike2 = arena.allocate_zeroed(l8m).unwrap();
    for off in (0..l8m.size()).step_by(65_536) {
      // SAFETY: spike2 is live and zeroed across 0..l8m.size().
      unsafe {
        assert_eq!(spike2.cast::<u8>().byte_add(off).as_ptr().read(), 0);
        spike2.cast::<u8>().byte_add(off).as_ptr().write(0x77);
      }
    }
    // SAFETY: spike2 is live with l8m.
    unsafe { arena.deallocate(spike2.cast(), l8m) };
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }
}

#[cfg(all(target_os = "linux", feature = "std", not(miri)))]
fn read_linux_rss_pages() -> Option<usize> {
  let content = std::fs::read_to_string("/proc/self/statm").ok()?;
  content.split_whitespace().nth(1)?.parse().ok()
}

#[test]
fn external_slice_composite_all_four_arenas() {
  // Exercise unaligned external slices across all four composite arenas (for multi-seed Miri).
  let opts = composite_4k_opts(true);
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l3000 = Layout::from_size_align(3000, 16).unwrap();
  let l8192 = Layout::from_size_align(8192, 4096).unwrap();

  // Slice with +17 byte offset exercises abs_align_pad trimming cleanly.
  let mut raw = vec![MaybeUninit::<u8>::new(0xA5); 26 * 4096 + 17];
  {
    let arena = LocalSlabTlsfArena::<
      Small4KClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(&mut raw[17..], opts)
    .unwrap();
    let s = arena.allocate(l64).unwrap();
    let t = arena.allocate(l3000).unwrap();
    let h = arena.allocate(l8192).unwrap();
    // SAFETY: s, t, h are live with their layouts.
    unsafe {
      let h = arena
        .shrink(
          h.cast(),
          l8192,
          Layout::from_size_align(4096, 4096).unwrap(),
        )
        .unwrap();
      arena.deallocate(h.cast(), Layout::from_size_align(4096, 4096).unwrap());
      arena.deallocate(t.cast(), l3000);
      arena.deallocate(s.cast(), l64);
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }

  {
    let arena = LocalTlsfEpochArena::<
      DefaultTlsfProfile,
      12,
      true,
      true,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(&mut raw[17..], opts)
    .unwrap();
    let t = arena.allocate(l3000).unwrap();
    let e = arena.epoch().allocate(l64).unwrap();
    // SAFETY: t and e are live; cross-view free exercises unified PageMap dispatch.
    unsafe {
      arena.epoch().deallocate(t.cast(), l3000);
      arena.deallocate(e.cast(), l64);
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }

  {
    let arena = LocalSlabEpochArena::<
      Small4KClasses,
      BitmapTracker,
      12,
      11,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_from_slice(&mut raw[17..], opts)
    .unwrap();
    let s = arena.allocate(l64).unwrap();
    let e = arena.epoch().allocate(l3000).unwrap();
    // SAFETY: s and e are live; cross-view free exercises unified PageMap dispatch.
    unsafe {
      arena.epoch().deallocate(s.cast(), l64);
      arena.deallocate(e.cast(), l3000);
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }

  {
    let arena = LocalHybridArena::<
      Small4KClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(&mut raw[17..], opts)
    .unwrap();
    let s = arena.allocate(l64).unwrap();
    let t = arena.allocate(l3000).unwrap();
    let h = arena.allocate(l8192).unwrap();
    let e = arena.epoch().allocate(l3000).unwrap();
    // SAFETY: All four blocks are live with their layouts.
    unsafe {
      arena.epoch().deallocate(s.cast(), l64);
      arena.epoch().deallocate(t.cast(), l3000);
      arena.epoch().deallocate(h.cast(), l8192);
      arena.deallocate(e.cast(), l3000);
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }
}

#[cfg(all(feature = "std", rarena_asan_poison, not(miri)))]
#[test]
fn asan_hugespan_uaf_and_tail_shrink_negative_controls() {
  if let Ok(mode) = std::env::var("RARENA_COMPOSITE_ASAN_NEG_CONTROL") {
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
          .with_huge_direct_threshold(4096),
      );
    let l2g = Layout::from_size_align(8192, 4096).unwrap();
    let l1g = Layout::from_size_align(4096, 4096).unwrap();
    let arena = LocalHybridArena::<
      Small4KClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_new(opts)
    .expect("asan hybrid");

    match mode.as_str() {
      "hugespan_uaf" => {
        let blk = arena.allocate(l2g).expect("alloc huge");
        // SAFETY: Intentional negative control: read freed HugeSpan after poison.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x44, 8192);
          arena.deallocate(blk.cast(), l2g);
          let _ = core::hint::black_box(blk.cast::<u8>().as_ptr().read_volatile());
        }
      }
      "hugespan_shrink_tail_uaf" => {
        let blk = arena.allocate(l2g).expect("alloc huge");
        // SAFETY: Intentional negative control: read discarded tail granule after shrink.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x55, 8192);
          let shrunk = arena.shrink(blk.cast(), l2g, l1g).expect("shrink");
          let _ =
            core::hint::black_box(shrunk.cast::<u8>().byte_add(4096).as_ptr().read_volatile());
        }
      }
      other => panic!("unknown composite ASan negative control mode: {other}"),
    }
    panic!("ASan composite negative control ({mode}) unexpectedly survived without ASan abort!");
  }

  let exe = std::env::current_exe().expect("current_exe");
  for mode in ["hugespan_uaf", "hugespan_shrink_tail_uaf"] {
    let out = std::process::Command::new(&exe)
      .args([
        "--exact",
        "asan_hugespan_uaf_and_tail_shrink_negative_controls",
        "--nocapture",
      ])
      .env("RARENA_COMPOSITE_ASAN_NEG_CONTROL", mode)
      .env(
        "ASAN_OPTIONS",
        "detect_odr_violation=0:detect_leaks=0:abort_on_error=0:exitcode=77",
      )
      .output()
      .expect("spawn composite ASan negative control child");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
      !out.status.success(),
      "composite ASan negative control ({mode}) must fail; stdout={}",
      String::from_utf8_lossy(&out.stdout)
    );
    assert!(
      stderr.contains("AddressSanitizer") && stderr.contains("use-after-poison"),
      "composite ASan negative control ({mode}) stderr missing expected ASan report:\n{stderr}"
    );
  }
}
