use core::{
  alloc::{AllocError, Layout},
  mem::{MaybeUninit, size_of},
};

use super::{
  epoch::EpochCore,
  error::InitError,
  granule::{
    DESC_NONE, DescriptorPool, FaultPoint, GranuleBin, GranuleSpanPool, MetadataLayout, TagMode,
    map_granule_insert, map_granule_search,
  },
  math::{MAX_GRANULES, granule_size, metas_per_granule},
  options::{BackingKind, EpochOptions, MemoryOptions, Options},
  region::{Region, run_physical_purge_with_advisor},
};
#[cfg(all(feature = "std", target_os = "linux", not(miri)))]
use crate::page_policy::transparent;
use crate::page_policy::{
  HugePageFallback, HugePagePolicy, PreFault, bounded_prefault_end, is_valid_explicit_shift,
};

#[repr(C, align(4096))]
struct AlignedPage([MaybeUninit<u8>; 4096]);

struct AlignedBacking {
  pages: Vec<AlignedPage>,
}

impl AlignedBacking {
  fn new(total_granules_4k: usize, fill: u8) -> Self {
    let mut pages = Vec::with_capacity(total_granules_4k);
    for _ in 0..total_granules_4k {
      pages.push(AlignedPage([MaybeUninit::new(fill); 4096]));
    }
    Self { pages }
  }

  fn as_mut_slice(&mut self) -> &mut [MaybeUninit<u8>] {
    let len = self.pages.len() * 4096;
    // SAFETY: AlignedPage is #[repr(C, align(4096))] wrapping [MaybeUninit<u8>; 4096]
    // with no padding; reinterpreting the contiguous array as [MaybeUninit<u8>] preserves
    // the 4096-byte symbolic alignment of the underlying allocation.
    unsafe {
      core::slice::from_raw_parts_mut(self.pages.as_mut_ptr().cast::<MaybeUninit<u8>>(), len)
    }
  }
}

fn make_backing<const PAGE_SHIFT: u32>(total_granules: usize, fill: u8) -> AlignedBacking {
  let pages_per_granule = granule_size(PAGE_SHIFT) / 4096;
  AlignedBacking::new(total_granules * pages_per_granule, fill)
}

fn init_pool<const PAGE_SHIFT: u32>(
  backing: &mut [MaybeUninit<u8>],
  directories: usize,
) -> (Region<'_>, GranuleSpanPool<PAGE_SHIFT>) {
  let mut region =
    Region::try_from_slice(backing, granule_size(PAGE_SHIFT)).expect("region from slice");
  let layout = MetadataLayout::new::<PAGE_SHIFT>(region.usable_len, directories).expect("layout");
  region
    .initialize(layout.metadata_reserved_bytes, MemoryOptions::new())
    .expect("initialize");
  // SAFETY: backing is exclusively borrowed by region, aligned to granule_size(PAGE_SHIFT),
  // and metadata prefix was just zeroed by region.initialize.
  let pool = unsafe {
    GranuleSpanPool::<PAGE_SHIFT>::new(
      region.usable_base,
      layout,
      #[cfg(rarena_asan_poison)]
      false,
    )
  };
  pool.verify_invariants();
  (region, pool)
}

#[test]
fn c1_two_granule_metadata_rollback() {
  #[repr(C, align(64))]
  #[derive(Clone, Copy)]
  struct TestDesc([u8; 64]);

  // 3 total granules at 4 KiB: 1 reserved metadata granule + 2 data granules.
  let mut backing = AlignedBacking::new(3, 0xA5);
  let (_region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);
  assert_eq!(pool.num_data_granules(), 2);
  assert_eq!(pool.free_granule_count(), 2);

  // SAFETY: fresh pool with exclusive directory 0.
  let mut descs = unsafe { DescriptorPool::<TestDesc>::new(&pool, 0, 1 << 30) }.expect("descs");

  // Acquiring 2 data granules needs 1 InternalMeta granule + 2 data granules = 3 > 2.
  let err = descs.acquire(
    &mut pool,
    2,
    4096,
    TagMode::BumpEpoch,
    |_| Ok(()),
    |_, _| unreachable!("construct must not run on rollback"),
  );
  assert!(err.is_err());
  assert_eq!(descs.active_meta_granules(), 0);
  assert_eq!(descs.live_constructions, 0);
  assert_eq!(descs.allocation_state(), (0, 0, DESC_NONE, 0));
  assert_eq!(pool.free_granule_count(), 2);
  pool.verify_invariants();

  // Subsequent 1-granule acquisition succeeds (1 InternalMeta + 1 data = 2).
  let (id, ()) = descs
    .acquire(
      &mut pool,
      1,
      4096,
      TagMode::BumpEpoch,
      |_| Ok(()),
      |_, ()| TestDesc([0x42; 64]),
    )
    .expect("1-granule acquire succeeds");
  assert_eq!(id, 0);
  assert_eq!(descs.active_meta_granules(), 1);
  assert_eq!(descs.live_constructions, 1);
  assert_eq!(pool.free_granule_count(), 0);
  pool.verify_invariants();
}

#[test]
fn c1_coalescing_forward_backward_two_sided_and_purge() {
  let mut backing = make_backing::<12>(20, 0x5A);
  let (region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);
  let total_data = pool.num_data_granules();
  assert!(total_data >= 14);

  let mut spans = Vec::new();
  for id in 0..6u32 {
    let s = pool
      .alloc_granules_aligned(2, 4096, TagMode::BumpEpoch(id))
      .expect("span");
    spans.push(s);
    pool.verify_invariants();
  }
  // Live guard isolating spans[0..6] from the trailing free run.
  let guard = pool
    .alloc_granules_aligned(1, 4096, TagMode::BumpEpoch(99))
    .expect("guard");
  pool.verify_invariants();

  let data_base = region.usable_base.addr().get() + pool.metadata_reserved_bytes();
  let data_len = region.usable_len - pool.metadata_reserved_bytes();
  let check_purge = |p: &GranuleSpanPool<12>| {
    let report = run_physical_purge_with_advisor(
      p.free_runs(),
      data_base,
      data_len,
      region.usable_base.addr().get(),
      0,
      Some(4096),
      12,
      |_, _| Ok(()),
    );
    assert_eq!(
      report.scanned_free_bytes(),
      p.free_granule_count() as usize * 4096
    );
    assert_eq!(
      report.advised_attempted_bytes(),
      report.advised_succeeded_bytes() + report.failed_bytes()
    );
    assert_eq!(
      report.scanned_free_bytes(),
      report.advised_attempted_bytes() + report.skipped_bytes()
    );
  };

  // Forward coalescing: free S2 [4..6), then S1 [2..4) -> merges forward into [2..6).
  pool.release_span(spans[2].start, spans[2].count);
  pool.verify_invariants();
  check_purge(&pool);
  pool.release_span(spans[1].start, spans[1].count);
  pool.verify_invariants();
  check_purge(&pool);

  // Backward coalescing: free S4 [8..10), then S5 [10..12) -> merges backward into [8..12).
  pool.release_span(spans[4].start, spans[4].count);
  pool.verify_invariants();
  check_purge(&pool);
  pool.release_span(spans[5].start, spans[5].count);
  pool.verify_invariants();
  check_purge(&pool);

  // Two-sided coalescing: free S3 [6..8) between [2..6) and [8..12) -> merges into [2..12).
  pool.release_span(spans[3].start, spans[3].count);
  pool.verify_invariants();
  check_purge(&pool);
  assert!(
    pool
      .free_runs()
      .any(|(s, len)| s == spans[1].start && len == 10)
  );

  // Free S0 and guard -> everything coalesces back to one full run.
  pool.release_span(spans[0].start, spans[0].count);
  pool.verify_invariants();
  pool.release_span(guard.start, guard.count);
  pool.verify_invariants();
  assert_eq!(pool.free_granule_count(), total_data);
  assert_eq!(pool.largest_free_span_granules(), total_data);
}

#[test]
fn c1_bucket_unlinking_head_middle_tail_and_singleton() {
  // Small bin (len = 2) with 3 disjoint runs separated by 1-granule guards:
  // list order (LIFO insert): r2 (head) -> r1 (middle) -> r0 (tail).
  let mut backing = make_backing::<12>(32, 0);
  let (_region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);

  let r0 = pool
    .alloc_granules_aligned(2, 4096, TagMode::BumpEpoch(0))
    .unwrap();
  let g0 = pool
    .alloc_granules_aligned(1, 4096, TagMode::BumpEpoch(1))
    .unwrap();
  let r1 = pool
    .alloc_granules_aligned(2, 4096, TagMode::BumpEpoch(2))
    .unwrap();
  let g1 = pool
    .alloc_granules_aligned(1, 4096, TagMode::BumpEpoch(3))
    .unwrap();
  let r2 = pool
    .alloc_granules_aligned(2, 4096, TagMode::BumpEpoch(4))
    .unwrap();
  let g2 = pool
    .alloc_granules_aligned(1, 4096, TagMode::BumpEpoch(5))
    .unwrap();
  pool.verify_invariants();

  pool.release_span(r0.start, r0.count);
  pool.release_span(r1.start, r1.count);
  pool.release_span(r2.start, r2.count);
  pool.verify_invariants();

  // Unlink middle (r1) and tail (r0) together by releasing g0 between them.
  pool.release_span(g0.start, g0.count);
  pool.verify_invariants();

  // Now r2 is a singleton in Small(1). Unlink singleton by releasing g1.
  pool.release_span(g1.start, g1.count);
  pool.verify_invariants();

  // Release g2 to coalesce into the entire pool.
  pool.release_span(g2.start, g2.count);
  pool.verify_invariants();
  assert_eq!(pool.free_granule_count(), pool.num_data_granules());
}

#[test]
fn c1_power_of_two_bins_and_step_b_partial_scan() {
  assert_eq!(map_granule_insert(1), GranuleBin::Small(0));
  assert_eq!(map_granule_insert(15), GranuleBin::Small(14));
  assert_eq!(map_granule_insert(16), GranuleBin::Large(0, 0));
  assert_eq!(map_granule_insert(17), GranuleBin::Large(0, 0));
  assert_eq!(map_granule_insert(18), GranuleBin::Large(0, 1));
  assert_eq!(map_granule_insert(31), GranuleBin::Large(0, 7));
  assert_eq!(map_granule_insert(32), GranuleBin::Large(1, 0));
  assert_eq!(map_granule_insert(MAX_GRANULES), GranuleBin::Large(23, 7));
  assert_eq!(map_granule_search(15), None);
  assert_eq!(map_granule_search(16), Some((0, 0)));
  assert_eq!(map_granule_search(17), Some((0, 1)));
  assert_eq!(map_granule_search(MAX_GRANULES), None);

  // Build a pool whose ONLY free run has length 17 (in Large(0, 0)), with all higher bins empty.
  // Requesting 17 granules has map_granule_search(17) == Some((0, 1)) -> Step A misses,
  // forcing Step B partial-bin scan of Large(0, 0).
  let mut backing = make_backing::<12>(30, 0);
  let (_region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);
  let total = pool.num_data_granules();
  assert!(total > 17);
  let filler = pool
    .alloc_granules_aligned(total - 17, 4096, TagMode::BumpEpoch(0))
    .unwrap();
  assert_eq!(pool.free_granule_count(), 17);
  pool.verify_invariants();

  assert_eq!(pool.find_span(17), Some((filler.count, 17)));
  let s17 = pool
    .alloc_granules_aligned(17, 4096, TagMode::BumpEpoch(1))
    .expect("Step B partial-bin scan must find 17-granule run");
  assert_eq!(s17.count, 17);
  assert_eq!(pool.free_granule_count(), 0);
  pool.verify_invariants();

  pool.release_span(s17.start, s17.count);
  pool.release_span(filler.start, filler.count);
  pool.verify_invariants();
}

#[test]
fn c1_huge_span_all_four_paths_nonzero_start_with_guards() {
  let mut backing = make_backing::<12>(24, 0xCC);
  let (_region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);

  // Guard G0 at [0..2), HugeSpan H at s = 2 [2..3), free [3..6), Guard G1 at [6..7), free [7..).
  let g0 = pool
    .alloc_granules_aligned(2, 4096, TagMode::BumpEpoch(0))
    .unwrap();
  assert_eq!(g0.start, 0);
  let h = pool
    .alloc_granules_aligned(1, 4096, TagMode::HugeSpan)
    .unwrap();
  assert_eq!(h.start, 2);
  let tmp = pool
    .alloc_granules_aligned(3, 4096, TagMode::BumpEpoch(1))
    .unwrap();
  assert_eq!(tmp.start, 3);
  let g1 = pool
    .alloc_granules_aligned(1, 4096, TagMode::BumpEpoch(2))
    .unwrap();
  assert_eq!(g1.start, 6);
  pool.release_span(tmp.start, tmp.count);
  pool.verify_invariants();

  // Fill guard spans and H with distinct verifiable patterns.
  // SAFETY: all three spans are disjoint live regions derived from pool's root.
  unsafe {
    pool.ptr_at(g0.offset).as_ptr().write_bytes(0x11, g0.bytes);
    pool.ptr_at(h.offset).as_ptr().write_bytes(0x22, 100);
    pool.ptr_at(g1.offset).as_ptr().write_bytes(0x33, g1.bytes);
  }

  let l_100 = Layout::from_size_align(100, 8).unwrap();
  let l_4k = Layout::from_size_align(4096, 8).unwrap();
  let l_8k = Layout::from_size_align(8192, 8).unwrap();
  let l_16k = Layout::from_size_align(16384, 8).unwrap();
  let l_12k = Layout::from_size_align(12288, 8).unwrap();
  let l_20k = Layout::from_size_align(20480, 8).unwrap();

  // Path 1: unchanged granule count (1 -> 1), grow_zeroed zeroes 100..4096.
  // SAFETY: h is a live 1-granule HugeSpan fitting l_100.
  let b1 = unsafe { pool.resize_huge(h.start, l_100, l_4k, true, true, |_, _| Err(AllocError)) }
    .expect("path 1");
  assert_eq!(b1.len(), 4096);
  pool.verify_invariants();
  // SAFETY: b1 is live and initialized over 0..4096.
  unsafe {
    let bytes = core::slice::from_raw_parts(b1.cast::<u8>().as_ptr(), 4096);
    assert!(bytes[..100].iter().all(|&b| b == 0x22));
    assert!(bytes[100..].iter().all(|&b| b == 0x00));
  }

  // Path 3: nonzero s = 2 in-place grow (1 -> 2 granules). Returned length MUST be 8192 (NOT rel_end!).
  // SAFETY: h is a live 1-granule HugeSpan fitting l_4k.
  let b2 = unsafe { pool.resize_huge(h.start, l_4k, l_8k, true, true, |_, _| Err(AllocError)) }
    .expect("path 3 1->2");
  assert_eq!(b2.len(), 8192);
  pool.verify_invariants();
  // SAFETY: b2 is live and initialized over 0..8192.
  unsafe {
    let bytes = core::slice::from_raw_parts(b2.cast::<u8>().as_ptr(), 8192);
    assert!(bytes[..100].iter().all(|&b| b == 0x22));
    assert!(bytes[100..8192].iter().all(|&b| b == 0x00));
  }

  // Path 3 again: 2 -> 4 granules [2..6).
  // SAFETY: h is live with 2 granules fitting l_8k.
  let b4 = unsafe { pool.resize_huge(h.start, l_8k, l_16k, true, true, |_, _| Err(AllocError)) }
    .expect("path 3 2->4");
  assert_eq!(b4.len(), 16384);
  pool.verify_invariants();
  // Write sentinel in granule 3 (offset 12288..16384) to verify zero_on_free on shrink.
  // SAFETY: b4 covers 0..16384.
  unsafe {
    b4.cast::<u8>()
      .byte_add(12288)
      .as_ptr()
      .write_bytes(0x77, 4096)
  };

  // Path 2: in-place shrink 4 -> 3 granules [2..5) with zero_on_free = true.
  // SAFETY: h is live with 4 granules fitting l_16k.
  let b3 = unsafe { pool.resize_huge(h.start, l_16k, l_12k, false, true, |_, _| Err(AllocError)) }
    .expect("path 2 4->3");
  assert_eq!(b3.len(), 12288);
  pool.verify_invariants();
  // Granule 5 was returned and scrubbed to 0.
  let check_g5 = pool
    .alloc_granules_aligned(1, 4096, TagMode::BumpEpoch(55))
    .unwrap();
  assert_eq!(check_g5.start, 5);
  // SAFETY: check_g5 is our freshly allocated granule 5 that was scrubbed before release.
  unsafe {
    let z = core::slice::from_raw_parts(pool.ptr_at(check_g5.offset).as_ptr(), 4096);
    assert!(z.iter().all(|&b| b == 0));
  }
  pool.release_span(check_g5.start, check_g5.count);
  pool.verify_invariants();

  // Path 4 failure: insufficient free successor (only 1 granule [5..6) before guard G1) + failing relocate.
  // SAFETY: h is live with 3 granules fitting l_12k.
  let fail = unsafe { pool.resize_huge(h.start, l_12k, l_20k, true, true, |_, _| Err(AllocError)) };
  assert!(fail.is_err());
  pool.verify_invariants();
  // Whole 0..12288 block preserved on failure.
  // SAFETY: failed resize leaves b3 completely intact.
  unsafe {
    let bytes = core::slice::from_raw_parts(b3.cast::<u8>().as_ptr(), 12288);
    assert!(bytes[..100].iter().all(|&b| b == 0x22));
    assert!(bytes[100..12288].iter().all(|&b| b == 0x00));
  }

  // Path 4 success: relocate 3 -> 5 granules into [7..12).
  let mut moved_start = 0u32;
  // SAFETY: h is live with 3 granules fitting l_12k.
  let b5 = unsafe {
    pool.resize_huge(h.start, l_12k, l_20k, true, true, |p, new_l| {
      let s = p
        .alloc_granules_aligned(5, new_l.align(), TagMode::HugeSpan)
        .ok_or(AllocError)?;
      moved_start = s.start;
      // SAFETY: s.offset is a checked offset returned by alloc_granules_aligned.
      Ok(core::ptr::NonNull::slice_from_raw_parts(
        p.ptr_at(s.offset),
        s.bytes,
      ))
    })
  }
  .expect("path 4 relocate");
  assert_eq!(b5.len(), 20480);
  assert!(moved_start >= 7);
  pool.verify_invariants();
  // SAFETY: b5 and guards G0, G1 are live and disjoint.
  unsafe {
    let bytes = core::slice::from_raw_parts(b5.cast::<u8>().as_ptr(), 20480);
    assert!(bytes[..100].iter().all(|&b| b == 0x22));
    assert!(bytes[100..20480].iter().all(|&b| b == 0x00));
    assert!(
      core::slice::from_raw_parts(pool.ptr_at(g0.offset).as_ptr(), g0.bytes)
        .iter()
        .all(|&b| b == 0x11)
    );
    assert!(
      core::slice::from_raw_parts(pool.ptr_at(g1.offset).as_ptr(), g1.bytes)
        .iter()
        .all(|&b| b == 0x33)
    );
  }

  pool.release_span(moved_start, 5);
  pool.release_span(g0.start, g0.count);
  pool.release_span(g1.start, g1.count);
  pool.verify_invariants();
  assert_eq!(pool.free_granule_count(), pool.num_data_granules());
}

#[test]
fn c2_r61_r73_metadata_layout_boundaries_and_zero_padding() {
  // 1. Width-dependent 331-chunk / 4 KiB Epoch boundary (Revision 8 §3.2, R7.3).
  let epoch_331 = EpochOptions::new()
    .with_chunk_size(4096)
    .with_initial_chunks(331);
  #[cfg(target_pointer_width = "64")]
  {
    assert_eq!(
      EpochCore::<12, true, true>::layout(338 * 4096, epoch_331).unwrap_err(),
      InitError::CapacityTooSmall
    );
    let ok =
      EpochCore::<12, true, true>::layout(339 * 4096, epoch_331).expect("339 accepts on 64-bit");
    assert_eq!(ok.metadata_reserved_bytes, 2 * 4096);
    assert_eq!(ok.num_data_granules(), 337);
  }
  #[cfg(target_pointer_width = "32")]
  {
    assert_eq!(
      EpochCore::<12, true, true>::layout(337 * 4096, epoch_331).unwrap_err(),
      InitError::CapacityTooSmall
    );
    let ok =
      EpochCore::<12, true, true>::layout(338 * 4096, epoch_331).expect("338 accepts on 32-bit");
    assert_eq!(ok.metadata_reserved_bytes, 4096);
    assert_eq!(ok.num_data_granules(), 337);
  }

  // 2. Odd-length directories and tables verifying zero inter-table padding under the ABI.
  let ptr_size = size_of::<*mut u8>();
  for dirs in 1..=3usize {
    for &t in &[3usize, 65, 129, 193, 339] {
      let ml = MetadataLayout::new::<12>(t * 4096, dirs).expect("layout");
      let (dir_len, dir_bytes_each, links_off, pagemap_off) = ml.table_offsets();
      assert_eq!(dir_len, t.div_ceil(metas_per_granule(12)));
      assert_eq!(dir_bytes_each, dir_len * ptr_size);
      assert_eq!(links_off, dirs * dir_bytes_each);
      assert_eq!(pagemap_off, links_off + t * 8);
    }
  }

  // 3. Independent final granule-rounding boundary cases (off % G == 0 vs off % G > 0).
  #[cfg(target_pointer_width = "64")]
  {
    // E = 3, T = 992: dir_len = 16, dir = 384, links = 7936, pagemap = 3968, end = 12288 == 3 * 4096.
    let exact = MetadataLayout::new::<12>(992 * 4096, 3).unwrap();
    assert_eq!(exact.metadata_reserved_bytes, 3 * 4096);
    let over = MetadataLayout::new::<12>(993 * 4096, 3).unwrap();
    assert_eq!(over.metadata_reserved_bytes, 4 * 4096);
  }
  #[cfg(target_pointer_width = "32")]
  {
    // E = 3, T = 1008: dir_len = 16, dir = 192, links = 8064, pagemap = 4032, end = 12288 == 3 * 4096.
    let exact = MetadataLayout::new::<12>(1008 * 4096, 3).unwrap();
    assert_eq!(exact.metadata_reserved_bytes, 3 * 4096);
    let over = MetadataLayout::new::<12>(1009 * 4096, 3).unwrap();
    assert_eq!(over.metadata_reserved_bytes, 4 * 4096);
  }

  // 4. 63, 64, and 65 initial 1-granule Epoch chunks at 4 KiB (M = 64).
  for &(chunks, min_data) in &[(63usize, 64usize), (64, 65), (65, 67)] {
    let opts = EpochOptions::new()
      .with_chunk_size(4096)
      .with_initial_chunks(chunks);
    // 1 reserved granule for all three cases (T <= 68 -> end <= 16 + 68*12 = 832 <= 4096).
    let min_total = min_data + 1;
    assert_eq!(
      EpochCore::<12, true, true>::layout((min_total - 1) * 4096, opts).unwrap_err(),
      InitError::CapacityTooSmall
    );
    let ok =
      EpochCore::<12, true, true>::layout(min_total * 4096, opts).expect("min_total accepts");
    assert_eq!(ok.num_data_granules() as usize, min_data);
  }

  // 5. 28-bit representability boundary (MAX_GRANULES vs MAX_GRANULES + 1 / 2 TiB @ 4 KiB).
  #[cfg(target_pointer_width = "64")]
  {
    let max_ok = MetadataLayout::new::<12>((MAX_GRANULES as usize) * 4096, 1)
      .expect("MAX_GRANULES must succeed");
    assert!(max_ok.num_data_granules() < MAX_GRANULES);
    assert_eq!(
      MetadataLayout::new::<12>(((MAX_GRANULES as usize) + 1) * 4096, 1).unwrap_err(),
      InitError::ExceedsMaxGranules
    );
    assert_eq!(
      MetadataLayout::new::<12>(2usize << 40, 1).unwrap_err(),
      InitError::ExceedsMaxGranules
    );
  }
}

#[test]
fn c2_c4_epoch_init_fault_injection_rollbacks() {
  let opts = EpochOptions::new()
    .with_chunk_size(4096)
    .with_initial_chunks(3);

  for point in [
    FaultPoint::Reserved,
    FaultPoint::Acquired,
    FaultPoint::Validated,
  ] {
    for skip in 0..3 {
      let mut backing = make_backing::<12>(12, 0xA5);
      let (_region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);
      // SAFETY: fresh pool with exclusive directory 0.
      let res =
        unsafe { EpochCore::<12, true, true>::new_with_fault(&mut pool, opts, false, point, skip) };
      assert!(res.is_err(), "fault ({point:?}, {skip}) must fail init");
      pool.verify_invariants();
    }
  }
}

#[test]
fn c4_r63_r71_descriptor_lifo_rollback_and_generation_wrap() {
  // Pre-fill backing with non-zero bytes 0xA5 to prove ptr::write precedes any read on Fresh slots.
  let mut backing = make_backing::<12>(16, 0xA5);
  let (_region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);
  let opts = EpochOptions::new()
    .with_chunk_size(4096)
    .with_initial_chunks(0)
    .with_release_excess_chunks(true);

  // SAFETY: fresh pool with exclusive directory 0.
  let mut epoch =
    unsafe { EpochCore::<12, true, true>::new(&mut pool, opts, false) }.expect("epoch");
  assert_eq!(epoch.descriptors_mut().live_constructions, 0);

  let layout = Layout::from_size_align(64, 8).unwrap();
  // Create 3 distinct ordinary chunks (ids 0, 1, 2) by advancing epoch between allocations.
  let mut live = Vec::new();
  for _ in 0..3 {
    let b = epoch.allocate(&mut pool, layout).expect("alloc");
    let off = b.cast::<u8>().addr().get() - pool.root_addr();
    live.push(off);
    epoch.advance_epoch(&mut pool);
  }
  assert_eq!(epoch.descriptors_mut().live_constructions, 3);
  pool.verify_invariants();

  // Retire all 3 in order 0, 1, 2 -> LIFO free_head stack is 2 -> 1 -> 0.
  for off in live {
    // SAFETY: off is live and fits layout.
    unsafe { epoch.deallocate(&mut pool, off, layout) };
  }
  assert_eq!(epoch.descriptors_mut().allocation_state().2, 2);
  pool.verify_invariants();

  // Inject failures immediately after popping free_head (Reserved), after span acquisition
  // (Acquired), and after validation (Validated): MUST perform 0 Live constructions and
  // restore exact LIFO free_head == 2!
  for point in [
    FaultPoint::Reserved,
    FaultPoint::Acquired,
    FaultPoint::Validated,
  ] {
    let before_constructions = epoch.descriptors_mut().live_constructions;
    epoch.descriptors_mut().fail_at(point, 0);
    assert!(epoch.allocate(&mut pool, layout).is_err());
    assert_eq!(
      epoch.descriptors_mut().live_constructions,
      before_constructions,
      "rollback at {point:?} must construct 0 Live descriptors"
    );
    assert_eq!(
      epoch.descriptors_mut().allocation_state().2,
      2,
      "rollback at {point:?} must restore LIFO free_head == 2"
    );
    pool.verify_invariants();
  }

  // Next commit reuses id 2 FIRST, with exact 1 Live construction!
  let b2 = epoch.allocate(&mut pool, layout).expect("reuse id 2");
  let off2 = b2.cast::<u8>().addr().get() - pool.root_addr();
  assert_eq!(epoch.descriptors_mut().live_constructions, 4);
  assert_eq!(epoch.chunk_heads().0, Some(2));
  assert_eq!(epoch.descriptors_mut().allocation_state().2, 1);

  // Forced next_generation u64::MAX -> 0 -> 1 wraparound: zero safety dependence.
  epoch.set_next_generation(u64::MAX);
  epoch.advance_epoch(&mut pool);
  let b1 = epoch.allocate(&mut pool, layout).expect("gen u64::MAX");
  let off1 = b1.cast::<u8>().addr().get() - pool.root_addr();
  assert_eq!(epoch.chunk_heads().0, Some(1));
  assert_eq!(epoch.stats(&pool).active_generation(), u64::MAX);
  assert_eq!(epoch.stats(&pool).next_generation(), 0);

  epoch.advance_epoch(&mut pool);
  let b0 = epoch.allocate(&mut pool, layout).expect("gen 0");
  let off0 = b0.cast::<u8>().addr().get() - pool.root_addr();
  assert_eq!(epoch.chunk_heads().0, Some(0));
  assert_eq!(epoch.stats(&pool).active_generation(), 0);
  assert_eq!(epoch.stats(&pool).next_generation(), 1);

  // Clean up all live blocks across the generation wrap.
  for off in [off2, off1, off0] {
    // SAFETY: each offset is live and fits layout.
    unsafe { epoch.deallocate(&mut pool, off, layout) };
  }
  assert_eq!(epoch.epoch_region_live_allocs(), 0);
  pool.verify_invariants();
}

#[test]
fn c5_prefault_saturation_and_modeled_physical_purge() {
  // 1. PreFault::Bytes(usize::MAX) saturates cleanly without overflow.
  assert_eq!(bounded_prefault_end(4096, PreFault::None, 65536), 0);
  assert_eq!(bounded_prefault_end(4096, PreFault::All, 65536), 65536);
  assert_eq!(
    bounded_prefault_end(4096, PreFault::Bytes(usize::MAX), 65536),
    65536
  );
  assert_eq!(bounded_prefault_end(4096, PreFault::Bytes(0), 65536), 4096);

  // 2. Empty-range absolute rounding guard: [0x5000, 0x9000) @ os_page = 0x4000 -> 0 OS advice!
  let mut calls = Vec::new();
  let empty = run_physical_purge_with_advisor(
    [(0u32, 4u32)],
    0x5000,
    0x4000,
    0x4000,
    0,
    Some(0x4000),
    12,
    |addr, len| {
      calls.push((addr, len));
      Ok(())
    },
  );
  assert!(calls.is_empty());
  assert_eq!(empty.scanned_free_bytes(), 0x4000);
  assert_eq!(empty.advised_attempted_bytes(), 0);
  assert_eq!(empty.advised_succeeded_bytes(), 0);
  assert_eq!(empty.failed_bytes(), 0);
  assert_eq!(empty.skipped_bytes(), 0x4000);

  // 3. 4/16/64 KiB OS pages x weaker/equal/stronger granules + locked prefix + partial failure continuation.
  for &os_page in &[4096usize, 16384, 65536] {
    for &(page_shift, run_count) in &[(12u32, 64u32), (14, 16), (16, 8)] {
      let g = granule_size(page_shift);
      let usable_base = 0x10_0000usize;
      let data_base = usable_base + g;
      let data_len = run_count as usize * g * 4;
      let locked_len = os_page + g;
      let runs = [(0u32, run_count), (run_count * 2, run_count)];
      let mut idx = 0usize;
      let report = run_physical_purge_with_advisor(
        runs,
        data_base,
        data_len,
        usable_base,
        locked_len,
        Some(os_page),
        page_shift,
        |addr, len| {
          assert!(addr >= usable_base + locked_len);
          assert!(addr.is_multiple_of(os_page));
          assert!(len.is_multiple_of(os_page));
          assert!(len > 0);
          idx += 1;
          // Fail the first advice call, succeed on subsequent runs: must NOT abort!
          if idx == 1 { Err(()) } else { Ok(()) }
        },
      );
      assert_eq!(
        report.advised_attempted_bytes(),
        report.advised_succeeded_bytes() + report.failed_bytes()
      );
      assert_eq!(
        report.scanned_free_bytes(),
        report.advised_attempted_bytes() + report.skipped_bytes()
      );
      assert_eq!(report.scanned_free_bytes(), 2 * run_count as usize * g);
      assert!(report.advised_succeeded_bytes() > 0);
      assert!(report.failed_bytes() > 0);
    }
  }

  // 4. Unsupported backing (release_granularity == None) skips all scanned free bytes.
  let unsup = run_physical_purge_with_advisor(
    [(0u32, 4u32)],
    0x10_0000,
    0x10_0000,
    0x10_0000,
    0,
    None,
    12,
    |_, _| unreachable!("advisor must not run for unsupported backing"),
  );
  assert_eq!(unsup.scanned_free_bytes(), 4 * 4096);
  assert_eq!(unsup.skipped_bytes(), 4 * 4096);
  assert_eq!(unsup.advised_attempted_bytes(), 0);
}

#[cfg(all(feature = "std", target_os = "linux", not(miri)))]
#[test]
fn a_transparent_window_begins_at_a_huge_page() {
  const GRANULE: usize = 64 << 10;
  let huge = transparent::page_size();
  let map = |len| {
    let opts = MemoryOptions::new()
      .with_virtual_capacity(len)
      .with_huge_pages(HugePagePolicy::Transparent);
    Region::try_new(opts, GRANULE).unwrap()
  };
  // They live at the same time, or each could begin where the one before it was.
  let regions = [huge, huge + GRANULE, 2 * huge - GRANULE, 3 * huge].map(|len| (len, map(len)));
  for (len, region) in &regions {
    assert_eq!(region.usable_base.addr().get() % huge, 0, "{len} bytes");
    assert_eq!((region.raw_len, region.usable_len), (*len, *len));
  }

  // A shorter one has no room for a huge page.
  let short = map(huge - GRANULE);
  assert_eq!(
    (short.raw_len, short.usable_len),
    (huge - GRANULE, huge - GRANULE)
  );
}

#[test]
fn huge_page_policy_explicit_shift_validation() {
  const MAX_SHIFT: u8 = (usize::BITS - 2) as u8;
  const TOO_LARGE_SHIFT: u8 = (usize::BITS - 1) as u8;

  const P_4K: Option<HugePagePolicy> = HugePagePolicy::explicit_bytes(4096);
  const P_64K: Option<HugePagePolicy> = HugePagePolicy::explicit_bytes(64 * 1024);
  const P_2M: Option<HugePagePolicy> = HugePagePolicy::explicit_bytes(2 << 20);
  const P_32M: Option<HugePagePolicy> = HugePagePolicy::explicit_bytes(32 << 20);
  const P_1G: Option<HugePagePolicy> = HugePagePolicy::explicit_bytes(1 << 30);
  const P_MAX: Option<HugePagePolicy> = HugePagePolicy::explicit_bytes(1usize << MAX_SHIFT);

  assert_eq!(P_4K, Some(HugePagePolicy::ExplicitShift(12)));
  assert_eq!(P_64K, Some(HugePagePolicy::ExplicitShift(16)));
  assert_eq!(P_2M, Some(HugePagePolicy::ExplicitShift(21)));
  assert_eq!(P_32M, Some(HugePagePolicy::ExplicitShift(25)));
  assert_eq!(P_1G, Some(HugePagePolicy::ExplicitShift(30)));
  assert_eq!(P_MAX, Some(HugePagePolicy::ExplicitShift(MAX_SHIFT)));

  for invalid in [
    0usize,
    1,
    2048,
    4095,
    4097,
    6000,
    (1usize << 20) + 1,
    (isize::MAX as usize) + 1,
    usize::MAX,
  ] {
    assert_eq!(HugePagePolicy::explicit_bytes(invalid), None);
  }

  for valid in [12u8, 16, 21, 25, 30, MAX_SHIFT] {
    assert!(is_valid_explicit_shift(valid));
  }
  for invalid in [0u8, 11, TOO_LARGE_SHIFT, 63, 64, 255] {
    assert!(!is_valid_explicit_shift(invalid));
  }

  for shift in [0u8, 11, TOO_LARGE_SHIFT, 63, 255] {
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_huge_pages(HugePagePolicy::ExplicitShift(shift))
        .with_huge_page_fallback(HugePageFallback::Regular),
    );
    #[cfg(all(feature = "std", not(target_family = "wasm")))]
    assert_eq!(opts.validate::<16>(), Err(InitError::InvalidOptions));
    #[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
    assert_eq!(opts.validate::<16>(), Err(InitError::UnsupportedOption));
  }

  for shift in [12u8, 16, 21, 25, 30, MAX_SHIFT] {
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_huge_pages(HugePagePolicy::ExplicitShift(shift)),
    );
    #[cfg(all(feature = "std", not(target_family = "wasm")))]
    assert_eq!(opts.validate::<16>(), Ok(()));
    #[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
    assert_eq!(opts.validate::<16>(), Err(InitError::UnsupportedOption));
  }

  let heap_opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_huge_pages(HugePagePolicy::ExplicitShift(21)),
  );
  assert_eq!(
    heap_opts.validate::<16>(),
    Err(InitError::UnsupportedOption)
  );

  let slice_opts = Options::new()
    .with_memory(MemoryOptions::new().with_huge_pages(HugePagePolicy::ExplicitShift(21)));
  assert_eq!(
    slice_opts.validate_external_slice::<16>(),
    Err(InitError::UnsupportedOption)
  );
}

#[test]
fn composite_tlsf_test_fl14_rejection_and_fresh_span_rollback() {
  use core::alloc::Allocator;

  use super::{
    config::{DefaultSlabClasses, IntrusiveFreelist, SizeClassTable, TestTlsfFl14, TlsfProfile},
    local::{LocalHybridArena, LocalSlabTlsfArena, LocalTlsfEpochArena},
    options::{NoMetrics, ReturnError, TlsfOptions},
    tlsf::{CompositeTlsf, verify_composite_invariants},
  };

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  // On 64 KiB granules, a 16 KiB span rounds up to 64 KiB and exceeds TestTlsfFl14's limit.
  let bad_opts = Options::new()
    .with_tlsf(TlsfOptions::new().with_span_size(16 * 1024))
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
  let mut big = AlignedBacking::new(16 * 16, 0xA5);
  assert_eq!(
    LocalSlabTlsfArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      TestTlsfFl14,
      16,
      13,
      ReturnError,
      NoMetrics,
    >::try_from_slice(big.as_mut_slice(), bad_opts)
    .err(),
    Some(InitError::ExceedsProfileLimit)
  );
  assert_eq!(
    LocalTlsfEpochArena::<TestTlsfFl14, 16, true, true, ReturnError, NoMetrics>::try_from_slice(
      big.as_mut_slice(),
      bad_opts,
    )
    .err(),
    Some(InitError::ExceedsProfileLimit)
  );
  assert_eq!(
    LocalHybridArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      TestTlsfFl14,
      16,
      13,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_from_slice(big.as_mut_slice(), bad_opts)
    .err(),
    Some(InitError::ExceedsProfileLimit)
  );

  // On 4 KiB granules, 16 KiB (4 granules) is valid across all three composite arenas.
  let ok_opts = Options::new()
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(16 * 1024)
        .with_huge_direct_threshold(32 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096));
  let mut small = AlignedBacking::new(16, 0xA5);
  {
    let mut arena = LocalHybridArena::<
      Small4K,
      IntrusiveFreelist,
      TestTlsfFl14,
      12,
      11,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_from_slice(small.as_mut_slice(), ok_opts)
    .expect("16 KiB span on 4 KiB granule must succeed");
    let l = Layout::from_size_align(4096, 16).unwrap();
    let p = arena.allocate(l).expect("tlsf alloc");
    arena.verify_invariants();
    // SAFETY: p is live with l.
    unsafe { arena.deallocate(p.cast(), l) };
    arena.verify_invariants();
  }

  // Fresh-span fit failure and transaction fault injection must construct 0 Live descriptors
  // on rollback and leave both GranuleSpanPool and LIFO descriptor recycling clean.
  let mut backing = make_backing::<12>(20, 0xA5);
  let (_region, mut pool) = init_pool::<12>(backing.as_mut_slice(), 1);
  let tlsf_opts = TlsfOptions::new()
    .with_span_size(16 * 1024)
    .with_empty_span_cache_limit(0);
  // SAFETY: Directory 0 belongs exclusively to this fresh pool.
  let mut engine = unsafe {
    CompositeTlsf::<TestTlsfFl14, 12>::new(
      &pool,
      0,
      tlsf_opts,
      false,
      #[cfg(rarena_asan_poison)]
      false,
    )
  }
  .expect("composite tlsf init");
  assert_eq!(engine.descriptors_mut().live_constructions, 0);

  // Cycle one span and retire it so descriptor id 0 sits at the top of the LIFO free list.
  let l_fit = Layout::from_size_align(128, TestTlsfFl14::MIN_ALIGN).unwrap();
  let p0 = engine.allocate(&mut pool, l_fit, false).expect("span 0");
  assert_eq!(engine.descriptors_mut().live_constructions, 1);
  // SAFETY: p0 is live in this engine.
  unsafe { engine.deallocate(&mut pool, p0.cast::<u8>().addr().get()) };
  assert_eq!(engine.descriptors_mut().allocation_state().2, 0);
  // SAFETY: Engine and pool are exclusively owned.
  assert_eq!(unsafe { verify_composite_invariants(&engine, &pool) }, 0);

  // Requesting more than fits in a fresh 16 KiB span fails fit validation before commit_write.
  let too_big = Layout::from_size_align(16 * 1024, TestTlsfFl14::MIN_ALIGN).unwrap();
  assert!(engine.allocate(&mut pool, too_big, false).is_err());
  assert_eq!(engine.descriptors_mut().live_constructions, 1);
  assert_eq!(engine.descriptors_mut().allocation_state().2, 0);
  // SAFETY: Engine and pool remain consistent after fit-check rollback.
  assert_eq!(unsafe { verify_composite_invariants(&engine, &pool) }, 0);

  // Inject failures at Reserved, Acquired, and Validated: zero Live constructions on rollback.
  for point in [
    FaultPoint::Reserved,
    FaultPoint::Acquired,
    FaultPoint::Validated,
  ] {
    engine.descriptors_mut().fail_at(point, 0);
    assert!(engine.allocate(&mut pool, l_fit, false).is_err());
    assert_eq!(engine.descriptors_mut().live_constructions, 1);
    assert_eq!(engine.descriptors_mut().allocation_state().2, 0);
    // SAFETY: Engine and pool remain consistent after rollback.
    assert_eq!(unsafe { verify_composite_invariants(&engine, &pool) }, 0);
  }

  // Next successful acquisition reuses id 0 with exactly one Live construction.
  let p1 = engine
    .allocate(&mut pool, l_fit, false)
    .expect("reuse id 0");
  assert_eq!(engine.descriptors_mut().live_constructions, 2);
  // SAFETY: p1 is live in this engine.
  unsafe { engine.deallocate(&mut pool, p1.cast::<u8>().addr().get()) };
  // SAFETY: Engine and pool are clean after final deallocation.
  assert_eq!(unsafe { verify_composite_invariants(&engine, &pool) }, 0);
}

#[test]
fn minimum_backing_sizes_all_seven_arenas() {
  use core::alloc::Allocator;

  use super::{
    config::{DefaultTlsfProfile, IntrusiveFreelist, SizeClassTable, TlsfProfile},
    local::{
      LocalEpochArena, LocalHybridArena, LocalSlabArena, LocalSlabEpochArena, LocalSlabTlsfArena,
      LocalTlsfArena, LocalTlsfEpochArena,
    },
    options::{NoMetrics, ReturnError, TlsfOptions},
  };

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  let opts = Options::new()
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
  let l64 = Layout::from_size_align(64, 8).unwrap();

  // 1. Standalone LocalSlabArena (1 prefix + 1 meta + 1 slab page = 3 granules).
  {
    let mut too_small = AlignedBacking::new(2, 0);
    assert_eq!(
      LocalSlabArena::<Small4K, IntrusiveFreelist, 12, 11, ReturnError, NoMetrics>::try_from_slice(
        too_small.as_mut_slice(),
        opts,
      )
      .err(),
      Some(InitError::CapacityTooSmall)
    );
    let mut exact = AlignedBacking::new(3, 0);
    let arena =
      LocalSlabArena::<Small4K, IntrusiveFreelist, 12, 11, ReturnError, NoMetrics>::try_from_slice(
        exact.as_mut_slice(),
        opts,
      )
      .expect("slab exact min");
    let p = arena.allocate(l64).expect("slab alloc");
    // SAFETY: p is live with l64.
    unsafe { arena.deallocate(p.cast(), l64) };
  }

  // 2. Standalone LocalTlsfArena (MIN_ALIGN + tlsf_min_block_size: 48 B on 64-bit, 24 B on 32-bit).
  {
    #[repr(align(16))]
    struct MinBuf([MaybeUninit<u8>; 64]);
    let min_bytes =
      DefaultTlsfProfile::MIN_ALIGN + super::config::tlsf_min_block_size::<DefaultTlsfProfile>();
    let mut buf = MinBuf([MaybeUninit::uninit(); 64]);
    assert_eq!(
      LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
        &mut buf.0[..min_bytes - 1],
        opts,
      )
      .err(),
      Some(InitError::CapacityTooSmall)
    );
    let arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
      &mut buf.0[..min_bytes],
      opts,
    )
    .expect("tlsf exact min");
    let l1 = Layout::from_size_align(1, 1).unwrap();
    let p = arena.allocate(l1).expect("tlsf min alloc");
    // SAFETY: p is live with l1.
    unsafe { arena.deallocate(p.cast(), l1) };
  }

  // 3. Standalone LocalEpochArena (1 prefix + 1 meta + 1 initial chunk = 3 granules).
  {
    let mut too_small = AlignedBacking::new(2, 0);
    assert_eq!(
      LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_from_slice(
        too_small.as_mut_slice(),
        opts,
      )
      .err(),
      Some(InitError::CapacityTooSmall)
    );
    let mut exact = AlignedBacking::new(3, 0);
    let arena = LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_from_slice(
      exact.as_mut_slice(),
      opts,
    )
    .expect("epoch exact min");
    let p = arena.allocate(l64).expect("epoch alloc");
    // SAFETY: p is live with l64.
    unsafe { arena.deallocate(p.cast(), l64) };
  }

  // 4. Composite LocalSlabTlsfArena (1 prefix + 2 slab + 2 tlsf = 5 granules).
  {
    let mut too_small = AlignedBacking::new(4, 0);
    assert_eq!(
      LocalSlabTlsfArena::<
        Small4K,
        IntrusiveFreelist,
        DefaultTlsfProfile,
        12,
        11,
        ReturnError,
        NoMetrics,
      >::try_from_slice(too_small.as_mut_slice(), opts)
      .err(),
      Some(InitError::CapacityTooSmall)
    );
    let mut exact = AlignedBacking::new(5, 0);
    let mut arena = LocalSlabTlsfArena::<
      Small4K,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      ReturnError,
      NoMetrics,
    >::try_from_slice(exact.as_mut_slice(), opts)
    .expect("slab+tlsf exact min");
    let p = arena.allocate(l64).expect("slab+tlsf alloc");
    arena.verify_invariants();
    // SAFETY: p is live with l64.
    unsafe { arena.deallocate(p.cast(), l64) };
    arena.verify_invariants();
  }

  // 5. Composite LocalTlsfEpochArena (1 prefix + 2 tlsf + 2 epoch = 5 granules).
  {
    let mut too_small = AlignedBacking::new(4, 0);
    assert_eq!(
      LocalTlsfEpochArena::<DefaultTlsfProfile, 12, true, true, ReturnError, NoMetrics>::try_from_slice(
        too_small.as_mut_slice(),
        opts,
      )
      .err(),
      Some(InitError::CapacityTooSmall)
    );
    let mut exact = AlignedBacking::new(5, 0);
    let mut arena =
      LocalTlsfEpochArena::<DefaultTlsfProfile, 12, true, true, ReturnError, NoMetrics>::try_from_slice(
        exact.as_mut_slice(),
        opts,
      )
      .expect("tlsf+epoch exact min");
    let p = arena.allocate(l64).expect("tlsf+epoch alloc");
    arena.verify_invariants();
    // SAFETY: p is live with l64.
    unsafe { arena.deallocate(p.cast(), l64) };
    arena.verify_invariants();
  }

  // 6. Composite LocalSlabEpochArena (1 prefix + 2 slab + 2 epoch = 5 granules).
  {
    let mut too_small = AlignedBacking::new(4, 0);
    assert_eq!(
      LocalSlabEpochArena::<
        Small4K,
        IntrusiveFreelist,
        12,
        11,
        true,
        true,
        ReturnError,
        NoMetrics,
      >::try_from_slice(too_small.as_mut_slice(), opts)
      .err(),
      Some(InitError::CapacityTooSmall)
    );
    let mut exact = AlignedBacking::new(5, 0);
    let mut arena = LocalSlabEpochArena::<
      Small4K,
      IntrusiveFreelist,
      12,
      11,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_from_slice(exact.as_mut_slice(), opts)
    .expect("slab+epoch exact min");
    let p = arena.allocate(l64).expect("slab+epoch alloc");
    arena.verify_invariants();
    // SAFETY: p is live with l64.
    unsafe { arena.deallocate(p.cast(), l64) };
    arena.verify_invariants();
  }

  // 7. Composite LocalHybridArena (1 prefix + 2 slab + 2 tlsf + 2 epoch = 7 granules).
  {
    let mut too_small = AlignedBacking::new(6, 0);
    assert_eq!(
      LocalHybridArena::<
        Small4K,
        IntrusiveFreelist,
        DefaultTlsfProfile,
        12,
        11,
        true,
        true,
        ReturnError,
        NoMetrics,
      >::try_from_slice(too_small.as_mut_slice(), opts)
      .err(),
      Some(InitError::CapacityTooSmall)
    );
    let mut exact = AlignedBacking::new(7, 0);
    let mut arena = LocalHybridArena::<
      Small4K,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_from_slice(exact.as_mut_slice(), opts)
    .expect("hybrid exact min");
    let p = arena.allocate(l64).expect("hybrid primary alloc");
    let q = arena.epoch().allocate(l64).expect("hybrid epoch alloc");
    arena.verify_invariants();
    // SAFETY: p and q are live with l64.
    unsafe {
      arena.deallocate(p.cast(), l64);
      arena.epoch().deallocate(q.cast(), l64);
    }
    arena.verify_invariants();
  }
}

#[test]
fn an_arena_follows_its_configuration() {
  use core::alloc::Allocator;

  use super::{
    config::{Config, SlotTracker},
    engine::{Hybrid, SlabTlsf},
    local::LocalArena,
    options::{DetailedMetrics, NoMetrics, TlsfOptions},
  };

  // Names only what has no default.
  struct Plain;
  impl Config for Plain {
    type Engines = Hybrid;
    type Metrics = NoMetrics;
  }

  struct Records;
  impl Config for Records {
    type Engines = SlabTlsf;
    type Metrics = DetailedMetrics;
    const GRANULE_SHIFT: u32 = 12;
    const SIZE_CLASSES: &'static [usize] = &[48, 112, 256, 1024];
    const SLOT_TRACKER: SlotTracker = SlotTracker::Bitmap;
  }

  assert_eq!((Plain::GRANULE_SHIFT, Plain::SMALL_MAX_SHIFT), (16, 13));
  assert_eq!(Records::SMALL_MAX_SHIFT, 10);

  let small = Layout::from_size_align(40, 8).unwrap();
  let large = Layout::from_size_align(2000, 8).unwrap();
  let opts = |granule: usize| {
    Options::new()
      .with_epoch(EpochOptions::new().with_chunk_size(granule))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(granule)
          .with_huge_direct_threshold(2 * granule),
      )
  };

  let mut backing = make_backing::<16>(8, 0xA5);
  let arena = LocalArena::<Plain>::try_from_slice(backing.as_mut_slice(), opts(1 << 16)).unwrap();
  let block = arena.allocate(small).unwrap();
  let view = arena.epoch().allocate(small).unwrap();
  assert_eq!((block.len(), view.len()), (40, 40));
  let stats = arena.stats().unwrap();
  assert_eq!(stats.region_live_allocs(), 2);
  assert_eq!(stats.epoch().unwrap().epoch_region_live_allocs(), 1);
  assert!(stats.metrics().is_none());
  // SAFETY: Both blocks are live and fit their layout. Either view frees any block.
  unsafe {
    arena.deallocate(view.cast(), small);
    arena.epoch().deallocate(block.cast(), small);
  }
  assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);

  let mut backing = make_backing::<12>(8, 0xA5);
  let mut arena =
    LocalArena::<Records>::try_from_slice(backing.as_mut_slice(), opts(4096)).unwrap();
  let slot = arena.allocate(small).unwrap();
  let block = arena.allocate(large).unwrap();
  assert_eq!(slot.len(), 48);
  assert!(block.len() >= large.size());
  arena.verify_invariants();
  let stats = arena.stats().unwrap();
  assert_eq!(stats.slab().unwrap().live_slots(), 1);
  assert_eq!(stats.metrics().unwrap().alloc_count(), 2);
  assert!(stats.tlsf().is_some() && stats.epoch().is_none());
  // SAFETY: Both blocks are live and fit their layouts.
  unsafe {
    arena.deallocate(slot.cast(), small);
    arena.deallocate(block.cast(), large);
  }
  arena.verify_invariants();
}

#[test]
fn hybrid_cross_engine_shadow_fuzzer() {
  use core::alloc::Allocator;

  use super::{
    config::{BitmapTracker, DefaultTlsfProfile, FreeTracker, IntrusiveFreelist, SizeClassTable},
    local::LocalHybridArena,
    options::{DetailedMetrics, MetricsPolicy, NoMetrics, PurgeMode, ReturnError, TlsfOptions},
  };

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  #[derive(Clone, Copy)]
  struct Rng(u64);
  impl Rng {
    fn next(&mut self) -> u64 {
      self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
      let mut z = self.0;
      z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
      z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
      z ^ (z >> 31)
    }
  }

  struct LiveRec {
    ptr: core::ptr::NonNull<u8>,
    layout: Layout,
    phys_len: usize,
    seed: u8,
  }

  fn check_bytes(ptr: core::ptr::NonNull<u8>, len: usize, seed: u8) {
    // SAFETY: ptr is live over 0..len and initialized by write_pattern.
    let s = unsafe { core::slice::from_raw_parts(ptr.as_ptr(), len) };
    if cfg!(miri) {
      // Monotonic sample set: for every keep <= len, S(keep) is a subset of S(len).
      for (i, &b) in s.iter().enumerate().take(64) {
        assert_eq!(b, seed.wrapping_add(i as u8));
      }
      let mut i = 64usize;
      while i < len {
        assert_eq!(s[i], seed.wrapping_add(i as u8));
        i += 64;
      }
    } else {
      for (i, &b) in s.iter().enumerate() {
        assert_eq!(b, seed.wrapping_add(i as u8));
      }
    }
  }

  fn write_pattern(ptr: core::ptr::NonNull<u8>, len: usize, seed: u8) {
    // SAFETY: ptr is exclusively owned and writable over 0..len.
    let s = unsafe { core::slice::from_raw_parts_mut(ptr.as_ptr(), len) };
    if cfg!(miri) {
      for (i, b) in s.iter_mut().enumerate().take(64) {
        *b = seed.wrapping_add(i as u8);
      }
      let mut i = 64usize;
      while i < len {
        s[i] = seed.wrapping_add(i as u8);
        i += 64;
      }
    } else {
      for (i, b) in s.iter_mut().enumerate() {
        *b = seed.wrapping_add(i as u8);
      }
    }
  }

  fn check_zeroed(ptr: core::ptr::NonNull<u8>, len: usize) {
    // SAFETY: ptr is exclusively owned and initialized to zero over 0..len.
    let s = unsafe { core::slice::from_raw_parts(ptr.as_ptr(), len) };
    if cfg!(miri) && len > 256 {
      assert!(s[..64].iter().all(|&b| b == 0));
      let mut i = 64usize;
      while i < len - 64 {
        assert_eq!(s[i], 0);
        i += 64;
      }
      assert!(s[len - 64..].iter().all(|&b| b == 0));
    } else {
      assert!(s.iter().all(|&b| b == 0));
    }
  }

  fn pick_layout(rng: &mut Rng) -> Layout {
    let aligns = [1usize, 8, 16, 64, 256, 1024, 4096];
    let align = aligns[(rng.next() as usize) % aligns.len()];
    let size = match rng.next() % 10 {
      0 => 0,
      1..=3 => 1 + (rng.next() as usize % 2048),
      4..=6 => 2049 + (rng.next() as usize % 6144),
      _ => {
        let span = if cfg!(miri) { 4096 } else { 12_288 };
        8192 + (rng.next() as usize % span)
      }
    };
    Layout::from_size_align(size, align).unwrap()
  }

  fn run_fuzz<T: FreeTracker, M: MetricsPolicy>(seed: u64) {
    let mut backing = AlignedBacking::new(if cfg!(miri) { 32 } else { 64 }, 0xCC);
    let opts = Options::new()
      .with_memory(MemoryOptions::new().with_zero_on_free(true))
      .with_epoch(
        EpochOptions::new()
          .with_chunk_size(8192)
          .with_initial_chunks(1),
      )
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(16 * 1024)
          .with_huge_direct_threshold(8192)
          .with_empty_span_cache_limit(1),
      );
    let mut arena = LocalHybridArena::<
      Small4K,
      T,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      M,
    >::try_from_slice(backing.as_mut_slice(), opts)
    .expect("hybrid fuzz init");

    let mut rng = Rng(seed);
    let mut live: Vec<LiveRec> = Vec::new();
    let mut live_bytes = 0usize;
    let mut peak_bytes = 0usize;
    let mut alloc_count = 0u64;
    let mut dealloc_count = 0u64;
    let mut realloc_count = 0u64;
    let mut failed_count = 0u64;
    let mut bytes_requested = 0u64;

    let steps: usize = if cfg!(miri) { 48 } else { 1_000 };
    for step in 0..steps {
      let use_epoch = (rng.next() & 1) != 0;
      let op = rng.next() % 10;
      match op {
        0..=3 if live.len() < 48 => {
          let layout = pick_layout(&mut rng);
          let zeroed = (rng.next() & 1) != 0;
          let res = if use_epoch {
            if zeroed {
              arena.epoch().allocate_zeroed(layout)
            } else {
              arena.epoch().allocate(layout)
            }
          } else if zeroed {
            arena.allocate_zeroed(layout)
          } else {
            arena.allocate(layout)
          };
          match res {
            Ok(blk) => {
              assert!(blk.cast::<u8>().addr().get().is_multiple_of(layout.align()));
              assert!(blk.len() >= layout.size());
              if layout.size() > 0 {
                if zeroed {
                  check_zeroed(blk.cast(), blk.len());
                }
                let pat = (step as u8).wrapping_mul(31).wrapping_add(7);
                write_pattern(blk.cast(), layout.size(), pat);
                live_bytes += blk.len();
                peak_bytes = peak_bytes.max(live_bytes);
                alloc_count += 1;
                bytes_requested += layout.size() as u64;
                live.push(LiveRec {
                  ptr: blk.cast(),
                  layout,
                  phys_len: blk.len(),
                  seed: pat,
                });
              }
            }
            Err(_) => {
              assert!(layout.size() > 0);
              failed_count += 1;
            }
          }
        }
        4..=5 if !live.is_empty() => {
          let idx = (rng.next() as usize) % live.len();
          let rec = live.swap_remove(idx);
          check_bytes(rec.ptr, rec.layout.size(), rec.seed);
          // SAFETY: rec.ptr is live with rec.layout.
          unsafe {
            if use_epoch {
              arena.epoch().deallocate(rec.ptr, rec.layout);
            } else {
              arena.deallocate(rec.ptr, rec.layout);
            }
          }
          live_bytes -= rec.phys_len;
          dealloc_count += 1;
        }
        6..=7 if !live.is_empty() => {
          let idx = (rng.next() as usize) % live.len();
          let rec = &mut live[idx];
          check_bytes(rec.ptr, rec.layout.size(), rec.seed);
          let target = pick_layout(&mut rng);
          let old_fit_size = if rec.phys_len > rec.layout.size() && (rng.next() & 1) != 0 {
            rec.layout.size() + ((rng.next() as usize) % (rec.phys_len - rec.layout.size() + 1))
          } else {
            rec.layout.size()
          };
          let old_fit = Layout::from_size_align(old_fit_size, rec.layout.align()).unwrap();
          if target.size() >= old_fit.size() {
            let zeroed = (rng.next() & 1) != 0;
            // SAFETY: rec.ptr is live and old_fit fits inside rec.phys_len.
            let res = unsafe {
              if use_epoch {
                if zeroed {
                  arena.epoch().grow_zeroed(rec.ptr, old_fit, target)
                } else {
                  arena.epoch().grow(rec.ptr, old_fit, target)
                }
              } else if zeroed {
                arena.grow_zeroed(rec.ptr, old_fit, target)
              } else {
                arena.grow(rec.ptr, old_fit, target)
              }
            };
            match res {
              Ok(blk) => {
                assert!(blk.cast::<u8>().addr().get().is_multiple_of(target.align()));
                assert!(blk.len() >= target.size());
                check_bytes(blk.cast(), rec.layout.size(), rec.seed);
                if zeroed && blk.len() > old_fit.size() {
                  // SAFETY: grow_zeroed zeroes old_fit.size()..blk.len().
                  let tail_ptr = unsafe { blk.cast::<u8>().byte_add(old_fit.size()) };
                  check_zeroed(tail_ptr, blk.len() - old_fit.size());
                }
                let pat = (step as u8).wrapping_mul(17).wrapping_add(3);
                write_pattern(blk.cast(), target.size(), pat);
                live_bytes = live_bytes - rec.phys_len + blk.len();
                peak_bytes = peak_bytes.max(live_bytes);
                realloc_count += 1;
                bytes_requested += target.size() as u64;
                rec.ptr = blk.cast();
                rec.layout = target;
                rec.phys_len = blk.len();
                rec.seed = pat;
              }
              Err(_) => {
                check_bytes(rec.ptr, rec.layout.size(), rec.seed);
                failed_count += 1;
              }
            }
          } else {
            // SAFETY: rec.ptr is live and target.size() < old_fit.size().
            let res = unsafe {
              if use_epoch {
                arena.epoch().shrink(rec.ptr, old_fit, target)
              } else {
                arena.shrink(rec.ptr, old_fit, target)
              }
            };
            match res {
              Ok(blk) => {
                if target.size() == 0 {
                  assert_eq!(blk.len(), 0);
                  live_bytes -= rec.phys_len;
                  dealloc_count += 1;
                  live.swap_remove(idx);
                } else {
                  assert!(blk.cast::<u8>().addr().get().is_multiple_of(target.align()));
                  assert!(blk.len() >= target.size());
                  let keep = rec.layout.size().min(target.size());
                  check_bytes(blk.cast(), keep, rec.seed);
                  let pat = (step as u8).wrapping_mul(13).wrapping_add(5);
                  write_pattern(blk.cast(), target.size(), pat);
                  live_bytes = live_bytes - rec.phys_len + blk.len();
                  peak_bytes = peak_bytes.max(live_bytes);
                  realloc_count += 1;
                  bytes_requested += target.size() as u64;
                  rec.ptr = blk.cast();
                  rec.layout = target;
                  rec.phys_len = blk.len();
                  rec.seed = pat;
                }
              }
              Err(_) => {
                check_bytes(rec.ptr, rec.layout.size(), rec.seed);
                failed_count += 1;
              }
            }
          }
        }
        8 => match rng.next() % 5 {
          0 => arena.advance_epoch().unwrap(),
          1 => arena.reset_idle().unwrap(),
          2 => {
            let _ = arena.try_reset_all();
          }
          3 => {
            let _ = arena.purge(PurgeMode::ToPool).unwrap();
          }
          _ => {
            let lim = (rng.next() as usize) % 3;
            arena.set_slab_empty_page_cache_limit(lim).unwrap();
            arena.set_tlsf_empty_span_cache_limit(lim).unwrap();
          }
        },
        _ => {}
      }

      if !cfg!(miri) || op == 8 || step.is_multiple_of(8) {
        arena.verify_invariants();
      }
      let st = arena.stats().unwrap();
      assert_eq!(st.region_live_allocs(), live.len());
      if let Some(m) = st.metrics() {
        assert_eq!(m.live_returned_bytes(), live_bytes);
        assert_eq!(m.peak_live_returned_bytes(), peak_bytes);
        assert_eq!(m.alloc_count(), alloc_count);
        assert_eq!(m.dealloc_count(), dealloc_count);
        assert_eq!(m.realloc_count(), realloc_count);
        assert_eq!(m.failed_alloc_count(), failed_count);
        assert_eq!(m.bytes_requested_total(), bytes_requested);
      }
    }

    for rec in live.drain(..) {
      check_bytes(rec.ptr, rec.layout.size(), rec.seed);
      // SAFETY: rec.ptr is live with rec.layout.
      unsafe { arena.deallocate(rec.ptr, rec.layout) };
      live_bytes -= rec.phys_len;
      dealloc_count += 1;
    }
    assert_eq!(live_bytes, 0);
    let _ = arena.purge(PurgeMode::ToPool).unwrap();
    arena.try_reset_all().unwrap();
    arena.verify_invariants();
    let st = arena.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    if let Some(m) = st.metrics() {
      assert_eq!(m.live_returned_bytes(), 0);
      assert_eq!(m.dealloc_count(), dealloc_count);
    }
  }

  run_fuzz::<IntrusiveFreelist, DetailedMetrics>(0x5241_5245_4E41_0401);
  run_fuzz::<BitmapTracker, NoMetrics>(0x5241_5245_4E41_0402);
}

#[cfg(rarena_asan_poison)]
#[test]
fn hybrid_forgotten_arena_leaves_borrowed_slice_accessible() {
  use core::{alloc::Allocator, ptr};

  use super::{
    config::{DefaultTlsfProfile, IntrusiveFreelist, SizeClassTable},
    local::LocalHybridArena,
    options::{NoMetrics, ReturnError, TlsfOptions},
  };

  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
  }

  let mut backing = AlignedBacking::new(16, 0);
  {
    let opts = Options::new()
      .with_epoch(EpochOptions::new().with_chunk_size(4096))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(4096)
          .with_huge_direct_threshold(8192),
      );
    let arena = LocalHybridArena::<
      Small4K,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      12,
      11,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_from_slice(backing.as_mut_slice(), opts)
    .unwrap();
    let _slab = arena
      .allocate(Layout::from_size_align(64, 8).unwrap())
      .unwrap();
    let _huge = arena
      .allocate(Layout::from_size_align(8192, 4096).unwrap())
      .unwrap();
    let _epoch = arena
      .epoch()
      .allocate(Layout::from_size_align(128, 8).unwrap())
      .unwrap();
    core::mem::forget(Box::new(arena));
  }
  for (i, byte) in backing.as_mut_slice().iter_mut().enumerate() {
    // SAFETY: Exclusive borrow ended; querying shadow state reads no payload bytes.
    assert_eq!(
      unsafe { __asan_address_is_poisoned(ptr::from_ref(byte).cast()) },
      0,
      "borrowed byte {i} remained poisoned"
    );
    byte.write(i as u8);
  }
}

#[cfg(all(rarena_asan_poison, any(feature = "std", feature = "alloc")))]
#[test]
fn hybrid_owned_hugespan_poison_and_clean_drop() {
  use core::alloc::Allocator;

  use super::{
    config::{DefaultTlsfProfile, IntrusiveFreelist, SizeClassTable},
    local::LocalHybridArena,
    options::{NoMetrics, ReturnError, TlsfOptions},
  };

  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  struct Small4K;
  impl SizeClassTable for Small4K {
    const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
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
    );
  let arena = LocalHybridArena::<
    Small4K,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    ReturnError,
    NoMetrics,
  >::try_new(opts)
  .unwrap();

  let l2g = Layout::from_size_align(8192, 4096).unwrap();
  let l1g = Layout::from_size_align(4096, 4096).unwrap();
  let huge = arena.allocate(l2g).unwrap();
  let base = huge.cast::<u8>();
  // SAFETY: Querying ASan shadow state reads no uninitialized memory.
  unsafe {
    assert_eq!(__asan_address_is_poisoned(base.as_ptr()), 0);
    assert_eq!(__asan_address_is_poisoned(base.byte_add(4096).as_ptr()), 0);
    let shrunk = arena.shrink(base, l2g, l1g).unwrap();
    assert_eq!(shrunk.cast::<u8>(), base);
    assert_eq!(__asan_address_is_poisoned(base.as_ptr()), 0);
    assert_ne!(__asan_address_is_poisoned(base.byte_add(4096).as_ptr()), 0);
    let grown = arena.grow_zeroed(base, l1g, l2g).unwrap();
    assert_eq!(grown.cast::<u8>(), base);
    assert_eq!(__asan_address_is_poisoned(base.byte_add(4096).as_ptr()), 0);
    arena.deallocate(base, l2g);
    assert_ne!(__asan_address_is_poisoned(base.as_ptr()), 0);
  }
  drop(arena);
}
