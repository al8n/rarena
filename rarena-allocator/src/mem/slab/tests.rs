use core::{
  alloc::Layout,
  mem::{MaybeUninit, size_of},
};

use super::{
  super::{
    config::{
      BitmapTier, BitmapTracker, FreeTracker, GeometricClasses, IntrusiveFreelist,
      MIN_GUARANTEED_ALIGN, SizeClassTable, SlabConfigError, SlabTable, bitmap_data_origin,
      bitmap_l1_words, bitmap_tier, bitmap_words, build_lut_small, max_bitmap_slots, slot_align,
      slot_magic_mul, validate_slab_config,
    },
    granule::{FaultPoint, GranuleSpanPool, MetadataLayout},
    math::granule_size,
    options::SlabOptions,
    region::Region,
  },
  PageListState, SlabCore, SlabMeta,
};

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

fn make_slab<
  C: SizeClassTable,
  T: FreeTracker,
  const PAGE_SHIFT: u32,
  const SMALL_MAX_SHIFT: u32,
>(
  buf: &mut [MaybeUninit<u8>],
  opts: SlabOptions,
  zero_on_free: bool,
) -> (
  Region<'_>,
  GranuleSpanPool<PAGE_SHIFT, C, T, SMALL_MAX_SHIFT>,
  SlabCore<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>,
) {
  let mut region = Region::try_from_slice(buf, granule_size(PAGE_SHIFT)).expect("region");
  let layout =
    SlabCore::<C, T, PAGE_SHIFT, SMALL_MAX_SHIFT>::layout(region.usable_len).expect("slab layout");
  region
    .initialize(
      layout.metadata_reserved_bytes,
      super::super::MemoryOptions::new(),
    )
    .expect("init");
  // SAFETY: region's prefix is zeroed and aligned to granule_size(PAGE_SHIFT).
  let mut pool = unsafe {
    GranuleSpanPool::<PAGE_SHIFT, C, T, SMALL_MAX_SHIFT>::new(
      region.usable_base,
      layout,
      #[cfg(rarena_asan_poison)]
      false,
    )
  };
  // SAFETY: pool is fresh and exclusively paired with this SlabCore for its lifetime.
  let slab = unsafe {
    SlabCore::new(
      &mut pool,
      opts,
      zero_on_free,
      #[cfg(rarena_asan_poison)]
      false,
    )
    .expect("slab")
  };
  (region, pool, slab)
}

struct FourAndTwoSlots4K;
impl SizeClassTable for FourAndTwoSlots4K {
  const SLOTS: &'static [usize] = &[1024, 2048];
}

struct SparseCustom4K;
impl SizeClassTable for SparseCustom4K {
  const SLOTS: &'static [usize] = &[64, 512, 2048];
}

struct TierB4K;
impl SizeClassTable for TierB4K {
  const SLOTS: &'static [usize] = &[32, 64, 512, 2048];
}

#[test]
fn exact_bitmap_geometry_vectors_and_all_page_shifts() {
  // Exact bitmap slot capacity vectors across Tier A, Tier B, and Tier C.
  let cap_8k_64 = max_bitmap_slots(8 * 1024, 64, slot_align(64, 8 * 1024));
  assert_eq!(cap_8k_64, 127);
  assert_eq!(bitmap_tier(cap_8k_64), BitmapTier::TierB);
  assert_eq!(bitmap_data_origin(cap_8k_64, 64), Some(64));
  assert_eq!(64 + cap_8k_64 * 64, 8 * 1024);

  let cap_32k_8 = max_bitmap_slots(32 * 1024, 8, slot_align(8, 32 * 1024));
  assert_eq!(cap_32k_8, 4_032);
  assert_eq!(bitmap_tier(cap_32k_8), BitmapTier::TierB);
  assert_eq!(bitmap_words(cap_32k_8), 63);
  assert_eq!(bitmap_data_origin(cap_32k_8, 8), Some(504));

  // 65 slots would require a 16 B Tier B header and exceed 32 KiB.
  let cap_32k_504 = max_bitmap_slots(32 * 1024, 504, slot_align(504, 32 * 1024));
  assert_eq!(cap_32k_504, 64);
  assert_eq!(bitmap_tier(cap_32k_504), BitmapTier::TierA);
  assert_eq!(bitmap_data_origin(cap_32k_504, 8), Some(0));

  let cap_1m_4 = max_bitmap_slots(1024 * 1024, 4, slot_align(4, 1024 * 1024));
  assert_eq!(cap_1m_4, 254_078);
  assert_eq!(bitmap_tier(cap_1m_4), BitmapTier::TierC);
  assert_eq!(bitmap_words(cap_1m_4), 3_970);
  assert_eq!(bitmap_l1_words(cap_1m_4), 63);
  assert_eq!(bitmap_data_origin(cap_1m_4, 4), Some(32_264));
  assert_eq!(32_264 + cap_1m_4 * 4, 1024 * 1024);

  let sample_slots: &[usize] = &[
    4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 256, 504, 512, 1024, 2048, 4096, 8192, 65_536, 524_288,
  ];
  for page_shift in 12u32..=20 {
    let page_size = granule_size(page_shift);
    for &slot_size in sample_slots {
      if slot_size > page_size / 2 {
        continue;
      }
      let align = slot_align(slot_size, page_size);
      assert_eq!(align, slot_size.isolate_lowest_one().min(page_size));
      let cap = max_bitmap_slots(page_size, slot_size, align);
      assert!(
        cap >= 2,
        "PAGE_SHIFT={page_shift} slot={slot_size} cap={cap}"
      );
      let origin = bitmap_data_origin(cap, align).unwrap();
      assert_eq!(origin % align, 0);
      assert!(origin + cap * slot_size <= page_size);

      // Verify maximality up to the 262,144-slot Tier C ceiling.
      if cap < 262_144 {
        let next_origin = bitmap_data_origin(cap + 1, align).unwrap();
        assert!(
          next_origin + (cap + 1) * slot_size > page_size,
          "non-maximal cap={cap} for PAGE_SHIFT={page_shift} slot={slot_size}"
        );
      }

      let magic = slot_magic_mul(slot_size);
      let check_indices = [0usize, 1, 2, 63, 64, 65, cap / 2, cap - 2, cap - 1];
      for idx in check_indices {
        if idx < cap {
          let rel = (idx * slot_size) as u64;
          assert_eq!(((rel * magic) >> 40) as usize, idx);
        }
      }
    }
  }
}

#[test]
fn geometric_classes_waste_bounds_and_alignment_escalation() {
  assert_eq!(GeometricClasses::SLOTS.len(), 36);
  assert_eq!(GeometricClasses::SLOTS[0], 8);
  assert_eq!(GeometricClasses::SLOTS[35], 8192);

  let mut max_waste_1_8 = 0.0f64;
  let mut max_waste_9_64 = 0.0f64;
  let mut max_waste_65_8192 = 0.0f64;
  for size in 1usize..=8192 {
    let cls = SlabTable::<GeometricClasses, IntrusiveFreelist, 16, 13>::class_for(size, 1)
      .expect("class_for");
    let slot = GeometricClasses::SLOTS[cls];
    assert!(slot >= size);
    let over_req = (slot - size) as f64 / size as f64;
    if size <= 8 {
      max_waste_1_8 = max_waste_1_8.max(over_req);
    } else if size <= 64 {
      max_waste_9_64 = max_waste_9_64.max(over_req);
    } else {
      max_waste_65_8192 = max_waste_65_8192.max(over_req);
    }
  }
  assert!((max_waste_1_8 - 7.0).abs() < 1e-12);
  assert!((max_waste_9_64 - (7.0 / 9.0)).abs() < 1e-12);
  // Worst-case waste above 64 B occurs at 4,097 -> 5,120 (1,023 / 4,097 = 24.969%).
  assert!(max_waste_65_8192 <= 0.2497);
  assert!((max_waste_65_8192 - (1023.0 / 4097.0)).abs() < 1e-12);

  let c9_a16 = SlabTable::<GeometricClasses, IntrusiveFreelist, 16, 13>::class_for(9, 16).unwrap();
  assert_eq!(GeometricClasses::SLOTS[c9_a16], 16);
  let c17_a16 =
    SlabTable::<GeometricClasses, IntrusiveFreelist, 16, 13>::class_for(17, 16).unwrap();
  assert_eq!(GeometricClasses::SLOTS[c17_a16], 32);
  let c80_a64 =
    SlabTable::<GeometricClasses, IntrusiveFreelist, 16, 13>::class_for(80, 64).unwrap();
  assert_eq!(GeometricClasses::SLOTS[c80_a64], 128);
  assert!(SlabTable::<GeometricClasses, IntrusiveFreelist, 16, 13>::class_for(8193, 8).is_none());
  assert!(
    SlabTable::<GeometricClasses, IntrusiveFreelist, 16, 13>::class_for(64, 16_384).is_none()
  );
  assert!(SlabTable::<GeometricClasses, IntrusiveFreelist, 16, 13>::class_for(0, 8).is_none());
}

#[test]
fn custom_sparse_lut_and_validator_rejections() {
  let lut = build_lut_small::<SparseCustom4K>();
  assert_eq!(lut[0], u8::MAX);
  for (k, &actual) in lut.iter().enumerate().skip(1) {
    let req = k * MIN_GUARANTEED_ALIGN;
    let expected = if req <= 64 {
      0u8
    } else if req <= 512 {
      1u8
    } else if req <= 2048 {
      2u8
    } else {
      u8::MAX
    };
    assert_eq!(actual, expected, "k={k} req={req}");
  }

  assert_eq!(
    SlabTable::<SparseCustom4K, BitmapTracker, 12, 11>::class_for(1, 1),
    Some(0)
  );
  assert_eq!(
    SlabTable::<SparseCustom4K, BitmapTracker, 12, 11>::class_for(65, 8),
    Some(1)
  );
  assert_eq!(
    SlabTable::<SparseCustom4K, BitmapTracker, 12, 11>::class_for(64, 256),
    Some(1)
  );
  assert_eq!(
    SlabTable::<SparseCustom4K, BitmapTracker, 12, 11>::class_for(64, 1024),
    Some(2)
  );
  assert_eq!(
    SlabTable::<SparseCustom4K, BitmapTracker, 12, 11>::class_for(2049, 8),
    None
  );

  struct EmptyTable;
  impl SizeClassTable for EmptyTable {
    const SLOTS: &'static [usize] = &[];
  }
  struct TooManyClasses;
  impl SizeClassTable for TooManyClasses {
    const SLOTS: &'static [usize] = &[
      8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168,
      176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 288, 296, 304, 312,
      320, 328, 336, 344, 352, 360, 368, 376, 384, 392, 400, 408, 416, 424, 432, 440, 448, 456,
      464, 472, 480, 488, 496, 504, 512, 1024,
    ];
  }
  struct NotStrictlyIncreasing;
  impl SizeClassTable for NotStrictlyIncreasing {
    const SLOTS: &'static [usize] = &[64, 64, 2048];
  }
  struct BelowWordSize;
  impl SizeClassTable for BelowWordSize {
    const SLOTS: &'static [usize] = &[2, 2048];
  }
  struct BadAlignMultiple;
  impl SizeClassTable for BadAlignMultiple {
    const SLOTS: &'static [usize] = &[size_of::<usize>() + 1, 2048];
  }
  struct BadLastSlot;
  impl SizeClassTable for BadLastSlot {
    const SLOTS: &'static [usize] = &[64, 1024];
  }

  assert_eq!(
    validate_slab_config::<SparseCustom4K, IntrusiveFreelist, 11, 10>(),
    Err(SlabConfigError::InvalidPageShift)
  );
  assert_eq!(
    validate_slab_config::<SparseCustom4K, IntrusiveFreelist, 21, 11>(),
    Err(SlabConfigError::InvalidPageShift)
  );
  assert_eq!(
    validate_slab_config::<SparseCustom4K, IntrusiveFreelist, 12, 12>(),
    Err(SlabConfigError::InvalidSmallMaxShift)
  );
  assert_eq!(
    validate_slab_config::<SparseCustom4K, IntrusiveFreelist, 12, 3>(),
    Err(SlabConfigError::InvalidSmallMaxShift)
  );
  assert_eq!(
    validate_slab_config::<EmptyTable, IntrusiveFreelist, 12, 11>(),
    Err(SlabConfigError::InvalidClassCount)
  );
  assert_eq!(
    validate_slab_config::<TooManyClasses, IntrusiveFreelist, 12, 10>(),
    Err(SlabConfigError::InvalidClassCount)
  );
  assert_eq!(
    validate_slab_config::<NotStrictlyIncreasing, IntrusiveFreelist, 12, 11>(),
    Err(SlabConfigError::SlotsNotStrictlyIncreasing)
  );
  assert_eq!(
    validate_slab_config::<BelowWordSize, IntrusiveFreelist, 12, 11>(),
    Err(SlabConfigError::SlotBelowWordSize)
  );
  assert_eq!(
    validate_slab_config::<BadAlignMultiple, IntrusiveFreelist, 12, 11>(),
    Err(SlabConfigError::SlotNotAlignedMultiple)
  );
  assert_eq!(
    validate_slab_config::<BadLastSlot, IntrusiveFreelist, 12, 11>(),
    Err(SlabConfigError::LastSlotMismatch)
  );
}

fn run_4_slot_and_2_slot_bijection<T: FreeTracker>() {
  let mut backing = AlignedBacking::new(64 * 1024, 0xCC);
  let (_region, mut pool, mut slab) = make_slab::<FourAndTwoSlots4K, T, 12, 11>(
    backing.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(2),
    false,
  );
  slab.verify_invariants(&pool);

  let l1024 = Layout::from_size_align(1024, 8).unwrap();
  let mut ptrs = Vec::new();

  let p0 = slab.allocate(&mut pool, l1024, false).unwrap();
  assert_eq!(p0.len(), 1024);
  ptrs.push(p0);
  slab.verify_invariants(&pool);
  let st = slab.stats();
  assert_eq!(
    (
      st.partial_pages(),
      st.full_pages(),
      st.empty_cached_pages(),
      st.live_slots()
    ),
    (1, 0, 0, 1)
  );

  for expected_used in 2usize..=3 {
    let p = slab.allocate(&mut pool, l1024, false).unwrap();
    ptrs.push(p);
    slab.verify_invariants(&pool);
    let st = slab.stats();
    assert_eq!(
      (
        st.partial_pages(),
        st.full_pages(),
        st.empty_cached_pages(),
        st.live_slots()
      ),
      (1, 0, 0, expected_used)
    );
  }

  let p3 = slab.allocate(&mut pool, l1024, false).unwrap();
  ptrs.push(p3);
  slab.verify_invariants(&pool);
  let st = slab.stats();
  assert_eq!(
    (
      st.partial_pages(),
      st.full_pages(),
      st.empty_cached_pages(),
      st.live_slots()
    ),
    (0, 1, 0, 4)
  );

  let last = ptrs.pop().unwrap();
  // SAFETY: last is live from slab.
  unsafe { slab.deallocate_addr(&mut pool, last.cast::<u8>().addr().get()) };
  slab.verify_invariants(&pool);
  let st = slab.stats();
  assert_eq!(
    (
      st.partial_pages(),
      st.full_pages(),
      st.empty_cached_pages(),
      st.live_slots()
    ),
    (1, 0, 0, 3)
  );

  for expected_used in [2usize, 1] {
    let p = ptrs.pop().unwrap();
    // SAFETY: p is live from slab.
    unsafe { slab.deallocate_addr(&mut pool, p.cast::<u8>().addr().get()) };
    slab.verify_invariants(&pool);
    let st = slab.stats();
    assert_eq!(
      (
        st.partial_pages(),
        st.full_pages(),
        st.empty_cached_pages(),
        st.live_slots()
      ),
      (1, 0, 0, expected_used)
    );
  }

  let p = ptrs.pop().unwrap();
  // SAFETY: p is live from slab.
  unsafe { slab.deallocate_addr(&mut pool, p.cast::<u8>().addr().get()) };
  slab.verify_invariants(&pool);
  let st = slab.stats();
  assert_eq!(
    (
      st.partial_pages(),
      st.full_pages(),
      st.empty_cached_pages(),
      st.live_slots()
    ),
    (0, 0, 1, 0)
  );

  // Minimum 2-slot capacity exercises mutual exclusion between cap - 1 and 0 transitions.
  let l2048 = Layout::from_size_align(2048, 8).unwrap();
  let a = slab.allocate(&mut pool, l2048, false).unwrap();
  slab.verify_invariants(&pool);
  assert_eq!(
    (slab.stats().partial_pages(), slab.stats().full_pages()),
    (1, 0)
  );
  let b = slab.allocate(&mut pool, l2048, false).unwrap();
  slab.verify_invariants(&pool);
  assert_eq!(
    (slab.stats().partial_pages(), slab.stats().full_pages()),
    (0, 1)
  );
  // SAFETY: a and b are live slots from slab.
  unsafe {
    slab.deallocate_addr(&mut pool, a.cast::<u8>().addr().get());
    slab.verify_invariants(&pool);
    assert_eq!(
      (slab.stats().partial_pages(), slab.stats().full_pages()),
      (1, 0)
    );
    slab.deallocate_addr(&mut pool, b.cast::<u8>().addr().get());
    slab.verify_invariants(&pool);
    assert_eq!(
      (
        slab.stats().partial_pages(),
        slab.stats().full_pages(),
        slab.stats().empty_cached_pages()
      ),
      (0, 0, 2)
    );
  }
}

#[test]
fn four_slot_and_two_slot_bijection_freelist_and_bitmap() {
  run_4_slot_and_2_slot_bijection::<IntrusiveFreelist>();
  run_4_slot_and_2_slot_bijection::<BitmapTracker>();
}

#[test]
fn bitmap_tier_b_and_tier_c_full_lifecycle() {
  let mut backing = AlignedBacking::new(64 * 1024, 0x5A);
  let (_region, mut pool, mut slab) = make_slab::<TierB4K, BitmapTracker, 12, 11>(
    backing.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(1),
    true,
  );
  let l32 = Layout::from_size_align(32, 8).unwrap();
  let cap = max_bitmap_slots(4096, 32, 32);
  assert_eq!(cap, 127);
  let mut ptrs = Vec::with_capacity(cap);
  for i in 0..cap {
    let p = slab.allocate(&mut pool, l32, true).unwrap();
    assert_eq!(p.len(), 32);
    // SAFETY: p is exclusively owned over 0..32 and zeroed.
    unsafe {
      assert_eq!(p.cast::<u64>().as_ptr().read(), 0);
      p.cast::<u64>().as_ptr().write(i as u64 ^ 0xDEAD_BEEF);
    }
    ptrs.push(p);
  }
  slab.verify_invariants(&pool);
  assert_eq!(slab.stats().full_pages(), 1);
  assert_eq!(slab.stats().partial_pages(), 0);

  for i in (1..cap).step_by(2) {
    // SAFETY: ptrs[i] is live.
    unsafe { slab.deallocate_addr(&mut pool, ptrs[i].cast::<u8>().addr().get()) };
  }
  slab.verify_invariants(&pool);
  assert_eq!(slab.stats().partial_pages(), 1);
  for i in (1..cap).step_by(2) {
    let p = slab.allocate(&mut pool, l32, false).unwrap();
    // SAFETY: p was scrubbed on dealloc and BitmapTracker does not overwrite payload.
    unsafe {
      assert_eq!(p.cast::<u64>().as_ptr().read(), 0);
      p.cast::<u64>().as_ptr().write(i as u64 ^ 0x1234_5678);
    }
    ptrs[i] = p;
  }
  slab.verify_invariants(&pool);
  assert_eq!(slab.stats().full_pages(), 1);
  for p in ptrs.drain(..) {
    // SAFETY: p is live.
    unsafe { slab.deallocate_addr(&mut pool, p.cast::<u8>().addr().get()) };
  }
  slab.verify_invariants(&pool);
  assert_eq!(slab.stats().empty_cached_pages(), 1);

  let mut backing64 = AlignedBacking::new(512 * 1024, 0xA5);
  let (_region64, mut pool64, mut slab64) = make_slab::<GeometricClasses, BitmapTracker, 16, 13>(
    backing64.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(1),
    false,
  );
  let cap_c = max_bitmap_slots(65_536, 8, 8);
  assert_eq!(bitmap_tier(cap_c), BitmapTier::TierC);
  let l8 = Layout::from_size_align(8, 8).unwrap();
  // Bound Tier C slot count under Miri to three leaf words while filling the full page natively.
  let target_slots = if cfg!(miri) { 140 } else { cap_c };
  let mut c_ptrs = Vec::with_capacity(target_slots);
  for i in 0..target_slots {
    let p = slab64.allocate(&mut pool64, l8, false).unwrap();
    assert_eq!(p.len(), 8);
    // SAFETY: p is live over 0..8 aligned to 8.
    unsafe { p.cast::<u64>().as_ptr().write((i as u64).wrapping_mul(17)) };
    c_ptrs.push(p);
  }
  slab64.verify_invariants(&pool64);
  if !cfg!(miri) {
    assert_eq!(slab64.stats().full_pages(), 1);
  }
  for (i, p) in c_ptrs.iter().enumerate() {
    // SAFETY: p is still live with its written u64.
    assert_eq!(
      unsafe { p.cast::<u64>().as_ptr().read() },
      (i as u64).wrapping_mul(17)
    );
  }
  for p in c_ptrs.drain(..) {
    // SAFETY: p is live.
    unsafe { slab64.deallocate_addr(&mut pool64, p.cast::<u8>().addr().get()) };
  }
  slab64.verify_invariants(&pool64);
  assert_eq!(slab64.stats().empty_cached_pages(), 1);
  assert_eq!(slab64.purge_to_pool(&mut pool64), 65_536);
  slab64.verify_invariants(&pool64);
}

#[test]
fn slab_descriptor_rollback_zero_live_constructions_and_lifo_reuse() {
  let mut backing = AlignedBacking::new(64 * 1024, 0xEE);
  let (_region, mut pool, mut slab) = make_slab::<FourAndTwoSlots4K, IntrusiveFreelist, 12, 11>(
    backing.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(0),
    false,
  );
  let l2048 = Layout::from_size_align(2048, 8).unwrap();
  let initial_free = pool.free_granule_count();

  for point in [
    FaultPoint::Reserved,
    FaultPoint::Acquired,
    FaultPoint::Validated,
  ] {
    slab.descriptors.fail_at(point, 0);
    assert!(slab.allocate(&mut pool, l2048, false).is_err());
    assert_eq!(slab.descriptors.live_constructions, 0);
    assert_eq!(slab.descriptors.allocation_state().0, 0);
    assert_eq!(pool.free_granule_count(), initial_free);
    slab.verify_invariants(&pool);
  }

  let mut held = Vec::new();
  for _ in 0..3 {
    let a = slab.allocate(&mut pool, l2048, false).unwrap();
    let b = slab.allocate(&mut pool, l2048, false).unwrap();
    held.push((a, b));
  }
  assert_eq!(slab.descriptors.live_constructions, 3);
  for (a, b) in held.drain(..) {
    // SAFETY: a and b are live slots.
    unsafe {
      slab.deallocate_addr(&mut pool, a.cast::<u8>().addr().get());
      slab.deallocate_addr(&mut pool, b.cast::<u8>().addr().get());
    }
  }
  slab.verify_invariants(&pool);
  let (_, _, free_head_before, _) = slab.descriptors.allocation_state();
  assert_eq!(free_head_before, 2);

  for point in [
    FaultPoint::Reserved,
    FaultPoint::Acquired,
    FaultPoint::Validated,
  ] {
    slab.descriptors.fail_at(point, 0);
    assert!(slab.allocate(&mut pool, l2048, false).is_err());
    assert_eq!(slab.descriptors.live_constructions, 3);
    assert_eq!(slab.descriptors.allocation_state().2, 2);
    slab.verify_invariants(&pool);
  }

  let p = slab.allocate(&mut pool, l2048, false).unwrap();
  assert_eq!(slab.descriptors.live_constructions, 4);
  assert_eq!(slab.descriptors.allocation_state().2, 1);
  // SAFETY: p is live.
  unsafe { slab.deallocate_addr(&mut pool, p.cast::<u8>().addr().get()) };
  slab.verify_invariants(&pool);
}

#[test]
fn cache_drain_reuse_and_limit_reduction() {
  let mut backing = AlignedBacking::new(64 * 1024, 0x00);
  let (_region, mut pool, mut slab) = make_slab::<FourAndTwoSlots4K, BitmapTracker, 12, 11>(
    backing.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(3),
    false,
  );
  let l2048 = Layout::from_size_align(2048, 8).unwrap();

  let mut slots = Vec::new();
  for _ in 0..6 {
    slots.push(slab.allocate(&mut pool, l2048, false).unwrap());
  }
  assert_eq!(slab.stats().full_pages(), 3);
  slab.verify_invariants(&pool);

  for s in slots.drain(..) {
    // SAFETY: s is live.
    unsafe { slab.deallocate_addr(&mut pool, s.cast::<u8>().addr().get()) };
  }
  assert_eq!(slab.stats().empty_cached_pages(), 3);
  let free_before_trim = pool.free_granule_count();

  slab.set_empty_page_cache_limit(&mut pool, 1);
  slab.verify_invariants(&pool);
  assert_eq!(slab.stats().empty_cached_pages(), 1);
  assert_eq!(slab.stats().empty_page_cache_limit(), 1);
  assert_eq!(pool.free_granule_count(), free_before_trim + 2);

  let free_before_reuse = pool.free_granule_count();
  let reused = slab.allocate(&mut pool, l2048, false).unwrap();
  assert_eq!(pool.free_granule_count(), free_before_reuse);
  assert_eq!(slab.stats().empty_cached_pages(), 0);
  assert_eq!(slab.stats().partial_pages(), 1);
  // SAFETY: reused is live.
  unsafe { slab.deallocate_addr(&mut pool, reused.cast::<u8>().addr().get()) };
  assert_eq!(slab.stats().empty_cached_pages(), 1);

  assert_eq!(slab.purge_to_pool(&mut pool), 4096);
  assert_eq!(slab.purge_to_pool(&mut pool), 0);
  assert_eq!(slab.stats().empty_cached_pages(), 0);
  slab.verify_invariants(&pool);
  assert_eq!(slab.descriptors.live_constructions, 3);

  let tiny = MetadataLayout::new::<12>(8192, 1).unwrap();
  assert_eq!(tiny.num_data_granules(), 1);
  assert!(SlabCore::<FourAndTwoSlots4K, IntrusiveFreelist, 12, 11>::layout(8192).is_err());
  assert_eq!(size_of::<SlabMeta>(), 64);
  assert_eq!(PageListState::Partial as u8, 0);
}

#[cfg(rarena_asan_poison)]
#[test]
fn slab_forgotten_borrowed_arena_leaves_every_byte_accessible() {
  use super::super::{LocalSlabArena, Options};
  use core::{alloc::Allocator, ptr};

  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  fn check_borrowed<T: FreeTracker>() {
    let mut backing = AlignedBacking::new(32 * 1024, 0x11);
    {
      let arena = LocalSlabArena::<TierB4K, T, 12, 11>::try_from_slice(
        backing.as_mut_slice(),
        Options::new(),
      )
      .unwrap();
      let p = arena
        .allocate(Layout::from_size_align(32, 8).unwrap())
        .unwrap();
      // SAFETY: p is live with 32 bytes.
      unsafe { p.cast::<u8>().as_ptr().write_bytes(0x77, 32) };
      core::mem::forget(Box::new(arena));
    }
    for (i, byte) in backing.as_mut_slice().iter_mut().enumerate() {
      // SAFETY: borrow has ended; shadow query does not read underlying bytes.
      let state = unsafe { __asan_address_is_poisoned(ptr::from_ref(byte).cast()) };
      assert_eq!(state, 0, "borrowed slab byte {i} remained poisoned");
      byte.write((i & 0xFF) as u8);
    }
  }

  check_borrowed::<IntrusiveFreelist>();
  check_borrowed::<BitmapTracker>();
}

#[cfg(all(rarena_asan_poison, any(feature = "std", feature = "alloc")))]
#[test]
fn slab_owned_storage_slot_uaf_and_redzone_poisoned_until_clean_drop() {
  use super::super::{BackingKind, LocalSlabArena, MemoryOptions, Options, PurgeMode};
  use core::alloc::Allocator;

  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  fn check_owned<T: FreeTracker>(expect_header_redzone: bool) {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(64 * 1024),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(1));
    let arena = LocalSlabArena::<TierB4K, T, 12, 11>::try_new(opts).unwrap();
    let l32 = Layout::from_size_align(32, 8).unwrap();
    let blk = arena.allocate(l32).unwrap();
    let ptr = blk.cast::<u8>();
    // SAFETY: shadow queries inspect shadow memory without dereferencing user memory.
    unsafe {
      assert_eq!(__asan_address_is_poisoned(ptr.as_ptr()), 0);
      assert_eq!(__asan_address_is_poisoned(ptr.byte_add(31).as_ptr()), 0);
      // Adjacent unallocated slot acts as a cross-slot overrun redzone.
      assert_ne!(__asan_address_is_poisoned(ptr.byte_add(32).as_ptr()), 0);
      if expect_header_redzone {
        // Tier B bitmap header before slot 0 is poisoned.
        assert_ne!(__asan_address_is_poisoned(ptr.byte_sub(1).as_ptr()), 0);
      }
      arena.deallocate(ptr, l32);
      assert_ne!(__asan_address_is_poisoned(ptr.as_ptr()), 0);
      assert_ne!(__asan_address_is_poisoned(ptr.byte_add(31).as_ptr()), 0);
      let rep = arena.purge(PurgeMode::ToPool).unwrap();
      assert_eq!(rep.returned_to_pool_bytes(), 4096);
      // Free granules stay poisoned inside GranuleSpanPool until reallocated or dropped cleanly.
      assert_ne!(__asan_address_is_poisoned(ptr.as_ptr()), 0);
      let blk2 = arena.allocate(l32).unwrap();
      let ptr2 = blk2.cast::<u8>();
      assert_eq!(__asan_address_is_poisoned(ptr2.as_ptr()), 0);
      arena.deallocate(ptr2, l32);
      assert_ne!(__asan_address_is_poisoned(ptr2.as_ptr()), 0);
    }
    drop(arena);
  }

  check_owned::<IntrusiveFreelist>(false);
  check_owned::<BitmapTracker>(true);
}

#[cfg(all(rarena_asan_poison, any(feature = "std", feature = "alloc")))]
#[test]
fn slab_poison_fresh_page_respects_sub_8_byte_slot_granules() {
  use super::super::config::ClassGeom;
  use super::{poison_fresh_page, restore};
  use core::ptr::NonNull;

  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  let mut backing = AlignedBacking::new(4096, 0);
  let page_base = NonNull::new(backing.as_mut_slice().as_mut_ptr().cast::<u8>()).unwrap();

  struct Case {
    slot_size: u32,
    slot_align: u32,
    slot_cap: u32,
    data_origin: u32,
    tier: BitmapTier,
    unpoisoned: core::ops::Range<usize>,
  }

  let cases = [
    Case {
      slot_size: 32,
      slot_align: 32,
      slot_cap: 127,
      data_origin: 32,
      tier: BitmapTier::TierB,
      unpoisoned: 0..0,
    },
    Case {
      slot_size: 12,
      slot_align: 4,
      slot_cap: 337,
      data_origin: 48,
      tier: BitmapTier::TierB,
      unpoisoned: 48..4096,
    },
    Case {
      slot_size: 12,
      slot_align: 4,
      slot_cap: 335,
      data_origin: 48,
      tier: BitmapTier::TierB,
      unpoisoned: 48..4072,
    },
    Case {
      slot_size: 12,
      slot_align: 4,
      slot_cap: 341,
      data_origin: 0,
      tier: BitmapTier::TierA,
      unpoisoned: 0..4096,
    },
    Case {
      slot_size: 28,
      slot_align: 4,
      slot_cap: 146,
      data_origin: 0,
      tier: BitmapTier::TierA,
      unpoisoned: 0..4088,
    },
  ];

  for case in cases {
    let geom = ClassGeom {
      slot_size: case.slot_size,
      slot_align: case.slot_align,
      slot_cap: case.slot_cap,
      data_origin: case.data_origin,
      magic_mul: 0,
      lut_start: 0,
      lut_end: 0,
      l1_words: 0,
      tier: case.tier,
    };
    // SAFETY: `backing` is exclusively owned, 4096-byte aligned, and restored after each case.
    unsafe {
      poison_fresh_page(page_base, geom, 4096);
      for off in 0..4096 {
        let is_poisoned = __asan_address_is_poisoned(page_base.byte_add(off).as_ptr()) != 0;
        let expect_poisoned = !case.unpoisoned.contains(&off);
        assert_eq!(
          is_poisoned, expect_poisoned,
          "slot_size={} cap={} origin={} off={off}",
          case.slot_size, case.slot_cap, case.data_origin
        );
      }
      restore(page_base, 4096);
    }
  }
}

#[cfg(all(
  target_pointer_width = "32",
  rarena_asan_poison,
  any(feature = "std", feature = "alloc")
))]
#[test]
fn slab_owned_32bit_odd_4b_classes_remain_accessible_under_asan() {
  use super::super::{
    BackingKind, DefaultSlabClasses, LocalSlabArena, MemoryOptions, Options, PurgeMode,
  };
  use core::alloc::Allocator;

  fn check<T: FreeTracker>() {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(512 * 1024)
          .with_zero_on_free(true),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(1));
    let arena = LocalSlabArena::<DefaultSlabClasses, T, 15, 13>::try_new(opts).unwrap();
    for size in [4usize, 12, 20, 28] {
      let layout = Layout::from_size_align(size, 4).unwrap();
      let blk = arena.allocate_zeroed(layout).unwrap();
      // SAFETY: `blk` is exclusively owned and accessible for `size` bytes.
      unsafe {
        let slice = core::slice::from_raw_parts_mut(blk.cast::<u8>().as_ptr(), size);
        assert!(slice.iter().all(|&b| b == 0));
        slice.fill(0xA5);
        arena.deallocate(blk.cast(), layout);
      }
      let blk2 = arena.allocate_zeroed(layout).unwrap();
      // SAFETY: `blk2` is exclusively owned and accessible for `size` bytes.
      unsafe {
        arena.deallocate(blk2.cast(), layout);
      }
    }
    let _ = arena.purge(PurgeMode::ToPool).unwrap();
  }

  check::<IntrusiveFreelist>();
  check::<BitmapTracker>();
}

#[test]
fn local_slab_arena_verify_invariants() {
  use super::super::{LocalSlabArena, Options, PurgeMode};
  use core::alloc::Allocator;

  fn check<T: FreeTracker>() {
    let mut backing = AlignedBacking::new(32 * 1024, 0x22);
    let mut arena =
      LocalSlabArena::<TierB4K, T, 12, 11>::try_from_slice(backing.as_mut_slice(), Options::new())
        .unwrap();
    let l32 = Layout::from_size_align(32, 8).unwrap();
    let p1 = arena.allocate(l32).unwrap();
    let p2 = arena.allocate(l32).unwrap();
    arena.verify_invariants();
    // SAFETY: p1 and p2 are live slots in arena.
    unsafe {
      arena.deallocate(p1.cast(), l32);
      arena.deallocate(p2.cast(), l32);
    }
    arena.verify_invariants();
    let _ = arena.purge(PurgeMode::ToPool).unwrap();
    arena.verify_invariants();
  }

  check::<IntrusiveFreelist>();
  check::<BitmapTracker>();
}
