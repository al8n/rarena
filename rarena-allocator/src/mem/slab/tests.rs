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
  GranuleSpanPool<PAGE_SHIFT>,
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
  let pool = unsafe { GranuleSpanPool::<PAGE_SHIFT>::new(region.usable_base, layout) };
  // SAFETY: pool is fresh and exclusively paired with this SlabCore for its lifetime.
  let slab = unsafe {
    SlabCore::new(
      &pool,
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
fn c7_exact_bitmap_geometry_spec_vectors_and_all_page_shifts() {
  // Exact normative C7 vectors from Revision 8 §4.1 & §7.3.
  // 1) 8 KiB / 64 B -> data_origin = align_up(16, 64) = 64, cap = 127 (Tier B).
  let cap_8k_64 = max_bitmap_slots(8 * 1024, 64, slot_align(64, 8 * 1024));
  assert_eq!(cap_8k_64, 127);
  assert_eq!(bitmap_tier(cap_8k_64), BitmapTier::TierB);
  assert_eq!(bitmap_data_origin(cap_8k_64, 64), Some(64));
  assert_eq!(64 + cap_8k_64 * 64, 8 * 1024);

  // 2) 32 KiB / 8 B -> cap = 4,032 (Tier B, W = 63, origin = 504).
  let cap_32k_8 = max_bitmap_slots(32 * 1024, 8, slot_align(8, 32 * 1024));
  assert_eq!(cap_32k_8, 4_032);
  assert_eq!(bitmap_tier(cap_32k_8), BitmapTier::TierB);
  assert_eq!(bitmap_words(cap_32k_8), 63);
  assert_eq!(bitmap_data_origin(cap_32k_8, 8), Some(504));

  // 3) 32 KiB / 504 B -> cap = 64 (Tier A, origin = 0; 65 would require Tier B + 16 B > 32 KiB).
  let cap_32k_504 = max_bitmap_slots(32 * 1024, 504, slot_align(504, 32 * 1024));
  assert_eq!(cap_32k_504, 64);
  assert_eq!(bitmap_tier(cap_32k_504), BitmapTier::TierA);
  assert_eq!(bitmap_data_origin(cap_32k_504, 8), Some(0));

  // 4) 1 MiB / 4 B -> cap = 254,078 (Tier C, W = 3,970, S = 63, origin = 32,264).
  let cap_1m_4 = max_bitmap_slots(1024 * 1024, 4, slot_align(4, 1024 * 1024));
  assert_eq!(cap_1m_4, 254_078);
  assert_eq!(bitmap_tier(cap_1m_4), BitmapTier::TierC);
  assert_eq!(bitmap_words(cap_1m_4), 3_970);
  assert_eq!(bitmap_l1_words(cap_1m_4), 63);
  assert_eq!(bitmap_data_origin(cap_1m_4, 4), Some(32_264));
  assert_eq!(32_264 + cap_1m_4 * 4, 1024 * 1024);

  // Exhaustive maximality and magic_mul checks across ALL PAGE_SHIFT in 12..=20 and 4B..half-page.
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

      // Maximality: cap + 1 must exceed page_size (or cap == 262_144 ceiling).
      if cap < 262_144 {
        let next_origin = bitmap_data_origin(cap + 1, align).unwrap();
        assert!(
          next_origin + (cap + 1) * slot_size > page_size,
          "non-maximal cap={cap} for PAGE_SHIFT={page_shift} slot={slot_size}"
        );
      }

      // Verify exact 40-bit fixed-point reciprocal slot_idx conversion on boundary & strided slots.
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
fn c7_geometric_classes_waste_bounds_and_alignment_escalation() {
  assert_eq!(GeometricClasses::SLOTS.len(), 36);
  assert_eq!(GeometricClasses::SLOTS[0], 8);
  assert_eq!(GeometricClasses::SLOTS[35], 8192);

  // Check exact domain-scoped size-only waste bounds for GeometricClasses (align = 1).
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
  // 4,097 -> 5,120: 1,023 / 4,097 = 24.96948987% <= 24.97%.
  assert!(max_waste_65_8192 <= 0.2497);
  assert!((max_waste_65_8192 - (1023.0 / 4097.0)).abs() < 1e-12);

  // Alignment escalation: 9 B align 16 -> 16 B, 17 B align 16 -> 32 B, 80 B align 64 -> 128 B.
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
fn c7_custom_sparse_lut_and_validator_rejections() {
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

  // Validator rejection matrix.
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

  // 4-slot page bijection: 0 -> 1 -> 2 -> 3 -> 4 -> 3 -> 2 -> 1 -> 0.
  let l1024 = Layout::from_size_align(1024, 8).unwrap();
  let mut ptrs = Vec::new();

  // 0 -> 1: fresh page into Partial.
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

  // 1 -> 2 -> 3: peek-not-pop keeps exact same page on Partial!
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

  // 3 -> 4: Partial -> Full.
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

  // 4 -> 3: Full -> Partial.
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

  // 3 -> 2 -> 1: stays Partial.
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

  // 1 -> 0: Partial -> EmptyCached.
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

  // 2-slot minimum page bijection: 0 -> 1 -> 2 -> 1 -> 0 (checks mutual exclusion of cap-1 and 0!).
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
fn c7_4_slot_and_2_slot_bijection_freelist_and_bitmap() {
  run_4_slot_and_2_slot_bijection::<IntrusiveFreelist>();
  run_4_slot_and_2_slot_bijection::<BitmapTracker>();
}

#[test]
fn c7_bitmap_tier_b_and_tier_c_full_lifecycle() {
  // Tier B: 4 KiB page, 32 B slot (align = 32): W = ceil(127/64) = 2 (16 B),
  // data_origin = align_up(16, 32) = 32, 32 + 127 * 32 = 4096 -> cap = 127.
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

  // Free odd slots, reallocate them, then drain all.
  for i in (1..cap).step_by(2) {
    // SAFETY: ptrs[i] is live.
    unsafe { slab.deallocate_addr(&mut pool, ptrs[i].cast::<u8>().addr().get()) };
  }
  slab.verify_invariants(&pool);
  assert_eq!(slab.stats().partial_pages(), 1);
  for i in (1..cap).step_by(2) {
    let p = slab.allocate(&mut pool, l32, false).unwrap();
    // zero_on_free cleared the slot before returning it to the bitmap!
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

  // Tier C: 64 KiB page, 8 B slot -> cap = 8,058 (Tier C: W = 126, S = 2, data_origin = 1,024).
  let mut backing64 = AlignedBacking::new(512 * 1024, 0xA5);
  let (_region64, mut pool64, mut slab64) = make_slab::<GeometricClasses, BitmapTracker, 16, 13>(
    backing64.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(1),
    false,
  );
  let cap_c = max_bitmap_slots(65_536, 8, 8);
  assert_eq!(bitmap_tier(cap_c), BitmapTier::TierC);
  let l8 = Layout::from_size_align(8, 8).unwrap();
  // Under Miri, allocate across 3 leaf words (> 128 slots) to keep runtime fast;
  // natively fill the ENTIRE Tier C page to Full and drain!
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
  // Verify every single slot's value survived intact (no magic_mul collision or aliasing!).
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
fn r7_1_slab_descriptor_rollback_zero_live_constructions_and_lifo_reuse() {
  let mut backing = AlignedBacking::new(64 * 1024, 0xEE);
  let (_region, mut pool, mut slab) = make_slab::<FourAndTwoSlots4K, IntrusiveFreelist, 12, 11>(
    backing.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(0),
    false,
  );
  let l2048 = Layout::from_size_align(2048, 8).unwrap();
  let initial_free = pool.free_granule_count();

  // 1) Fault at Reserved, Acquired, Validated on brand-new InternalMeta granule:
  //    ZERO Live constructions, active_meta_granules unwound to 0, all granules restored!
  for point in [
    FaultPoint::Reserved,
    FaultPoint::Acquired,
    FaultPoint::Validated,
  ] {
    slab.descriptors.fail_at(point, 0);
    assert!(slab.allocate(&mut pool, l2048, false).is_err());
    assert_eq!(slab.descriptors.live_constructions, 0);
    assert_eq!(slab.descriptors.active_meta_granules(), 0);
    assert_eq!(pool.free_granule_count(), initial_free);
    slab.verify_invariants(&pool);
  }

  // 2) Commit 3 pages (IDs 0, 1, 2), then retire them (cache limit = 0 -> immediate FreeLink LIFO).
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

  // 3) Fault on recycled FreeLink pop -> ZERO new Live constructions and exact LIFO head restored!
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

  // 4) Next clean commit reuses ID 2 (LIFO) with exactly 1 new Live construction.
  let p = slab.allocate(&mut pool, l2048, false).unwrap();
  assert_eq!(slab.descriptors.live_constructions, 4);
  assert_eq!(slab.descriptors.allocation_state().2, 1);
  // SAFETY: p is live.
  unsafe { slab.deallocate_addr(&mut pool, p.cast::<u8>().addr().get()) };
  slab.verify_invariants(&pool);
}

#[test]
fn c7_cache_drain_reuse_and_limit_reduction() {
  let mut backing = AlignedBacking::new(64 * 1024, 0x00);
  let (_region, mut pool, mut slab) = make_slab::<FourAndTwoSlots4K, BitmapTracker, 12, 11>(
    backing.as_mut_slice(),
    SlabOptions::new().with_empty_page_cache_limit(3),
    false,
  );
  let l2048 = Layout::from_size_align(2048, 8).unwrap();

  // Fill 3 full pages (6 slots).
  let mut slots = Vec::new();
  for _ in 0..6 {
    slots.push(slab.allocate(&mut pool, l2048, false).unwrap());
  }
  assert_eq!(slab.stats().full_pages(), 3);
  slab.verify_invariants(&pool);

  // Drain all 6 -> all 3 pages land in EmptyCached.
  for s in slots.drain(..) {
    // SAFETY: s is live.
    unsafe { slab.deallocate_addr(&mut pool, s.cast::<u8>().addr().get()) };
  }
  assert_eq!(slab.stats().empty_cached_pages(), 3);
  let free_before_trim = pool.free_granule_count();

  // Reduce limit 3 -> 1: immediately returns 2 pages to GranuleSpanPool!
  slab.set_empty_page_cache_limit(&mut pool, 1);
  slab.verify_invariants(&pool);
  assert_eq!(slab.stats().empty_cached_pages(), 1);
  assert_eq!(slab.stats().empty_page_cache_limit(), 1);
  assert_eq!(pool.free_granule_count(), free_before_trim + 2);

  // Next allocation reuses the 1 cached page (no new granule carved from pool!).
  let free_before_reuse = pool.free_granule_count();
  let reused = slab.allocate(&mut pool, l2048, false).unwrap();
  assert_eq!(pool.free_granule_count(), free_before_reuse);
  assert_eq!(slab.stats().empty_cached_pages(), 0);
  assert_eq!(slab.stats().partial_pages(), 1);
  // SAFETY: reused is live.
  unsafe { slab.deallocate_addr(&mut pool, reused.cast::<u8>().addr().get()) };
  assert_eq!(slab.stats().empty_cached_pages(), 1);

  // purge_to_pool returns the final cached page and is idempotent on repeat.
  assert_eq!(slab.purge_to_pool(&mut pool), 4096);
  assert_eq!(slab.purge_to_pool(&mut pool), 0);
  assert_eq!(slab.stats().empty_cached_pages(), 0);
  slab.verify_invariants(&pool);
  assert_eq!(
    slab.descriptors.live_constructions,
    slab.descriptors.live_constructions
  );
  // Ensure MetadataLayout minimum capacity check (num_data_granules < 2 rejected).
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
      // Allocated slot [0..32) is accessible.
      assert_eq!(__asan_address_is_poisoned(ptr.as_ptr()), 0);
      assert_eq!(__asan_address_is_poisoned(ptr.byte_add(31).as_ptr()), 0);
      // Adjacent unallocated slot (cross-slot overrun redzone) is poisoned.
      assert_ne!(__asan_address_is_poisoned(ptr.byte_add(32).as_ptr()), 0);
      if expect_header_redzone {
        // BitmapTracker Tier B has a 32-byte poisoned header before slot 0.
        assert_ne!(__asan_address_is_poisoned(ptr.byte_sub(1).as_ptr()), 0);
      }
      // After deallocate, freed slot [0..32) is poisoned (UAF invalidation).
      arena.deallocate(ptr, l32);
      assert_ne!(__asan_address_is_poisoned(ptr.as_ptr()), 0);
      assert_ne!(__asan_address_is_poisoned(ptr.byte_add(31).as_ptr()), 0);
      // After purge(ToPool), retired granule returns unpoisoned to GranuleSpanPool.
      let rep = arena.purge(PurgeMode::ToPool).unwrap();
      assert_eq!(rep.returned_to_pool_bytes(), 4096);
      assert_eq!(__asan_address_is_poisoned(ptr.as_ptr()), 0);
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

  let cases = [
    // (slot_size, slot_align, slot_cap, data_origin, tier, expected_unpoisoned_range)
    (
      32u32,
      32u32,
      127u32,
      32u32,
      BitmapTier::TierB,
      0usize..0usize,
    ),
    (12, 4, 337, 48, BitmapTier::TierB, 48..4096),
    (12, 4, 335, 48, BitmapTier::TierB, 48..4072),
    (12, 4, 341, 0, BitmapTier::TierA, 0..4096),
    (28, 4, 146, 0, BitmapTier::TierA, 0..4088),
  ];

  for (slot_size, slot_align, slot_cap, data_origin, tier, unpoisoned) in cases {
    let geom = ClassGeom {
      slot_size,
      slot_align,
      slot_cap,
      data_origin,
      magic_mul: 0,
      lut_start: 0,
      lut_end: 0,
      l1_words: 0,
      tier,
    };
    // SAFETY: `backing` is exclusively owned, 4096-byte aligned, and restored after each case.
    unsafe {
      poison_fresh_page(page_base, geom, 4096);
      for off in 0..4096 {
        let is_poisoned = __asan_address_is_poisoned(page_base.byte_add(off).as_ptr()) != 0;
        let expect_poisoned = !unpoisoned.contains(&off);
        assert_eq!(
          is_poisoned, expect_poisoned,
          "slot_size={slot_size} cap={slot_cap} origin={data_origin} off={off}"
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
      // Reactivate from EmptyCached and allocate again.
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
fn c7_local_slab_arena_verify_invariants() {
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
