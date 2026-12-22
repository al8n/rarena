#![cfg(feature = "mem")]

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  ptr::NonNull,
};

use rarena_allocator::mem::{
  BitmapTracker, DefaultSlabClasses, DetailedMetrics, FreeTracker, GeometricClasses, InitError,
  IntrusiveFreelist, LocalSlabArena, MemoryOptions, MetricsPolicy, NoMetrics, Options, PurgeMode,
  ReturnError, SizeClassTable, SlabOptions,
};

#[cfg(any(feature = "std", feature = "alloc"))]
use rarena_allocator::mem::{BackingKind, FallbackGlobal, MetricsSnapshot};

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
  const SLOTS: &'static [usize] = &[8, 16, 24, 32, 64, 128, 256, 512, 1024, 2048];
}

struct SparseCustomClasses;
impl SizeClassTable for SparseCustomClasses {
  const SLOTS: &'static [usize] = &[64, 512, 2048];
}

fn check_14_row_slab_matrix<T: FreeTracker, M: MetricsPolicy>(zero_on_free: bool) {
  let mut backing = AlignedBacking::new(64 * 1024, 0xCC);
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(zero_on_free))
    .with_slab(SlabOptions::new().with_empty_page_cache_limit(2));
  let arena = LocalSlabArena::<Small4KClasses, T, 12, 11, ReturnError, M>::try_from_slice(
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

  // Row 3 & Row 4: nonzero allocate and allocate_zeroed over dirty 0xCC backing.
  let l17 = Layout::from_size_align(17, 8).unwrap();
  let b1 = arena.allocate(l17).expect("row 3");
  assert_eq!(b1.len(), 24);
  // SAFETY: b1 is live over 0..24.
  unsafe { b1.cast::<u8>().as_ptr().write_bytes(0x55, b1.len()) };

  let b2 = arena.allocate_zeroed(l17).expect("row 4");
  assert_eq!(b2.len(), 24);
  // SAFETY: b2 is live and zeroed over 0..24.
  unsafe {
    assert!(
      core::slice::from_raw_parts(b2.cast::<u8>().as_ptr(), b2.len())
        .iter()
        .all(|&b| b == 0)
    );
    arena.deallocate(b2.cast(), l17);
  }

  // Row 7 & Row 9: 0 -> nonzero grow / grow_zeroed delegate to allocate / allocate_zeroed.
  let l40 = Layout::from_size_align(40, 8).unwrap();
  // SAFETY: zst_l has size 0.
  let g7 = unsafe { arena.grow(z1.cast(), zst_l, l40) }.expect("row 7");
  assert_eq!(g7.len(), 64);
  // SAFETY: g7 is live over 0..64.
  unsafe {
    g7.cast::<u8>().as_ptr().write_bytes(0xAB, g7.len());
    arena.deallocate(g7.cast(), l40);
  }

  // SAFETY: zst_l has size 0.
  let g9 = unsafe { arena.grow_zeroed(z1.cast(), zst_l, l40) }.expect("row 9");
  assert_eq!(g9.len(), 64);
  // SAFETY: g9 is live and explicitly zeroed over 0..64.
  unsafe {
    assert!(
      core::slice::from_raw_parts(g9.cast::<u8>().as_ptr(), g9.len())
        .iter()
        .all(|&b| b == 0)
    );
    g9.cast::<u8>().as_ptr().write_bytes(0x33, 40);
  }

  // Row 12 & Row 13 in-place same-slot grow_zeroed (40 -> 60 inside 64 B slot).
  let l60 = Layout::from_size_align(60, 8).unwrap();
  // SAFETY: g9 is live with l40 and fits in the 64 B slot.
  let g13_ip = unsafe { arena.grow_zeroed(g9.cast(), l40, l60) }.expect("row 13 in-place");
  assert_eq!(g13_ip.cast::<u8>(), g9.cast::<u8>());
  assert_eq!(g13_ip.len(), 64);
  // SAFETY: preserves 0..40 (0x33) and zeroes 40..64.
  unsafe {
    let s = core::slice::from_raw_parts(g13_ip.cast::<u8>().as_ptr(), g13_ip.len());
    assert!(s[..40].iter().all(|&b| b == 0x33));
    assert!(s[40..].iter().all(|&b| b == 0));
  }

  // Row 13 cross-class relocate grow_zeroed (60 -> 200 inside 256 B slot).
  let l200 = Layout::from_size_align(200, 16).unwrap();
  // SAFETY: g13_ip is live with l60.
  let g13_rel = unsafe { arena.grow_zeroed(g13_ip.cast(), l60, l200) }.expect("row 13 relocate");
  assert_ne!(g13_rel.cast::<u8>(), g13_ip.cast::<u8>());
  assert_eq!(g13_rel.len(), 256);
  assert!(g13_rel.cast::<u8>().addr().get().is_multiple_of(16));
  // SAFETY: preserves 0..60 and zeroes 60..256.
  unsafe {
    let s = core::slice::from_raw_parts(g13_rel.cast::<u8>().as_ptr(), g13_rel.len());
    assert!(s[..40].iter().all(|&b| b == 0x33));
    assert!(s[40..256].iter().all(|&b| b == 0));
  }

  // Row 14 in-place shrink (200 -> 100 inside 256 B slot, alignment compatible).
  let l100 = Layout::from_size_align(100, 16).unwrap();
  // SAFETY: g13_rel is live with l200.
  let g14_ip = unsafe { arena.shrink(g13_rel.cast(), l200, l100) }.expect("row 14 in-place");
  assert_eq!(g14_ip.cast::<u8>(), g13_rel.cast::<u8>());
  assert_eq!(g14_ip.len(), 256);

  // Row 14 shrink with stricter alignment (24 B slot at align 8 -> 16 B align 64 -> relocate!).
  let l16_a64 = Layout::from_size_align(16, 64).unwrap();
  // SAFETY: b1 is live with l17 (24 B slot).
  let b1_s = unsafe { arena.shrink(b1.cast(), l17, l16_a64) }.expect("row 14 align shrink");
  assert!(b1_s.cast::<u8>().addr().get().is_multiple_of(64));
  // SAFETY: preserves 0..16 (0x55).
  unsafe {
    assert!(
      core::slice::from_raw_parts(b1_s.cast::<u8>().as_ptr(), 16)
        .iter()
        .all(|&b| b == 0x55)
    );
  }

  // Whole-block failure preservation: grow past SMALL_MAX_SHIFT (4096 > 2048) fails and leaves
  // the ENTIRE 0..returned_len of b1_s untouched!
  let full_len = b1_s.len();
  // SAFETY: b1_s is live over 0..full_len.
  unsafe { b1_s.cast::<u8>().as_ptr().write_bytes(0x7A, full_len) };
  let too_big = Layout::from_size_align(4096, 64).unwrap();
  // SAFETY: b1_s is live with l16_a64.
  assert!(unsafe { arena.grow(b1_s.cast(), l16_a64, too_big) }.is_err());
  // SAFETY: failed grow must leave ENTIRE 0..full_len untouched.
  unsafe {
    assert!(
      core::slice::from_raw_parts(b1_s.cast::<u8>().as_ptr(), full_len)
        .iter()
        .all(|&b| b == 0x7A)
    );
  }

  // Row 11: shrink(nonzero -> 0) delegates to deallocate and ALWAYS returns Ok(dangling).
  // SAFETY: b1_s is live with l16_a64 and g14_ip is live with l100.
  unsafe {
    let s11 = arena.shrink(b1_s.cast(), l16_a64, zst_l).expect("row 11");
    assert_eq!(s11.len(), 0);
    arena.deallocate(g14_ip.cast(), l100);
  }

  let st = arena.stats().unwrap();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.slab().unwrap().live_slots(), 0);
  assert_eq!(arena.take_diagnostics().unwrap().oom_events(), 1);
  if let Some(m) = st.metrics() {
    assert_eq!(m.live_returned_bytes(), 0);
    assert_eq!(m.in_place_grow_hits(), 1);
    assert_eq!(m.failed_alloc_count(), 1);
    assert_eq!(m.tail_lifo_hits(), 0);
  }
}

#[test]
fn c7_allocator_14_row_matrix_standalone_slab() {
  for zero_on_free in [false, true] {
    check_14_row_slab_matrix::<IntrusiveFreelist, NoMetrics>(zero_on_free);
    check_14_row_slab_matrix::<IntrusiveFreelist, DetailedMetrics>(zero_on_free);
    check_14_row_slab_matrix::<BitmapTracker, NoMetrics>(zero_on_free);
    check_14_row_slab_matrix::<BitmapTracker, DetailedMetrics>(zero_on_free);
  }
}

#[test]
fn c7_alignment_escalation_sparse_custom_table_and_fallback() {
  let mut backing = AlignedBacking::new(256 * 1024, 0x00);
  let arena = LocalSlabArena::<GeometricClasses, IntrusiveFreelist, 16, 13>::try_from_slice(
    backing.as_mut_slice(),
    Options::new(),
  )
  .unwrap();

  // 9 B align 16 -> 16 B slot.
  let l9_a16 = Layout::from_size_align(9, 16).unwrap();
  let p = arena.allocate(l9_a16).unwrap();
  assert_eq!(p.len(), 16);
  assert!(p.cast::<u8>().addr().get().is_multiple_of(16));
  // SAFETY: p is live with l9_a16.
  unsafe { arena.deallocate(p.cast(), l9_a16) };

  // Sparse custom table [64, 512, 2048] on PAGE_SHIFT = 12, SMALL_MAX_SHIFT = 11.
  let mut sparse_buf = AlignedBacking::new(32 * 1024, 0x00);
  let sparse = LocalSlabArena::<SparseCustomClasses, BitmapTracker, 12, 11>::try_from_slice(
    sparse_buf.as_mut_slice(),
    Options::new(),
  )
  .unwrap();
  let l1 = Layout::from_size_align(1, 1).unwrap();
  let l65 = Layout::from_size_align(65, 8).unwrap();
  let l64_a1024 = Layout::from_size_align(64, 1024).unwrap();
  let a = sparse.allocate(l1).unwrap();
  let b = sparse.allocate(l65).unwrap();
  let c = sparse.allocate(l64_a1024).unwrap();
  assert_eq!(a.len(), 64);
  assert_eq!(b.len(), 512);
  assert_eq!(c.len(), 2048);
  assert!(c.cast::<u8>().addr().get().is_multiple_of(1024));
  assert!(
    sparse
      .allocate(Layout::from_size_align(2049, 8).unwrap())
      .is_err()
  );
  // SAFETY: a, b, c are live with their layouts.
  unsafe {
    sparse.deallocate(a.cast(), l1);
    sparse.deallocate(b.cast(), l65);
    sparse.deallocate(c.cast(), l64_a1024);
  }
  assert_eq!(sparse.stats().unwrap().region_live_allocs(), 0);

  // FallbackGlobal handles oversized (> SMALL_MAX_SHIFT) and overaligned requests cleanly.
  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    );
    let fb = LocalSlabArena::<
      DefaultSlabClasses,
      BitmapTracker,
      16,
      13,
      FallbackGlobal,
      DetailedMetrics,
    >::try_new(opts)
    .unwrap();
    let l16k = Layout::from_size_align(16 * 1024, 64).unwrap();
    let l32k = Layout::from_size_align(32 * 1024, 64).unwrap();
    let p = fb.allocate_zeroed(l16k).expect("fallback alloc");
    assert_eq!(fb.stats().unwrap().fallback_live_allocs(), 1);
    assert_eq!(fb.take_diagnostics().unwrap().fallback_events(), 1);
    // SAFETY: p is live on Global with l16k.
    unsafe {
      let q = fb.grow_zeroed(p.cast(), l16k, l32k).expect("Global grow");
      assert!(
        core::slice::from_raw_parts(q.cast::<u8>().as_ptr(), 32 * 1024)
          .iter()
          .all(|&b| b == 0)
      );
      fb.deallocate(q.cast(), l32k);
    }
    assert_eq!(fb.stats().unwrap().total_live_allocs(), 0);
  }
}

#[test]
fn c7_external_slice_multi_seed_slab_handles_moves_and_forgotten_box() {
  fn exercise_external_slice<T: FreeTracker>() {
    // Intentionally unaligned slice prefix to exercise inward PAGE_SHIFT alignment under Miri.
    let mut raw = vec![MaybeUninit::<u8>::new(0xDD); 36 * 1024 + 137];
    let slice = &mut raw[137..];
    let arena =
      LocalSlabArena::<Small4KClasses, T, 12, 11>::try_from_slice(slice, Options::new()).unwrap();

    let l32 = Layout::from_size_align(32, 8).unwrap();
    let p1 = arena.allocate(l32).unwrap();
    // SAFETY: p1 is live over 0..32.
    unsafe { p1.cast::<u8>().as_ptr().write_bytes(0x42, 32) };

    // Move arena by value with live allocation.
    let moved = arena;
    let p2 = moved.allocate(l32).unwrap();
    // SAFETY: p1 survived arena move; p2 is live.
    unsafe {
      assert!(
        core::slice::from_raw_parts(p1.cast::<u8>().as_ptr(), 32)
          .iter()
          .all(|&b| b == 0x42)
      );
      moved.deallocate(p1.cast(), l32);
      moved.deallocate(p2.cast(), l32);
    }

    #[cfg(any(feature = "std", feature = "alloc"))]
    {
      let handle = moved.into_handle();
      let clone = handle.clone();
      let p3 = clone.allocate_zeroed(l32).unwrap();
      // C3: forgotten allocation on borrowed ExternalSlice<'a> is sound because slice is MaybeUninit.
      core::mem::forget(p3);
      handle.set_slab_empty_page_cache_limit(0).unwrap();
      let _ = handle.purge(PurgeMode::ToPool).unwrap();
      drop(clone);
      drop(handle);
    }
    #[cfg(not(any(feature = "std", feature = "alloc")))]
    drop(moved);
  }

  exercise_external_slice::<IntrusiveFreelist>();
  exercise_external_slice::<BitmapTracker>();
}

#[test]
fn c7_c9_slab_options_stats_vitrina_const_and_serde() {
  const fn build_opts() -> Options {
    let slab = SlabOptions::new().with_empty_page_cache_limit(7);
    let mut opts = Options::new().with_slab(slab);
    opts.set_slab(slab.with_empty_page_cache_limit(5));
    opts
  }

  const OPTS: Options = build_opts();
  assert_eq!(OPTS.slab().empty_page_cache_limit(), 5);
  assert_eq!(Options::new().slab().empty_page_cache_limit(), 2);

  // Invalid PAGE_SHIFT / SMALL_MAX_SHIFT option validation.
  assert_eq!(
    OPTS.validate_slab_external_slice::<11, 10>(),
    Err(InitError::InvalidOptions)
  );
  assert_eq!(
    OPTS.validate_slab_external_slice::<12, 12>(),
    Err(InitError::InvalidOptions)
  );

  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let sz_no = core::mem::size_of::<
      LocalSlabArena<
        'static,
        DefaultSlabClasses,
        IntrusiveFreelist,
        16,
        13,
        ReturnError,
        NoMetrics,
      >,
    >();
    let sz_det = core::mem::size_of::<
      LocalSlabArena<
        'static,
        DefaultSlabClasses,
        IntrusiveFreelist,
        16,
        13,
        ReturnError,
        DetailedMetrics,
      >,
    >();
    assert_eq!(sz_det - sz_no, core::mem::size_of::<MetricsSnapshot>());
  }

  #[cfg(feature = "serde")]
  {
    use rarena_allocator::mem::SlabStats;
    use serde::de::{
      self, Deserialize, Deserializer, MapAccess, Visitor,
      value::{Error as ValueError, StrDeserializer},
    };

    fn assert_ser<T: serde::Serialize>() {}
    fn assert_ser_de<T: serde::Serialize + for<'de> serde::Deserialize<'de>>() {}
    assert_ser_de::<SlabOptions>();
    assert_ser_de::<Options>();
    assert_ser::<SlabStats>();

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
        let Some((&(k, v), rest)) = self.entries.split_first() else {
          return Ok(None);
        };
        self.entries = rest;
        self.next_val = Some(v);
        seed
          .deserialize(StrDeserializer::<ValueError>::new(k))
          .map(Some)
      }

      fn next_value_seed<V: de::DeserializeSeed<'de>>(
        &mut self,
        seed: V,
      ) -> Result<V::Value, Self::Error> {
        let v = self
          .next_val
          .take()
          .ok_or_else(|| de::Error::custom("missing value"))?;
        seed.deserialize(v)
      }
    }

    impl<'de> Deserializer<'de> for Val {
      type Error = ValueError;

      fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        match self {
          Self::Bool(b) => visitor.visit_bool(b),
          Self::Usize(n) => visitor.visit_u64(n as u64),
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
      ("virtual_capacity", Val::Usize(65_536)),
      ("backing", Val::Str("AlignedHeap")),
      ("prefault", Val::Str("None")),
      ("mlock", Val::Bool(false)),
      ("huge_pages", Val::Str("None")),
      ("huge_page_fallback", Val::Str("Regular")),
      ("zero_on_free", Val::Bool(false)),
    ];
    const LEGACY_EPOCH: &[(&str, Val)] = &[
      ("chunk_size", Val::Usize(4096)),
      ("initial_chunks", Val::Usize(1)),
      ("max_chunks", Val::None),
      ("release_excess_chunks", Val::Bool(true)),
    ];
    const LEGACY_OPTS: Val = Val::Map(&[
      ("memory", Val::Map(LEGACY_MEM)),
      ("epoch", Val::Map(LEGACY_EPOCH)),
    ]);

    let parsed = Options::deserialize(LEGACY_OPTS).expect("legacy Options without slab must parse");
    assert_eq!(parsed.slab(), SlabOptions::default());
  }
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

const fn fold(acc: u64, tag: u64) -> u64 {
  acc
    .rotate_left(7)
    .wrapping_add(tag)
    .wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

const fn log_uniform(u: u64, min_exp: u32) -> usize {
  let span = 12 - min_exp + 1;
  let exp = min_exp + ((u >> 56) as u32 % span);
  let frac = (u & 0xFFFF) as usize;
  let raw = if exp == 12 {
    4096
  } else {
    (1usize << exp) + (((1usize << exp) * frac) >> 16)
  };
  (raw + 7) & !7
}

#[cfg(all(not(miri), any(feature = "std", feature = "alloc")))]
#[test]
fn c10_w1_w2_portable_checksums_and_index_2131_negative_control() {
  fn check_w1_w2<T: FreeTracker>() {
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(32 * 1024 * 1024),
    );
    let arena =
      LocalSlabArena::<DefaultSlabClasses, T, 16, 13, ReturnError, NoMetrics>::try_new(opts)
        .unwrap();

    // W1 exact reference checksum 0xDF29_BC3E_D126_0E49.
    let sizes = [16usize, 32, 64, 128, 256, 512];
    let mut rng = SplitMix64(0x5241_5245_4E41_0001);
    let mut acc = 0xCAFE_BABE_DEAD_BEEFu64;
    let mut stack: Vec<(NonNull<u8>, Layout, u64)> = Vec::with_capacity(10_000);
    for seq in 1u64..=10_000 {
      let sz = sizes[(rng.next() % 6) as usize];
      let layout = Layout::from_size_align(sz, 8).unwrap();
      let tag = seq.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_5A5A_A5A5;
      let ptr = arena.allocate(layout).unwrap().cast::<u8>();
      // SAFETY: ptr is live with sz >= 16 aligned to 8.
      unsafe { ptr.cast::<u64>().as_ptr().write(tag) };
      stack.push((ptr, layout, tag));
    }
    while let Some((ptr, layout, tag)) = stack.pop() {
      // SAFETY: ptr is live with written tag at 0..8.
      unsafe {
        assert_eq!(ptr.cast::<u64>().as_ptr().read(), tag);
        arena.deallocate(ptr, layout);
      }
      acc = fold(acc, tag);
    }
    assert_eq!(acc, 0xDF29_BC3E_D126_0E49);
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);

    // W2 exact reference checksum 0x02E9_E5F6_B45D_B003.
    let mut rng = SplitMix64(0x5241_5245_4E41_0002);
    let mut acc = 0xCAFE_BABE_DEAD_BEEFu64;
    let mut table: Vec<(NonNull<u8>, Layout, u64)> = Vec::with_capacity(4_096);
    for _ in 0..4_096 {
      let sz = log_uniform(rng.next(), 4);
      let layout = Layout::from_size_align(sz, 8).unwrap();
      let tag = rng.next();
      let ptr = arena.allocate(layout).unwrap().cast::<u8>();
      // SAFETY: ptr is live with sz >= 16 aligned to 8.
      unsafe {
        ptr.cast::<u64>().as_ptr().write(tag);
        ptr
          .byte_add(sz - 8)
          .cast::<u64>()
          .as_ptr()
          .write(tag.rotate_left(13));
      }
      table.push((ptr, layout, tag));
    }
    for _ in 0..50_000 {
      let i = (rng.next() & 4095) as usize;
      let (old_ptr, old_layout, old_tag) = table[i];
      let old_sz = old_layout.size();
      // SAFETY: old_ptr is live with both endpoints initialized.
      unsafe {
        assert_eq!(old_ptr.cast::<u64>().as_ptr().read(), old_tag);
        assert_eq!(
          old_ptr.byte_add(old_sz - 8).cast::<u64>().as_ptr().read(),
          old_tag.rotate_left(13)
        );
        arena.deallocate(old_ptr, old_layout);
      }
      acc = fold(acc, old_tag);
      let new_sz = log_uniform(rng.next(), 4);
      let new_layout = Layout::from_size_align(new_sz, 8).unwrap();
      let new_tag = rng.next();
      let new_ptr = arena.allocate(new_layout).unwrap().cast::<u8>();
      // SAFETY: new_ptr is live with new_sz >= 16 aligned to 8.
      unsafe {
        new_ptr.cast::<u64>().as_ptr().write(new_tag);
        new_ptr
          .byte_add(new_sz - 8)
          .cast::<u64>()
          .as_ptr()
          .write(new_tag.rotate_left(13));
      }
      table[i] = (new_ptr, new_layout, new_tag);
    }
    for (ptr, layout, tag) in table.drain(..) {
      let sz = layout.size();
      // SAFETY: survivor is live with both endpoints initialized.
      unsafe {
        assert_eq!(ptr.cast::<u64>().as_ptr().read(), tag);
        assert_eq!(
          ptr.byte_add(sz - 8).cast::<u64>().as_ptr().read(),
          tag.rotate_left(13)
        );
        arena.deallocate(ptr, layout);
      }
      acc = fold(acc, tag);
    }
    assert_eq!(acc, 0x02E9_E5F6_B45D_B003);

    // Mandatory W2 index-2131 prepopulation-tail corruption negative control:
    // MUST be detected at step 0 BEFORE any victim deallocation!
    let mut rng = SplitMix64(0x5241_5245_4E41_0002);
    for _ in 0..4_096 {
      let sz = log_uniform(rng.next(), 4);
      let layout = Layout::from_size_align(sz, 8).unwrap();
      let tag = rng.next();
      let ptr = arena.allocate(layout).unwrap().cast::<u8>();
      // SAFETY: ptr is live with sz >= 16 aligned to 8.
      unsafe {
        ptr.cast::<u64>().as_ptr().write(tag);
        ptr
          .byte_add(sz - 8)
          .cast::<u64>()
          .as_ptr()
          .write(tag.rotate_left(13));
      }
      table.push((ptr, layout, tag));
    }
    let (vptr, vlayout, vtag) = table[2_131];
    assert_eq!(vlayout.size(), 4_096);
    assert_eq!(vtag, 0x83E6_CEED_E9B5_811A);
    // Flip bit 0 of tail at index 2131.
    // SAFETY: vptr is live over 0..4096.
    unsafe {
      vptr
        .byte_add(4_088)
        .cast::<u64>()
        .as_ptr()
        .write(vtag.rotate_left(13) ^ 1);
    }
    let first_victim = (rng.next() & 4095) as usize;
    assert_eq!(first_victim, 2_131);
    let mut victim_deallocs = 0usize;
    let (ptr, layout, tag) = table[first_victim];
    // SAFETY: both endpoints are initialized and readable before deallocation.
    let (head, tail) = unsafe {
      (
        ptr.cast::<u64>().as_ptr().read(),
        ptr
          .byte_add(layout.size() - 8)
          .cast::<u64>()
          .as_ptr()
          .read(),
      )
    };
    let rejected = head != tag || tail != tag.rotate_left(13);
    if !rejected {
      victim_deallocs += 1;
    }
    assert!(rejected);
    assert_eq!(victim_deallocs, 0);
    for (p, l, _) in table.drain(..) {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p, l) };
    }
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }

  check_w1_w2::<IntrusiveFreelist>();
  check_w1_w2::<BitmapTracker>();
}

#[test]
fn c11_slab_mixed_lifetime_churn_and_cross_class_phase_shift_anti_hoarding() {
  fn run_c11<T: FreeTracker>() {
    // Constrained 1 MiB pool (16 x 64 KiB granules; 1 metadata + 15 data granules).
    let mut backing = AlignedBacking::new(1024 * 1024, 0x00);
    let opts = Options::new().with_slab(SlabOptions::new().with_empty_page_cache_limit(2));
    let arena = LocalSlabArena::<DefaultSlabClasses, T, 16, 13, ReturnError, DetailedMetrics>::try_from_slice(
      backing.as_mut_slice(),
      opts,
    )
    .unwrap();
    let initial_data_granules = arena.stats().unwrap().pool().total_data_granules();

    // Part 1: Multi-wave mixed-lifetime churn (long-lived anchors + short-lived bursts).
    let l64 = Layout::from_size_align(64, 8).unwrap();
    let l256 = Layout::from_size_align(256, 8).unwrap();
    let l1024 = Layout::from_size_align(1024, 8).unwrap();
    let mut anchors = Vec::new();
    let mut max_pages_seen = 0usize;
    let waves = if cfg!(miri) { 2 } else { 6 };
    let burst_n = if cfg!(miri) { 16 } else { 128 };

    for wave in 0..waves {
      let anchor = arena.allocate(l256).unwrap();
      // SAFETY: anchor is live over 0..256.
      unsafe { anchor.cast::<u8>().as_ptr().write_bytes(wave as u8, 256) };
      anchors.push(anchor);

      let mut burst = Vec::new();
      for i in 0..burst_n {
        let layout = match i % 3 {
          0 => l64,
          1 => l256,
          _ => l1024,
        };
        burst.push((arena.allocate(layout).unwrap(), layout));
      }
      let s = arena.stats().unwrap().slab().unwrap();
      max_pages_seen = max_pages_seen.max(s.partial_pages() + s.full_pages());
      for (p, l) in burst.drain(..) {
        // SAFETY: p is live with l.
        unsafe { arena.deallocate(p.cast(), l) };
      }
    }
    assert!(max_pages_seen <= initial_data_granules as usize);

    for (wave, anchor) in anchors.drain(..).enumerate() {
      // SAFETY: anchor survived all bursts intact.
      unsafe {
        assert!(
          core::slice::from_raw_parts(anchor.cast::<u8>().as_ptr(), 256)
            .iter()
            .all(|&b| b == wave as u8)
        );
        arena.deallocate(anchor.cast(), l256);
      }
    }
    let st = arena.stats().unwrap();
    assert_eq!(st.region_live_allocs(), 0);
    assert_eq!(st.slab().unwrap().live_slots(), 0);
    assert_eq!(st.slab().unwrap().live_slot_bytes(), 0);
    assert_eq!(st.metrics().unwrap().live_returned_bytes(), 0);
    let _ = arena.purge(PurgeMode::ToPool).unwrap();

    // Part 2: Cross-size-class phase-shift anti-hoarding waves:
    // Fill near full pool with 32 B -> drain -> purge(ToPool) -> fill near full pool with 4 KiB
    // -> drain -> purge(ToPool) -> fill near full pool with 8 KiB -> drain -> purge(ToPool),
    // repeated across cycles!
    let l32 = Layout::from_size_align(32, 8).unwrap();
    let l4k = Layout::from_size_align(4096, 8).unwrap();
    let l8k = Layout::from_size_align(8192, 8).unwrap();
    let phase_cycles = if cfg!(miri) { 2 } else { 4 };
    // Reserve 1 granule for metadata prefix + 1 InternalMeta granule => >= 12 data pages usable.
    let target_pages = (initial_data_granules as usize).saturating_sub(2);
    assert!(target_pages >= 10);

    for _ in 0..phase_cycles {
      for (layout, slots_per_page_est) in [
        (l32, if cfg!(miri) { 64 } else { 1900 }),
        (l4k, 16),
        (l8k, 8),
      ] {
        let mut live = Vec::new();
        let target_count = target_pages * slots_per_page_est;
        for _ in 0..target_count {
          match arena.allocate(layout) {
            Ok(p) => live.push(p),
            Err(_) => break,
          }
        }
        // Under native runs, each phase must claim at least target_pages / 2 full pages
        // (proving previous phase did NOT hoard granules in stale class caches!).
        let st_peak = arena.stats().unwrap();
        let slab_peak = st_peak.slab().unwrap();
        if !cfg!(miri) {
          assert!(
            slab_peak.partial_pages() + slab_peak.full_pages() >= target_pages - 1,
            "phase shift hoarded pages: active={} target={}",
            slab_peak.partial_pages() + slab_peak.full_pages(),
            target_pages
          );
        }
        assert!(!live.is_empty());

        for p in live.drain(..) {
          // SAFETY: p is live with layout.
          unsafe { arena.deallocate(p.cast(), layout) };
        }
        let rep1 = arena.purge(PurgeMode::ToPool).unwrap();
        let rep2 = arena.purge(PurgeMode::ToPool).unwrap();
        assert_eq!(rep2.returned_to_pool_bytes(), 0);
        assert!(rep1.returned_to_pool_bytes() <= target_pages * 65_536);

        let st_post = arena.stats().unwrap();
        assert_eq!(st_post.region_live_allocs(), 0);
        assert_eq!(st_post.slab().unwrap().empty_cached_pages(), 0);
        assert_eq!(st_post.slab().unwrap().partial_pages(), 0);
        assert_eq!(st_post.slab().unwrap().full_pages(), 0);
        let meta_g = (st_post.pool().internal_meta_active_bytes() / 65_536) as u32;
        assert_eq!(
          st_post.pool().free_granules(),
          st_post.pool().total_data_granules() - meta_g
        );
      }
    }
  }

  run_c11::<IntrusiveFreelist>();
  run_c11::<BitmapTracker>();

  // Part 3 (std native): AnonymousMmap ReleasePhysical idempotency, conservation identities,
  // and full-capacity reuse on the next wave!
  #[cfg(all(feature = "std", not(miri)))]
  {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AnonymousMmap)
          .with_virtual_capacity(2 * 1024 * 1024),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(4));
    let arena = LocalSlabArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      16,
      13,
      ReturnError,
      NoMetrics,
    >::try_new(opts)
    .unwrap();
    let l4k = Layout::from_size_align(4096, 8).unwrap();
    let mut wave = Vec::new();
    for _ in 0..256 {
      wave.push(arena.allocate(l4k).unwrap());
    }
    for p in wave.drain(..) {
      // SAFETY: p is live with l4k.
      unsafe { arena.deallocate(p.cast(), l4k) };
    }
    let r1 = arena.purge(PurgeMode::ReleasePhysical).unwrap();
    assert!(r1.returned_to_pool_bytes() > 0);
    assert_eq!(
      r1.advised_attempted_bytes(),
      r1.advised_succeeded_bytes() + r1.failed_bytes()
    );
    assert_eq!(
      r1.scanned_free_bytes(),
      r1.advised_attempted_bytes() + r1.skipped_bytes()
    );

    // Second ReleasePhysical is idempotent (0 newly returned to pool, conservation intact).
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

    // Full-capacity reuse after ReleasePhysical!
    for _ in 0..256 {
      let p = arena.allocate_zeroed(l4k).unwrap();
      // SAFETY: p is live and zeroed over 0..4096.
      unsafe {
        assert_eq!(p.cast::<u64>().as_ptr().read(), 0);
        p.cast::<u64>().as_ptr().write(0xCAFE_1234);
      }
      wave.push(p);
    }
    for p in wave.drain(..) {
      // SAFETY: p is live with l4k.
      unsafe {
        assert_eq!(p.cast::<u64>().as_ptr().read(), 0xCAFE_1234);
        arena.deallocate(p.cast(), l4k);
      }
    }
    assert_eq!(arena.stats().unwrap().region_live_allocs(), 0);
  }
}

#[cfg(all(feature = "std", rarena_asan_poison, not(miri)))]
#[test]
fn c10_asan_slab_uaf_and_redzone_overrun_negative_controls() {
  if let Ok(mode) = std::env::var("RARENA_SLAB_ASAN_NEG_CONTROL") {
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(64 * 1024),
    );
    let l32 = Layout::from_size_align(32, 8).unwrap();
    match mode.as_str() {
      "freelist_uaf" => {
        let arena = LocalSlabArena::<Small4KClasses, IntrusiveFreelist, 12, 11>::try_new(opts)
          .expect("asan slab");
        let blk = arena.allocate(l32).expect("alloc");
        // SAFETY: Intentional negative control: read freed slot after poison.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x11, 32);
          arena.deallocate(blk.cast(), l32);
          let _ = core::hint::black_box(blk.cast::<u8>().as_ptr().read_volatile());
        }
      }
      "freelist_overrun" => {
        let arena = LocalSlabArena::<Small4KClasses, IntrusiveFreelist, 12, 11>::try_new(opts)
          .expect("asan slab");
        let first = arena.allocate(l32).expect("alloc first");
        // SAFETY: Intentional negative control: write 1 byte past first slot into poisoned slot 1.
        unsafe {
          first
            .cast::<u8>()
            .byte_add(first.len())
            .as_ptr()
            .write_volatile(0xFF);
        }
      }
      "bitmap_uaf" => {
        let arena = LocalSlabArena::<Small4KClasses, BitmapTracker, 12, 11>::try_new(opts)
          .expect("asan slab");
        let blk = arena.allocate(l32).expect("alloc");
        // SAFETY: Intentional negative control: read freed bitmap slot after poison.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x22, 32);
          arena.deallocate(blk.cast(), l32);
          let _ = core::hint::black_box(blk.cast::<u8>().as_ptr().read_volatile());
        }
      }
      "bitmap_overrun" => {
        let arena = LocalSlabArena::<Small4KClasses, BitmapTracker, 12, 11>::try_new(opts)
          .expect("asan slab");
        let first = arena.allocate(l32).expect("alloc first");
        // SAFETY: Intentional negative control: write 1 byte before slot 0 into poisoned bitmap header.
        unsafe {
          first.cast::<u8>().byte_sub(1).as_ptr().write_volatile(0xEE);
        }
      }
      other => panic!("unknown slab ASan negative control mode: {other}"),
    }
    panic!("ASan slab negative control ({mode}) unexpectedly survived without ASan abort!");
  }

  let exe = std::env::current_exe().expect("current_exe");
  for mode in [
    "freelist_uaf",
    "freelist_overrun",
    "bitmap_uaf",
    "bitmap_overrun",
  ] {
    let out = std::process::Command::new(&exe)
      .args([
        "--exact",
        "c10_asan_slab_uaf_and_redzone_overrun_negative_controls",
        "--nocapture",
      ])
      .env("RARENA_SLAB_ASAN_NEG_CONTROL", mode)
      .env(
        "ASAN_OPTIONS",
        "detect_odr_violation=0:detect_leaks=0:abort_on_error=0:exitcode=77",
      )
      .output()
      .expect("spawn slab ASan negative control child");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
      !out.status.success(),
      "slab ASan negative control ({mode}) must fail; stdout={}",
      String::from_utf8_lossy(&out.stdout)
    );
    assert!(
      stderr.contains("AddressSanitizer") && stderr.contains("use-after-poison"),
      "slab ASan negative control ({mode}) stderr missing expected ASan report:\n{stderr}"
    );
  }
}
