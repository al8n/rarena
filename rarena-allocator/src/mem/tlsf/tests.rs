pub(crate) use invariants::{verify_composite_invariants, verify_standalone_invariants};

mod profile_tests {
  use core::{
    any::TypeId,
    mem::{align_of, size_of},
  };

  use super::super::{
    NONE, TlsfCore, TlsfSpanMeta, W, in_bin, mapping_insert, mapping_search, req_block_size,
    same_bin_from_raw,
  };
  use crate::mem::{
    config::{
      DefaultTlsfProfile, TestTlsfFl14, TlsfProfile, tlsf_fl_shift, tlsf_max_block_size,
      tlsf_min_block_size,
    },
    error::InitError,
    math::checked_align_up,
    options::TlsfOptions,
  };

  fn check_profile<P: TlsfProfile>() {
    let minimum = tlsf_min_block_size::<P>();
    let shift = tlsf_fl_shift::<P>();
    assert_eq!(mapping_insert::<P>(minimum), (0, 0));

    for exponent in shift..=P::FL_MAX {
      let power = 1usize << exponent;
      assert_eq!(mapping_insert::<P>(power), (exponent - shift, 0));

      // The smallest first-level class may contain fewer representable
      // sizes than second-level bins, especially on 32-bit SL5.
      let after = power + P::MIN_ALIGN;
      let after_bin = if after == power * 2 {
        (exponent + 1 - shift, 0)
      } else if exponent < P::SL_BITS {
        (0, 1)
      } else {
        (
          exponent - shift,
          P::MIN_ALIGN / (1usize << (exponent - P::SL_BITS)),
        )
      };
      assert_eq!(mapping_insert::<P>(after), after_bin);

      if exponent > shift {
        let preceding_exponent = exponent - 1;
        let (fl, sl) = if preceding_exponent < P::SL_BITS {
          (0, (power - P::MIN_ALIGN - minimum) / P::MIN_ALIGN)
        } else {
          let bin_width = 1usize << (preceding_exponent - P::SL_BITS);
          (
            preceding_exponent - shift,
            P::SL_LEN - P::MIN_ALIGN.div_ceil(bin_width),
          )
        };
        assert_eq!(mapping_insert::<P>(power - P::MIN_ALIGN), (fl, sl));
      }
    }

    let max_block = tlsf_max_block_size::<P>();
    assert_eq!(
      mapping_insert::<P>(max_block),
      (P::FL_COUNT - 1, P::SL_LEN - 1)
    );

    // At the exact lower boundary of the final bin, adding the rounding step
    // exceeds MAX_BLOCK_SIZE, so Step A must yield None and fall back to Step B.
    let last_bin_lo = (1usize << (P::FL_MAX + 1)) - (1usize << (P::FL_MAX - P::SL_BITS));
    assert_eq!(
      mapping_search::<P>(last_bin_lo - P::MIN_ALIGN),
      Some((P::FL_COUNT - 1, P::SL_LEN - 1))
    );
    assert_eq!(mapping_search::<P>(last_bin_lo), None);
    assert_eq!(mapping_search::<P>(max_block), None);
  }

  #[test]
  fn invalid_bins_are_empty_and_leave_both_tables_unchanged() {
    type P = TestTlsfFl14;
    let mut index = TlsfCore::<P>::new(
      #[cfg(rarena_asan_poison)]
      false,
    );
    let last = (P::FL_COUNT - 1, P::SL_LEN - 1);
    assert_eq!(index.head_slot(last).unwrap().insert(64), NONE);
    assert_eq!(index.fl_bitmap, 1u64 << last.0);
    assert_eq!(index.row_bits(last.0), 1u32 << last.1);
    let before = (index.fl_bitmap, index.sl_bitmap, index.blocks);
    for fl in [P::FL_COUNT, usize::MAX] {
      assert_eq!(index.row_bits(fl), 0);
    }
    for bin in [
      (P::FL_COUNT, 0),
      (last.0, P::SL_LEN),
      (usize::MAX, last.1),
      (last.0, usize::MAX),
    ] {
      assert_eq!(index.head(bin), NONE);
      assert!(index.head_mut(bin).is_none());
      assert!(index.head_slot(bin).is_none());
      assert_eq!((index.fl_bitmap, index.sl_bitmap, index.blocks), before);
    }
    assert_eq!(index.head(last), 64);
    assert_eq!(index.head_slot(last).unwrap().insert(128), 64);
    index.head_slot(last).unwrap().remove(64);
    assert_eq!((index.fl_bitmap, index.sl_bitmap, index.blocks), before);
    index.head_slot(last).unwrap().remove(NONE);
    assert_eq!(index.head(last), NONE);
    assert_eq!(index.fl_bitmap, 0);
    assert_eq!(index.row_bits(last.0), 0);
  }

  #[test]
  fn size_and_bin_boundaries_match_checked_rounding_and_insertion() {
    fn check<P: TlsfProfile>() {
      let min = tlsf_min_block_size::<P>();
      let max = tlsf_max_block_size::<P>();
      let max_step = (1usize << (P::FL_MAX - P::SL_BITS)) - 1;
      let check_boundary = |edge: usize| {
        for size in [
          edge - P::MIN_ALIGN,
          edge - 1,
          edge,
          edge + 1,
          edge + P::MIN_ALIGN,
        ] {
          let Some(request) = size.checked_sub(W) else {
            continue;
          };
          let expected = checked_align_up(size, P::MIN_ALIGN)
            .filter(|&bytes| bytes <= max)
            .map(|bytes| bytes.max(min));
          assert_eq!(req_block_size::<P>(request), expected, "block {size}");
          if size < min {
            continue;
          }

          let raw = size.ilog2() as usize;
          let step = (1usize << raw.saturating_sub(P::SL_BITS)) - 1;
          let search = (size <= max - max_step).then(|| mapping_insert::<P>(size + step));
          assert_eq!(mapping_search::<P>(size), search, "search {size}");
          if size > max {
            continue;
          }

          let bin = mapping_insert::<P>(size);
          assert!(in_bin::<P>(size, bin), "size {size}, bin {bin:?}");
          if size.is_multiple_of(P::MIN_ALIGN) {
            for larger in [size + P::MIN_ALIGN, size + min, max] {
              if larger <= size || larger > max {
                continue;
              }
              let other = mapping_insert::<P>(larger);
              let same = bin == other;
              assert_eq!(in_bin::<P>(size, other), same, "{size} vs {larger}");
              assert_eq!(in_bin::<P>(larger, bin), same, "{larger} vs {size}");
              assert_eq!(
                same_bin_from_raw::<P>(size, larger, raw),
                same,
                "{size} to {larger}"
              );
            }
          }
        }
      };

      for raw in tlsf_fl_shift::<P>()..=P::FL_MAX {
        let row = 1usize << raw;
        let width = 1usize << raw.saturating_sub(P::SL_BITS);
        for edge in (row..2 * row).step_by(width) {
          check_boundary(edge);
        }
      }
      check_boundary(max - max_step);
      check_boundary(max);
      check_boundary(max + P::MIN_ALIGN);
      assert_eq!(req_block_size::<P>(0), Some(min));
      assert_eq!(req_block_size::<P>(usize::MAX), None);
    }

    check::<DefaultTlsfProfile>();
    check::<TestTlsfFl14>();
    #[cfg(target_pointer_width = "64")]
    check::<crate::mem::config::TlsfSl4Align16Fl28>();
    #[cfg(target_pointer_width = "32")]
    check::<crate::mem::config::TlsfSl4Align8Fl28>();
  }

  #[test]
  fn profiles_map_power_boundaries_and_have_expected_sizes() {
    assert_eq!(size_of::<TlsfSpanMeta>(), 64);
    assert_eq!(align_of::<TlsfSpanMeta>(), 64);
    check_profile::<TestTlsfFl14>();
    check_profile::<DefaultTlsfProfile>();

    #[cfg(target_pointer_width = "64")]
    {
      use crate::mem::config::{TlsfSl4Align16Fl28, TlsfSl5Align16Fl32};

      check_profile::<TlsfSl4Align16Fl28>();
      check_profile::<TlsfSl5Align16Fl32>();
      let extra = if cfg!(rarena_asan_poison) { 8 } else { 0 };
      assert_eq!(size_of::<TlsfCore<TlsfSl4Align16Fl28>>(), 3_176 + extra);
      assert_eq!(size_of::<TlsfCore<TlsfSl5Align16Fl32>>(), 7_288 + extra);
      assert_eq!(align_of::<TlsfCore<TlsfSl4Align16Fl28>>(), 8);
      assert_eq!(align_of::<TlsfCore<TlsfSl5Align16Fl32>>(), 8);
      assert_eq!(
        TypeId::of::<DefaultTlsfProfile>(),
        TypeId::of::<TlsfSl5Align16Fl32>()
      );
    }

    #[cfg(target_pointer_width = "32")]
    {
      use crate::mem::config::{TlsfSl4Align8Fl28, TlsfSl5Align8Fl28};

      check_profile::<TlsfSl4Align8Fl28>();
      check_profile::<TlsfSl5Align8Fl28>();
      let alignment = align_of::<u64>().max(align_of::<usize>());
      let extra = usize::from(cfg!(rarena_asan_poison));
      let aligned_size = |size: usize| (size + extra + alignment - 1) & !(alignment - 1);
      assert_eq!(
        size_of::<TlsfCore<TlsfSl4Align8Fl28>>(),
        aligned_size(1_708)
      );
      assert_eq!(
        size_of::<TlsfCore<TlsfSl5Align8Fl28>>(),
        aligned_size(3_308)
      );
      assert_eq!(align_of::<TlsfCore<TlsfSl4Align8Fl28>>(), alignment);
      assert_eq!(align_of::<TlsfCore<TlsfSl5Align8Fl28>>(), alignment);
      assert_eq!(mapping_insert::<TlsfSl5Align8Fl28>(16), (0, 0));
      assert_eq!(mapping_insert::<TlsfSl5Align8Fl28>(24), (0, 1));
      assert_eq!(mapping_insert::<TlsfSl5Align8Fl28>(32), (1, 0));
      assert_eq!(
        TypeId::of::<DefaultTlsfProfile>(),
        TypeId::of::<TlsfSl5Align8Fl28>()
      );
    }
  }

  #[test]
  fn composite_span_is_checked_after_granule_rounding() {
    let opts = TlsfOptions::new().with_span_size(16 * 1024);
    assert_eq!(opts.validate_composite_span::<12, TestTlsfFl14>(), Ok(4));
    assert_eq!(
      opts.validate_composite_span::<16, TestTlsfFl14>(),
      Err(InitError::ExceedsProfileLimit)
    );
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[test]
  fn compact_profile_rejects_two_gib_standalone_span() {
    use crate::mem::options::{BackingKind, MemoryOptions, Options};

    #[cfg(target_pointer_width = "32")]
    use crate::mem::config::TlsfSl4Align8Fl28 as CompactProfile;
    #[cfg(target_pointer_width = "64")]
    use crate::mem::config::TlsfSl4Align16Fl28 as CompactProfile;

    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(2usize << 30),
    );
    assert_eq!(
      opts.validate_tlsf_standalone::<CompactProfile>(),
      Err(InitError::ExceedsProfileLimit)
    );
  }

  #[cfg(feature = "std")]
  #[test]
  fn tlsf_steps_are_constant_while_page_map_writes_scale() {
    let mut expected_steps = None;
    for count in [1u32, 4, 16, 64, 256] {
      let (steps, page_map_writes) = super::super::measure_tlsf_vs_pagemap_ops(count);
      assert!(steps > 0, "the measured allocation must succeed");
      assert_eq!(*expected_steps.get_or_insert(steps), steps);
      assert_eq!(page_map_writes, 2 * count as usize);
    }
  }
}

mod invariants {
  use super::super::*;
  use std::collections::{BTreeMap, BTreeSet};

  // Walk each span without consulting buckets. Only the header of an
  // allocated block is read, never its payload, even if it once held links.
  unsafe fn walk<P: TlsfProfile>(
    index: &TlsfCore<P>,
    root: NonNull<u8>,
    bounds: SpanBounds,
    free: &mut BTreeMap<usize, usize>,
  ) -> usize {
    let mut hdr = bounds.first_header;
    let mut prev_free = false;
    let mut live = 0;
    while hdr < bounds.end_sentinel {
      assert_eq!((root.addr().get() + hdr + W) % P::MIN_ALIGN, 0);
      // SAFETY: The validated first header and each physical successor are
      // initialized metadata words, read through the ASan-aware accessor.
      let word = unsafe { index.read_word(root, hdr) };
      assert_eq!(word & SPAN_FIRST_BIT != 0, hdr == bounds.first_header);
      assert_eq!(word & PREV_FREE_BIT != 0, prev_free);
      let size = word & SIZE_MASK;
      assert!(size >= tlsf_min_block_size::<P>() && size <= tlsf_max_block_size::<P>());
      assert_eq!(size % P::MIN_ALIGN, 0);
      assert!(size <= bounds.end_sentinel - hdr);
      let is_free = word & FREE_BIT != 0;
      if is_free {
        assert!(!prev_free, "uncoalesced neighbors at {hdr}");
        // SAFETY: The final word of every free block is its initialized footer.
        assert_eq!(unsafe { index.read_word(root, hdr + size - W) }, hdr);
        assert!(free.insert(hdr, size).is_none());
      } else {
        live += 1;
      }
      prev_free = is_free;
      hdr += size;
    }
    assert_eq!(hdr, bounds.end_sentinel);
    // SAFETY: The span includes this separate initialized sentinel word.
    assert_eq!(
      unsafe { index.read_word(root, hdr) },
      if prev_free { PREV_FREE_BIT } else { 0 }
    );
    live
  }

  unsafe fn check_index<P: TlsfProfile>(
    index: &TlsfCore<P>,
    root: NonNull<u8>,
    mut free: BTreeMap<usize, usize>,
  ) {
    let count = free.len();
    let bytes = free.values().sum::<usize>();
    let largest = free.values().copied().max().unwrap_or(0);
    let mut fl_bits = 0u64;
    assert_eq!(index.blocks.as_ref().len(), P::FL_COUNT);
    assert_eq!(index.sl_bitmap.as_ref().len(), P::FL_COUNT);
    for (fl, row) in index.blocks.as_ref().iter().enumerate() {
      let mut sl_bits = 0u32;
      assert_eq!(row.as_ref().len(), P::SL_LEN);
      for (sl, &head) in row.as_ref().iter().enumerate() {
        if head != NONE {
          sl_bits |= 1 << sl;
        }
        let mut prev = NONE;
        let mut hdr = head;
        while hdr != NONE {
          // Remove before dereferencing a link target. Duplicates, cycles
          // and phantom links all fail before an untrusted offset is read.
          let size = free.remove(&hdr).expect("duplicate or phantom free block");
          let exponent = size.ilog2() as usize;
          let base = 1usize << exponent;
          let unit = if exponent < P::SL_BITS {
            P::MIN_ALIGN
          } else {
            base / P::SL_LEN
          };
          assert_eq!(fl, exponent - tlsf_min_block_size::<P>().ilog2() as usize);
          assert_eq!(sl, (size - base) / unit);
          // SAFETY: The independent physical walk identified a free block
          // of at least four words. Both link words are initialized.
          unsafe {
            assert_eq!(index.read_word(root, hdr + 2 * W), prev);
            prev = hdr;
            hdr = index.read_word(root, hdr + W);
          }
        }
      }
      assert_eq!(index.sl_bitmap.as_ref().get(fl), Some(&sl_bits));
      if sl_bits != 0 {
        fl_bits |= 1 << fl;
      }
    }
    assert_eq!(index.fl_bitmap, fl_bits);
    assert!(free.is_empty(), "unindexed physical free blocks");
    // SAFETY: Every reachable node was just matched to a physical free block.
    let stats = unsafe { index.stats(root, 0, 0, 0) };
    assert_eq!(stats.free_blocks, count);
    assert_eq!(stats.free_bytes, bytes);
    assert_eq!(stats.largest_free_block_bytes, largest);
  }

  /// # Safety
  /// The index owns the initialized standalone span at root. Its physical
  /// metadata stays accessible and stable throughout the walk.
  pub(crate) unsafe fn verify_standalone_invariants<P: TlsfProfile>(
    index: &TlsfCore<P>,
    root: NonNull<u8>,
    usable_len: usize,
  ) -> usize {
    let bounds = SpanBounds::new::<P>(root, usable_len, 0, usable_len).unwrap();
    let mut free = BTreeMap::new();
    // SAFETY: The caller supplies the initialized span for this index.
    unsafe {
      let live = walk(index, root, bounds, &mut free);
      check_index(index, root, free);
      live
    }
  }

  /// # Safety
  /// The pool and engine are paired. Their physical headers and all
  /// descriptors identified by TLSF tags are initialized and stable.
  pub(crate) unsafe fn verify_composite_invariants<P: TlsfProfile, C: Config>(
    engine: &SpanTlsf<P, C>,
    pool: &GranulePool<C>,
  ) -> usize {
    pool.verify_invariants();
    assert_eq!(engine.root.addr().get(), pool.root_addr());
    let mut free = BTreeMap::new();
    let mut ids = BTreeSet::new();
    let mut cached = BTreeMap::new();
    let mut live = 0;
    let mut active = 0;
    let mut short = 0;
    let mut g = 0;
    let offset =
      |g| pool.metadata_reserved_bytes() + granules_to_bytes(g, C::GRANULE_SHIFT).unwrap();
    let (bump, _, free_head, _) = engine.descriptors.allocation_state();
    while g < pool.num_data_granules() {
      let Some(id) = pool.tlsf_span_id(offset(g)) else {
        g += 1;
        continue;
      };
      assert!(id < bump && id != free_head && ids.insert(id));
      // SAFETY: Only committed, Live IDs may be present in TLSF page tags.
      let meta = unsafe { engine.descriptors.get(id) };
      assert_eq!(meta.span.start, g);
      assert!(meta.span.count <= engine.span_granules);
      assert!(meta.span.count <= pool.num_data_granules() - g);
      short += usize::from(meta.span.count < engine.span_granules);
      let end = g + meta.span.count;
      assert_eq!(meta.span.offset, offset(g));
      assert_eq!(meta.span.bytes, offset(end) - offset(g));
      for page in g..end {
        assert_eq!(pool.tlsf_span_id(offset(page)), Some(id));
      }
      let bounds =
        SpanBounds::new::<P>(engine.root, engine.usable_len, offset(g), offset(end)).unwrap();
      assert_eq!(bounds.first_header, meta.first_hdr_off);
      assert_eq!(bounds.end_sentinel, meta.sentinel_off);
      // SAFETY: Each checked descriptor owns one initialized span.
      let blocks = unsafe { walk(&engine.core, engine.root, bounds, &mut free) };
      assert_eq!(blocks, meta.live_allocs);
      if blocks == 0 {
        assert_eq!(meta.cache_state, SpanState::EmptyCached);
        assert_eq!(meta.span.count, engine.span_granules);
        assert_eq!(free.get(&meta.first_hdr_off), Some(&bounds.initial_size));
        cached.insert(id, (meta.prev, meta.next));
      } else {
        assert_eq!(meta.cache_state, SpanState::Active);
        assert_eq!((meta.prev, meta.next), (DESC_NONE, DESC_NONE));
        active += 1;
      }
      live += blocks;
      g = end;
    }
    assert_eq!(active, engine.active_spans);
    assert_eq!(short, engine.short_spans);
    assert_eq!(cached.len(), engine.empty_spans_cached);
    assert!(cached.len() <= engine.options.empty_span_cache_limit());
    let mut prev = DESC_NONE;
    let mut id = engine.empty_span_list;
    while id != DESC_NONE {
      let (back, next) = cached
        .remove(&id)
        .expect("duplicate or phantom cache member");
      assert_eq!(back, prev);
      prev = id;
      id = next;
    }
    assert!(cached.is_empty());
    // SAFETY: The physical walk covered every TLSF-tagged extent in the pool.
    unsafe { check_index(&engine.core, engine.root, free) };
    assert_eq!(live, engine.live_allocs());
    live
  }
}

mod span_tests {
  use super::super::*;
  use super::invariants::verify_composite_invariants;
  use crate::mem::{
    LocalTlsfArena, Options,
    granule::{FaultPoint, MetadataLayout},
  };
  use core::{alloc::Allocator, mem::MaybeUninit};

  const G: usize = 4096;
  const A: usize = DefaultTlsfProfile::MIN_ALIGN;
  type Engine = CompositeTlsf<DefaultTlsfProfile, 12>;
  type Pool = GranuleSpanPool<12>;

  fn check_for<P: TlsfProfile>(engine: &CompositeTlsf<P, 12>, pool: &Pool, live: usize) {
    // SAFETY: Tests inspect a stable engine paired with its original pool.
    assert_eq!(unsafe { verify_composite_invariants(engine, pool) }, live);
  }

  fn check(engine: &Engine, pool: &Pool, live: usize) {
    check_for(engine, pool, live);
  }

  fn with_engine_for<P: TlsfProfile, const N: usize>(
    opts: TlsfOptions,
    test: impl FnOnce(&mut CompositeTlsf<P, 12>, &mut Pool),
  ) {
    // Supply actual 8 KiB alignment even under symbolic alignment checking.
    #[repr(C, align(8192))]
    struct Pages<const BYTES: usize>([MaybeUninit<u8>; BYTES]);
    let mut storage = Box::<Pages<N>>::new_uninit();
    let root = NonNull::from(storage.as_mut()).cast::<u8>();
    let layout = MetadataLayout::new::<12>(N, 2).unwrap();
    // SAFETY: N bytes of unique storage back these tables. Leave every
    // descriptor slot genuinely uninitialized until the pool writes it.
    let mut pool = unsafe {
      root.as_ptr().write_bytes(0, layout.metadata_reserved_bytes);
      Pool::new(
        root,
        layout,
        #[cfg(rarena_asan_poison)]
        true,
      )
    };
    // SAFETY: Directory 1 is fresh and reserved exclusively for this engine.
    let mut engine = unsafe {
      CompositeTlsf::<P, 12>::new(
        &mut pool,
        1,
        opts,
        true,
        #[cfg(rarena_asan_poison)]
        true,
      )
    }
    .unwrap();
    check_for(&engine, &pool, 0);
    test(&mut engine, &mut pool);
    check_for(&engine, &pool, 0);
    assert_eq!(engine.empty_spans_cached, 0);
    assert_eq!(
      pool.free_granule_count() + engine.descriptors.meta_granules(),
      pool.num_data_granules()
    );
    #[cfg(rarena_asan_poison)]
    // SAFETY: The owned Box still backs all N bytes. No engine access follows.
    unsafe {
      restore(root, N);
    }
  }

  fn with_engine<const N: usize>(opts: TlsfOptions, test: impl FnOnce(&mut Engine, &mut Pool)) {
    with_engine_for::<DefaultTlsfProfile, N>(opts, test);
  }

  fn addr(block: NonNull<[u8]>) -> usize {
    block.cast::<u8>().addr().get()
  }

  #[test]
  fn c6_fresh_span_fit_and_faults_rollback_before_live_construction() {
    let opts = TlsfOptions::new()
      .with_span_size(G)
      .with_empty_span_cache_limit(0);
    with_engine::<{ 8 * G }>(opts, |engine, pool| {
      let small = Layout::new::<u8>();
      // No 8 KiB-aligned payload can lie strictly inside a 4 KiB granule.
      let impossible = Layout::from_size_align(1, 2 * G).unwrap();
      let points = [
        FaultPoint::Reserved,
        FaultPoint::Acquired,
        FaultPoint::Validated,
      ];
      for pass in 0..2 {
        let before = engine.descriptors.allocation_state();
        let free = pool.free_granule_count();
        for fault in points.into_iter().map(Some).chain([None]) {
          let layout = if let Some(point) = fault {
            engine.descriptors.fail_at(point, 0);
            small
          } else {
            impossible
          };
          assert!(engine.allocate(pool, layout, false).is_err());
          check(engine, pool, 0);
          assert_eq!(engine.descriptors.live_constructions, pass);
          assert_eq!(engine.descriptors.allocation_state(), before);
          assert_eq!(pool.free_granule_count(), free);
          assert_eq!(pool.largest_free_span_granules(), free);
        }

        // A single byte exercises the 32-bit SL5 minimum-size bin as well.
        let block = engine.allocate(pool, small, true).unwrap();
        check(engine, pool, 1);
        assert_eq!(engine.descriptors.live_constructions, pass + 1);
        assert_eq!(block.len(), tlsf_min_block_size::<DefaultTlsfProfile>() - W);
        assert_eq!(pool.tlsf_span_id(addr(block) - pool.root_addr()), Some(0));
        // SAFETY: The complete returned payload was explicitly zeroed.
        unsafe {
          for i in 0..block.len() {
            assert_eq!(block.cast::<u8>().byte_add(i).as_ptr().read(), 0);
          }
          assert_eq!(engine.deallocate(pool, addr(block)), block.len());
        }
        check(engine, pool, 0);
        // The next pass exercises the detached FreeLink rollback path.
        assert_eq!(engine.descriptors.allocation_state().2, 0);
      }
    });
  }

  #[test]
  fn c6_cache_reactivation_direct_retirement_limit_and_purge() {
    let opts = TlsfOptions::new()
      .with_span_size(G + 1)
      .with_empty_span_cache_limit(2);
    // Each span rounds to two pages, with room for exactly three spans.
    with_engine::<{ 8 * G }>(opts, |engine, pool| {
      let full = Layout::from_size_align(2 * G - A - W, 1).unwrap();
      let first = engine.allocate(pool, full, false).unwrap();
      check(engine, pool, 1);
      let second = engine.allocate(pool, full, false).unwrap();
      check(engine, pool, 2);
      let last = engine.allocate(pool, full, false).unwrap();
      check(engine, pool, 3);
      assert!(engine.allocate(pool, full, false).is_err());
      check(engine, pool, 3);
      assert_eq!(engine.descriptors.live_constructions, 3);
      assert_eq!(engine.descriptors.allocation_state().2, DESC_NONE);
      for (block, live) in [(first, 2), (second, 1), (last, 0)] {
        // SAFETY: Each full-span block is returned exactly once.
        unsafe { engine.deallocate(pool, addr(block)) };
        check(engine, pool, live);
      }
      assert_eq!(engine.stats().empty_cached_spans, 2);
      assert_eq!(pool.free_granule_count(), 2);
      let hit = engine.allocate(pool, Layout::new::<u8>(), false).unwrap();
      check(engine, pool, 1);
      assert_eq!(addr(hit), addr(second));
      assert_eq!(engine.descriptors.live_constructions, 3);
      assert_eq!(engine.stats().empty_cached_spans, 1);
      assert_eq!(engine.purge_to_pool(pool), 2 * G);
      check(engine, pool, 1);
      assert_eq!(engine.purge_to_pool(pool), 0);
      check(engine, pool, 1);
      // SAFETY: The reactivated span was live throughout both purges.
      unsafe { engine.deallocate(pool, addr(hit)) };
      check(engine, pool, 0);
      assert_eq!(engine.set_empty_span_cache_limit(pool, 0), 2 * G);
      check(engine, pool, 0);
      assert_eq!(engine.stats().empty_span_cache_limit, 0);
      assert_eq!(engine.stats().free_blocks, 0);
      let direct = engine.allocate(pool, full, false).unwrap();
      check(engine, pool, 1);
      // SAFETY: The last free now retires directly without publishing a block.
      unsafe { engine.deallocate(pool, addr(direct)) };
      check(engine, pool, 0);
      assert_eq!(engine.stats().free_blocks, 0);
    });
  }

  #[test]
  fn c6_partial_bin_scan_reactivates_a_non_head_cached_span() {
    // The two empty blocks share the 256 KiB bin. Starting at 3G and 68G
    // respectively, only the former can fit an 8 KiB-aligned 64G block.
    let opts = TlsfOptions::new().with_span_size(65 * G);
    with_engine::<{ 133 * G }>(opts, |engine, pool| {
      let full = Layout::from_size_align(65 * G - A - W, 1).unwrap();
      let first = engine.allocate(pool, full, false).unwrap();
      check(engine, pool, 1);
      let second = engine.allocate(pool, full, false).unwrap();
      check(engine, pool, 2);
      assert_eq!(addr(first) - pool.root_addr(), 3 * G + A);
      assert_eq!(addr(second) - pool.root_addr(), 68 * G + A);
      // SAFETY: Return these two disjoint live blocks. The last one is the head of the bin.
      unsafe { engine.deallocate(pool, addr(first)) };
      check(engine, pool, 1);
      unsafe { engine.deallocate(pool, addr(second)) };
      check(engine, pool, 0);
      let layout = Layout::from_size_align(64 * G - W, 2 * G).unwrap();
      let hit = engine.allocate(pool, layout, false).unwrap();
      check(engine, pool, 1);
      assert_eq!(addr(hit) - pool.root_addr(), 4 * G);
      assert_eq!(engine.empty_span_list, 1);
      assert_eq!(engine.descriptors.live_constructions, 2);
      // SAFETY: The aligned allocation remains live and owns the first span.
      unsafe { engine.deallocate(pool, addr(hit)) };
      check(engine, pool, 0);
      assert_eq!(engine.purge_to_pool(pool), 130 * G);
    });
  }

  #[test]
  fn c6_last_bin_lower_boundary_uses_step_b_instead_of_cached_span() {
    use crate::mem::config::TestTlsfFl14;

    // Two 32 KiB spans (8 * 4 KiB each) + 1 metadata granule + 1 descriptor granule = 18 * G.
    let opts = TlsfOptions::new()
      .with_span_size(8 * G)
      .with_empty_span_cache_limit(1);
    with_engine_for::<TestTlsfFl14, { 18 * G }>(opts, |engine, pool| {
      // Leave a 512-byte-aligned 31_232 B free block in span 1 (bin (FL_COUNT - 1, 14)).
      let keep_layout = Layout::from_size_align(1520 - W, TestTlsfFl14::MIN_ALIGN).unwrap();
      let big_layout = Layout::from_size_align(32_000 - W, TestTlsfFl14::MIN_ALIGN).unwrap();
      // Required block size 30_736 (bin (FL_COUNT - 1, 14)), search key 31_744 (exact lower
      // boundary of final bin where rounded search key exceeds MAX_BLOCK_SIZE = 32_752).
      let mid_layout = Layout::from_size_align(30_736 - W, 512).unwrap();

      let keep = engine.allocate(pool, keep_layout, false).unwrap();
      check_for(engine, pool, 1);

      let big1 = engine.allocate(pool, big_layout, false).unwrap();
      check_for(engine, pool, 2);
      // SAFETY: big1 is live and exclusively owned in span 2.
      unsafe { engine.deallocate(pool, addr(big1)) };
      check_for(engine, pool, 1);
      assert_eq!(engine.stats().empty_cached_spans, 1);

      // Step A must return None at search_size = 31_744 so Step B reuses span 1's aligned block
      // and leaves the cached second span intact.
      let mid = engine.allocate(pool, mid_layout, false).unwrap();
      check_for(engine, pool, 2);
      assert!(addr(mid).is_multiple_of(512));
      assert_eq!(engine.stats().empty_cached_spans, 1);

      // The cached second span must still be available for a full-size allocation.
      let big2 = engine.allocate(pool, big_layout, false).unwrap();
      check_for(engine, pool, 3);
      assert_eq!(engine.stats().empty_cached_spans, 0);
      assert_eq!(engine.descriptors.live_constructions, 2);

      // SAFETY: Return all three live blocks before pool drain.
      unsafe {
        engine.deallocate(pool, addr(big2));
        engine.deallocate(pool, addr(mid));
        engine.deallocate(pool, addr(keep));
      }
      assert_eq!(engine.purge_to_pool(pool), 8 * G);
    });
  }

  #[repr(align(64))]
  struct Storage<const N: usize>([MaybeUninit<u8>; N]);

  #[test]
  fn c6_sole_2064_byte_free_block_reaches_step_b_with_no_higher_mask() {
    let mut bytes = Storage([MaybeUninit::uninit(); G]);
    let mut arena = LocalTlsfArena::<DefaultTlsfProfile>::try_from_slice(
      &mut bytes.0[..2064 + A],
      Options::new(),
    )
    .unwrap();
    arena.verify_invariants();
    let stats = arena.stats().unwrap().tlsf.unwrap();
    assert_eq!((stats.free_blocks, stats.free_bytes), (1, 2064));
    let layout = Layout::from_size_align(2064 - W, 1).unwrap();
    let block = arena.allocate(layout).unwrap();
    arena.verify_invariants();
    assert_eq!(block.len(), layout.size());
    assert_eq!(arena.stats().unwrap().tlsf.unwrap().free_blocks, 0);
    // SAFETY: This is the sole live allocation, with its requested layout.
    unsafe { arena.deallocate(block.cast(), layout) };
    arena.verify_invariants();
  }

  enum Merge {
    Backward,
    Forward,
    Shrink,
  }

  fn check_same_bin_merge(merge: Merge) {
    const M: usize = tlsf_min_block_size::<DefaultTlsfProfile>();
    const BLOCK: usize = 2048;
    const PEERS: usize = PARTIAL_BIN_SCAN_LIMIT + 1;
    const BASE: usize = A + (PEERS + 1) * (BLOCK + M);

    // On both word widths, adding M stays in [2048, 2112) but Step A
    // rounds the enlarged request up to the next bin.
    let bin = mapping_insert::<DefaultTlsfProfile>(BLOCK);
    assert_eq!(mapping_insert::<DefaultTlsfProfile>(BLOCK + M), bin);
    assert!(mapping_search::<DefaultTlsfProfile>(BLOCK + M).unwrap() > bin);
    let layout = |size| Layout::from_size_align(size - W, A).unwrap();
    let small = layout(M);
    let peer = layout(BLOCK);
    let (left, right, retained) = match merge {
      Merge::Backward => (peer, small, 0),
      Merge::Forward => (small, peer, 0),
      Merge::Shrink => (layout(2 * M), peer, M),
    };
    let mut bytes = Storage([MaybeUninit::uninit(); BASE + M]);
    let mut arena = LocalTlsfArena::<DefaultTlsfProfile>::try_from_slice(
      &mut bytes.0[..BASE + retained],
      Options::new(),
    )
    .unwrap();
    let first = arena.allocate(left).unwrap();
    let second = arena.allocate(right).unwrap();
    let expected = addr(first) + retained;
    let (neighbor, target) = match merge {
      Merge::Backward => (first, second),
      Merge::Forward | Merge::Shrink => (second, first),
    };
    let peers = core::array::from_fn::<_, PEERS, _>(|_| {
      let guard = arena.allocate(small).unwrap();
      (guard, arena.allocate(peer).unwrap())
    });

    // SAFETY: The neighbor and each guarded peer are live with layout peer.
    // Free one before the neighbor and a full scan's worth after it so
    // both of the neighbor's links are populated.
    unsafe {
      arena.deallocate(peers[0].1.cast(), peer);
      arena.deallocate(neighbor.cast(), peer);
      for &(_, block) in &peers[1..] {
        arena.deallocate(block.cast(), peer);
      }
    }
    let stats = arena.stats().unwrap().tlsf.unwrap();
    assert_eq!(stats.free_blocks, PEERS + 1);
    assert_eq!(stats.largest_free_block_bytes, BLOCK);

    // SAFETY: The target is still live with its original layout.
    let kept = unsafe {
      if matches!(merge, Merge::Shrink) {
        let shrunk = arena.shrink(target.cast(), left, small).unwrap();
        assert_eq!(addr(shrunk), addr(first));
        Some(shrunk)
      } else {
        arena.deallocate(target.cast(), small);
        None
      }
    };
    arena.verify_invariants();
    let merged = layout(BLOCK + M);
    let hit = arena.allocate(merged).unwrap();
    assert_eq!(addr(hit), expected);
    arena.verify_invariants();

    // SAFETY: Only the new allocation, retained prefix and guards remain live.
    unsafe {
      arena.deallocate(hit.cast(), merged);
      if let Some(prefix) = kept {
        arena.deallocate(prefix.cast(), small);
      }
      for (guard, _) in peers {
        arena.deallocate(guard.cast(), small);
      }
    }
    arena.verify_invariants();
  }

  #[test]
  fn c6_same_bin_backward_merge_promotes_the_only_fit() {
    check_same_bin_merge(Merge::Backward);
  }

  #[test]
  fn c6_same_bin_forward_merge_promotes_the_only_fit() {
    check_same_bin_merge(Merge::Forward);
  }

  #[test]
  fn c6_same_bin_shrink_promotes_the_only_fit() {
    check_same_bin_merge(Merge::Shrink);
  }

  #[test]
  fn c6_growth_and_coalescing_exclude_live_successor_and_sentinel() {
    let m = tlsf_min_block_size::<DefaultTlsfProfile>();
    let mut bytes = Storage([MaybeUninit::uninit(); G]);
    let mut arena = LocalTlsfArena::<DefaultTlsfProfile>::try_from_slice(
      &mut bytes.0[..2 * m + A],
      Options::new(),
    )
    .unwrap();
    let small = Layout::new::<u8>();
    let larger = Layout::from_size_align(m, 1).unwrap();
    let first = arena.allocate(small).unwrap();
    arena.verify_invariants();
    let second = arena.allocate(small).unwrap();
    arena.verify_invariants();
    assert_eq!(addr(second), addr(first) + m);
    // SAFETY: Both blocks are live. Initialize their entire returned lengths.
    unsafe {
      first.cast::<u8>().as_ptr().write_bytes(0xa5, first.len());
      second.cast::<u8>().as_ptr().write_bytes(0x5a, second.len());
    }
    for block in [first, second] {
      // SAFETY: small fits both live blocks, and larger exceeds their capacity.
      assert!(unsafe { arena.grow_zeroed(block.cast(), small, larger) }.is_err());
      arena.verify_invariants();
      for (guard, tag) in [(first, 0xa5), (second, 0x5a)] {
        for i in 0..guard.len() {
          // SAFETY: Both failed resizes preserve the full initialized blocks.
          assert_eq!(
            unsafe { guard.cast::<u8>().byte_add(i).as_ptr().read() },
            tag
          );
        }
      }
    }
    // SAFETY: The failed grows kept both original allocations live.
    unsafe { arena.deallocate(first.cast(), small) };
    arena.verify_invariants();
    assert_eq!(arena.stats().unwrap().tlsf.unwrap().free_bytes, m);
    // SAFETY: The successor remained live when its predecessor was freed.
    unsafe { arena.deallocate(second.cast(), small) };
    arena.verify_invariants();
    assert_eq!(arena.stats().unwrap().tlsf.unwrap().free_bytes, 2 * m);
  }

  #[test]
  fn c5_tlsf_post_init_base_residues_and_absolute_alignment() {
    let mut bytes = Storage([MaybeUninit::uninit(); G]);
    for residue in [0, 16, 32, 48] {
      let mut arena = LocalTlsfArena::<DefaultTlsfProfile>::try_from_slice(
        &mut bytes.0[residue..],
        Options::new(),
      )
      .unwrap();
      let small = Layout::new::<u8>();
      let first = arena.allocate(small).unwrap();
      arena.verify_invariants();
      // The first unpadded payload is A bytes past the actual usable root.
      assert_eq!((addr(first) - A) % 64, residue);
      assert_eq!(arena.stats().unwrap().pool.usable_window_bytes, G - residue);
      let aligned = Layout::from_size_align(79, 256).unwrap();
      let next = arena.allocate(aligned).unwrap();
      arena.verify_invariants();
      assert_eq!(addr(next) % aligned.align(), 0);
      // SAFETY: These are distinct live allocations with their original layouts.
      unsafe { arena.deallocate(first.cast(), small) };
      arena.verify_invariants();
      // SAFETY: The aligned allocation is still live after freeing its predecessor.
      unsafe { arena.deallocate(next.cast(), aligned) };
      arena.verify_invariants();
    }
  }

  #[test]
  fn c6_in_place_grow_zeroed_splits_then_absorbs_and_shrink_coalesces() {
    let opts = TlsfOptions::new()
      .with_span_size(G)
      .with_empty_span_cache_limit(0);
    with_engine::<{ 8 * G }>(opts, |engine, pool| {
      let m = tlsf_min_block_size::<DefaultTlsfProfile>();
      let small = Layout::new::<u8>();
      let split = Layout::from_size_align(4 * m - W, 1).unwrap();
      // A remnant of one alignment unit is smaller than M on both defaults.
      let absorb = Layout::from_size_align(G - 2 * A - W, 1).unwrap();
      let mut block = engine.allocate(pool, small, false).unwrap();
      check(engine, pool, 1);
      for (larger, expected) in [(split, 4 * m - W), (absorb, G - A - W)] {
        // SAFETY: small fits this live block. Fill its slack with a nonzero
        // value before asking for an explicitly zeroed extension.
        unsafe { block.cast::<u8>().as_ptr().write_bytes(0x71, block.len()) };
        // SAFETY: The original block is still live and exclusively owned.
        assert_eq!(unsafe { engine.usable_len(addr(block)) }, block.len());
        // SAFETY: The new layout grows the exclusively owned live block.
        let grown =
          unsafe { engine.resize_in_place(addr(block), small, larger, Resize::GrowZeroed) }
            .unwrap();
        check(engine, pool, 1);
        assert_eq!(addr(grown), addr(block));
        assert_eq!(grown.len(), expected);
        assert_eq!(engine.stats().free_bytes, G - A - expected - W);
        for i in 0..expected {
          // SAFETY: The first byte was initialized above. GrowZeroed
          // initializes every other returned byte, including absorbed slack.
          let byte = unsafe { grown.cast::<u8>().byte_add(i).as_ptr().read() };
          assert_eq!(byte, if i == 0 { 0x71 } else { 0 });
        }
        // SAFETY: The grown block is still live and exclusively owned.
        assert_eq!(unsafe { engine.usable_len(addr(grown)) }, expected);
        // SAFETY: larger is the most recently requested layout. The first
        // iteration splits a tail next to the existing free successor.
        let shrunk =
          unsafe { engine.resize_in_place(addr(grown), larger, small, Resize::Shrink) }.unwrap();
        check(engine, pool, 1);
        assert_eq!(shrunk.len(), m - W);
        assert_eq!(engine.stats().free_blocks, 1);
        assert_eq!(engine.stats().free_bytes, G - A - m);
        block = shrunk;
      }
      // SAFETY: Return the final shrunk allocation exactly once.
      unsafe { engine.deallocate(pool, addr(block)) };
    });
  }

  #[test]
  fn c6_failed_realign_preserves_all_returned_bytes_with_a_fitting_layout() {
    let mut bytes = Storage([MaybeUninit::uninit(); G]);
    let options = Options::new().with_tlsf(TlsfOptions::new().with_split_threshold(usize::MAX));
    let mut arena =
      LocalTlsfArena::<DefaultTlsfProfile>::try_from_slice(&mut bytes.0, options).unwrap();
    let block = arena.allocate(Layout::new::<u8>()).unwrap();
    arena.verify_invariants();
    assert_eq!(block.len(), G - A - W);
    assert_ne!(addr(block) % (2 * A), 0);
    let old = Layout::from_size_align(73, 1).unwrap();
    let before = arena.stats().unwrap();
    // SAFETY: Every byte of this sole allocation belongs to the caller.
    unsafe { block.cast::<u8>().as_ptr().write_bytes(0xe3, block.len()) };
    for size in [128, 16] {
      let new = Layout::from_size_align(size, 2 * A).unwrap();
      // SAFETY: old has the requested alignment and a fitting size. Both
      // operations require relocation, and failure retains ownership.
      let result = unsafe {
        if size > old.size() {
          arena.grow_zeroed(block.cast(), old, new)
        } else {
          arena.shrink(block.cast(), old, new)
        }
      };
      assert!(result.is_err());
      arena.verify_invariants();
      assert_eq!(arena.stats().unwrap(), before);
      for i in 0..block.len() {
        // SAFETY: Both errors leave the full original block initialized.
        assert_eq!(
          unsafe { block.cast::<u8>().byte_add(i).as_ptr().read() },
          0xe3
        );
      }
    }
    // SAFETY: Neither failed operation consumed the allocation.
    unsafe { arena.deallocate(block.cast(), old) };
    arena.verify_invariants();
  }

  #[cfg(all(rarena_asan_poison, any(feature = "std", feature = "alloc")))]
  #[test]
  fn c6_asan_live_payloads_headers_sentinel_and_freed_bytes() {
    use crate::mem::{BackingKind, MemoryOptions};

    unsafe extern "C" {
      fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
    }

    let m = tlsf_min_block_size::<DefaultTlsfProfile>();
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(2 * m + A),
    );
    let mut arena = LocalTlsfArena::<DefaultTlsfProfile>::try_new(opts).unwrap();
    let small = Layout::new::<u8>();
    let first = arena.allocate(small).unwrap();
    arena.verify_invariants();
    let second = arena.allocate(small).unwrap();
    arena.verify_invariants();
    let check_shadow = |block: NonNull<[u8]>, freed: bool| {
      for i in 0..=block.len() {
        // SAFETY: ASan only queries shadow state. The backing still exists,
        // including the header or sentinel just past the returned bytes.
        let poisoned =
          unsafe { __asan_address_is_poisoned(block.cast::<u8>().byte_add(i).as_ptr()) != 0 };
        assert_eq!(poisoned, freed || i == block.len());
      }
    };
    check_shadow(first, false);
    check_shadow(second, false);
    // SAFETY: The first allocation is live and disjoint from the second.
    unsafe { arena.deallocate(first.cast(), small) };
    arena.verify_invariants();
    check_shadow(first, true);
    check_shadow(second, false);
    // SAFETY: The second allocation is still live.
    unsafe { arena.deallocate(second.cast(), small) };
    arena.verify_invariants();
    check_shadow(first, true);
    check_shadow(second, true);
  }

  #[test]
  fn c11_composite_tlsf_long_running_span_reclamation_and_purge() {
    let opts = TlsfOptions::new()
      .with_span_size(2 * G)
      .with_empty_span_cache_limit(2);
    // 16 data-plus-metadata granules let multiple 2-granule spans churn and recycle.
    with_engine::<{ 16 * G }>(opts, |engine, pool| {
      let waves: usize = if cfg!(miri) { 4 } else { 20 };
      let mut prev_anchor: Option<usize> = None;
      let mut stable_meta_granules = None;

      for wave in 0..waves {
        let mut live: Vec<usize> = Vec::new();
        for i in 0..6 {
          let sz = 256 + ((wave * 7 + i * 193) % 1536);
          let align = if i.is_multiple_of(3) { 64 } else { A };
          let layout = Layout::from_size_align(sz, align).unwrap();
          let blk = engine.allocate(pool, layout, false).expect("wave alloc");
          assert!(addr(blk).is_multiple_of(align));
          live.push(addr(blk));
        }

        // Hold one anchor across the wave boundary, releasing the previous wave's anchor.
        let anchor_layout = Layout::from_size_align(512, 32).unwrap();
        let anchor = engine
          .allocate(pool, anchor_layout, true)
          .expect("anchor alloc");
        let anchor_addr = addr(anchor);
        if let Some(old_addr) = prev_anchor.take() {
          // SAFETY: old_addr is a live allocation from the previous wave.
          unsafe { engine.deallocate(pool, old_addr) };
        }
        prev_anchor = Some(anchor_addr);

        for a in live.drain(..) {
          // SAFETY: each address is a live allocation from this wave.
          unsafe { engine.deallocate(pool, a) };
        }

        check(engine, pool, 1);
        let st = engine.stats();
        assert!(st.empty_cached_spans <= 2);
        let meta_g = engine.descriptors.meta_granules();
        if let Some(prev_meta) = stable_meta_granules {
          assert_eq!(
            meta_g, prev_meta,
            "metadata granules must not creep across waves"
          );
        } else {
          stable_meta_granules = Some(meta_g);
        }
      }

      if let Some(old_addr) = prev_anchor.take() {
        // SAFETY: final anchor is still live.
        unsafe { engine.deallocate(pool, old_addr) };
      }
      check(engine, pool, 0);

      // Explicit purge drains cached empty spans back to the pool and is idempotent.
      let cached_before = engine.stats().empty_cached_spans;
      let returned1 = engine.purge_to_pool(pool);
      assert_eq!(returned1, cached_before * 2 * G);
      assert_eq!(engine.purge_to_pool(pool), 0);
      check(engine, pool, 0);
      assert_eq!(engine.stats().active_spans, 0);
      assert_eq!(engine.stats().empty_cached_spans, 0);
      assert_eq!(engine.stats().free_blocks, 0);
      assert_eq!(
        pool.free_granule_count() + engine.descriptors.meta_granules(),
        pool.num_data_granules()
      );
      assert_eq!(pool.largest_free_span_granules(), pool.free_granule_count());

      // Next wave can reclaim full span capacity after purge.
      let full_span_layout = Layout::from_size_align(2 * G - A - W, A).unwrap();
      let reused = engine
        .allocate(pool, full_span_layout, false)
        .expect("full span reuse after purge");
      check(engine, pool, 1);
      // SAFETY: reused is live.
      unsafe { engine.deallocate(pool, addr(reused)) };
      assert_eq!(engine.purge_to_pool(pool), 2 * G);
      assert_eq!(engine.purge_to_pool(pool), 0);
      check(engine, pool, 0);
    });
  }
}
