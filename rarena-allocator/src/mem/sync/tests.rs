//! Unit tests and Loom concurrency models for sharded concurrent arenas.

#[cfg(not(all(loom, test)))]
mod unit {
  use super::super::{
    AtomicU64, InitError, Ordering, PresenceRef, SHARD_STATE_ACTIVE, SHARD_STATE_EXHAUSTED,
    SHARD_STATE_FREE, SyncMetadataLayout, alloc_arena_id_from, pack_presence_word,
    unpack_presence_gen, unpack_presence_state, unpack_presence_wrap_epoch,
  };
  #[cfg(feature = "std")]
  use crate::mem::{
    BackingKind, MemoryOptions, PurgeMode, SyncArena, Tlsf, TlsfOptions, test_config::Pages4K,
  };
  use crate::mem::{
    error::{BadOption, OsError},
    math::{MAX_GRANULES, granule_size},
    options::{Options, SyncOptions},
    stats::SyncStats,
  };
  #[cfg(feature = "std")]
  use core::alloc::{Allocator, Layout};

  #[test]
  fn sync_metadata_layout_width_boundaries_and_padding() {
    #[cfg(target_pointer_width = "64")]
    {
      // 4 GiB 3-directory hybrid on 64-bit (`PAGE_SHIFT = 16`).
      let hyb64 = SyncMetadataLayout::with_atomics(16, 65_536usize << 16, 3, 8, 8, 8).unwrap();
      let (dir_len, _, _, pagemap_off, reserved) = hyb64.table_offsets();
      assert_eq!(dir_len, 64);
      assert_eq!(pagemap_off, 525_824);
      assert_eq!(reserved, 17 * granule_size(16));
      assert_eq!(hyb64.num_data_granules(), 65_519);
    }

    // 32-bit odd-directory padding (`T = 64`, `PS = 12`, `E = 1`, `P = 4`, `PM_ALIGN = 8`).
    let pad64 = SyncMetadataLayout::with_atomics(12, 64 << 12, 1, 4, 8, 8).unwrap();
    let (dir_len, _, links_off, pagemap_off, reserved) = pad64.table_offsets();
    assert_eq!(dir_len, 1);
    assert_eq!(links_off, 4);
    assert_eq!(pagemap_off, 520); // 4 + 64 * 8 = 516, +4 bytes alignment padding -> 520.
    assert_eq!(reserved, granule_size(12));
    assert_eq!(pad64.num_data_granules(), 63);

    // 32-bit odd-directory padding (`T = 257`, `PS = 12`, `E = 1`, `P = 4`, `PM_ALIGN = 8`).
    let pad257 = SyncMetadataLayout::with_atomics(12, 257 << 12, 1, 4, 8, 8).unwrap();
    let (dir_len, _, links_off, pagemap_off, reserved) = pad257.table_offsets();
    assert_eq!(dir_len, 5);
    assert_eq!(links_off, 20);
    assert_eq!(pagemap_off, 2_080); // 20 + 257 * 8 = 2076, +4 bytes alignment padding -> 2080.
    assert_eq!(reserved, 2 * granule_size(12));
    assert_eq!(pad257.num_data_granules(), 255);

    // 64-bit same total (`T = 257`, `PS = 12`, `E = 1`, `P = 8`, `PM_ALIGN = 8`).
    let no_pad257 = SyncMetadataLayout::with_atomics(12, 257 << 12, 1, 8, 8, 8).unwrap();
    let (_, _, _, pagemap_off, reserved) = no_pad257.table_offsets();
    assert_eq!(pagemap_off, 2_096);
    assert_eq!(reserved, 2 * granule_size(12));
    assert_eq!(no_pad257.num_data_granules(), 255);

    // Width-dependent Epoch boundary (`chunk_g = 253`, minimum data granules = 254).
    let e32_rej = SyncMetadataLayout::with_atomics(12, 254 << 12, 1, 4, 8, 8).unwrap();
    assert_eq!(e32_rej.num_data_granules(), 253);
    let e32_ok = SyncMetadataLayout::with_atomics(12, 255 << 12, 1, 4, 8, 8).unwrap();
    assert_eq!(e32_ok.num_data_granules(), 254);

    let e64_rej = SyncMetadataLayout::with_atomics(12, 255 << 12, 1, 8, 8, 8).unwrap();
    assert_eq!(e64_rej.num_data_granules(), 253);
    let e64_ok = SyncMetadataLayout::with_atomics(12, 256 << 12, 1, 8, 8, 8).unwrap();
    assert_eq!(e64_ok.num_data_granules(), 254);

    // Invalid parameters and MAX_GRANULES boundary.
    assert_eq!(
      SyncMetadataLayout::with_atomics(11, 16 << 12, 1, 8, 8, 8).unwrap_err(),
      InitError::CapacityTooSmall
    );
    assert_eq!(
      SyncMetadataLayout::with_atomics(12, 16 << 12, 0, 8, 8, 8).unwrap_err(),
      InitError::CapacityTooSmall
    );
    assert_eq!(
      SyncMetadataLayout::with_atomics(12, 16 << 12, 4, 8, 8, 8).unwrap_err(),
      InitError::CapacityTooSmall
    );
    assert_eq!(
      SyncMetadataLayout::with_atomics(12, 0, 1, 8, 8, 8).unwrap_err(),
      InitError::CapacityTooSmall
    );

    #[cfg(target_pointer_width = "64")]
    {
      let ok =
        SyncMetadataLayout::with_atomics(12, (MAX_GRANULES as usize) << 12, 1, 8, 8, 8).unwrap();
      assert!(ok.num_data_granules() > 0);
      assert_eq!(
        SyncMetadataLayout::with_atomics(12, ((MAX_GRANULES as usize) + 1) << 12, 1, 8, 8, 8)
          .unwrap_err(),
        InitError::ExceedsMaxGranules
      );
    }
    #[cfg(target_pointer_width = "32")]
    {
      let _ = MAX_GRANULES;
    }
  }

  #[test]
  fn sync_options_validation_and_const_accessors() {
    const DEF: SyncOptions = SyncOptions::new();
    assert_eq!(DEF.max_shards(), 32);
    assert_eq!(DEF.remote_drain_batch(), 64);
    assert!(DEF.scavenge_on_oom());

    const CUSTOM: SyncOptions = SyncOptions::new()
      .with_max_shards(8)
      .with_remote_drain_batch(0)
      .with_scavenge_on_oom(false);
    assert_eq!(CUSTOM.max_shards(), 8);
    assert_eq!(CUSTOM.remote_drain_batch(), 0);
    assert!(!CUSTOM.scavenge_on_oom());

    let mut mut_opts = CUSTOM;
    mut_opts.set_max_shards(16);
    mut_opts.set_remote_drain_batch(128);
    mut_opts.set_scavenge_on_oom(true);
    assert_eq!(mut_opts.max_shards(), 16);
    assert_eq!(mut_opts.remote_drain_batch(), 128);
    assert!(mut_opts.scavenge_on_oom());

    const ZERO_STATS: SyncStats = SyncStats {
      max_shards: 4,
      active_shards: 1,
      abandoned_shards: 1,
      free_shards: 1,
      reaping_shards: 0,
      exhausted_shards: 1,
      overflow_live_allocs: 2,
      huge_live_allocs: 3,
    };
    assert_eq!(ZERO_STATS.max_shards(), 4);
    assert_eq!(ZERO_STATS.active_shards(), 1);
    assert_eq!(ZERO_STATS.abandoned_shards(), 1);
    assert_eq!(ZERO_STATS.free_shards(), 1);
    assert_eq!(ZERO_STATS.reaping_shards(), 0);
    assert_eq!(ZERO_STATS.exhausted_shards(), 1);
    assert_eq!(ZERO_STATS.overflow_live_allocs(), 2);
    assert_eq!(ZERO_STATS.huge_live_allocs(), 3);

    assert_eq!(
      Options::new()
        .with_sync(SyncOptions::new().with_max_shards(0))
        .validate_sync(),
      Err(InitError::InvalidOption(BadOption::new("sync.max_shards")))
    );
    assert_eq!(
      Options::new()
        .with_sync(SyncOptions::new().with_max_shards(SyncOptions::MAX_SHARDS + 1))
        .validate_sync(),
      Err(InitError::InvalidOption(BadOption::new("sync.max_shards")))
    );
    assert!(
      Options::new()
        .with_sync(SyncOptions::new().with_max_shards(1))
        .validate_sync()
        .is_ok()
    );
    assert!(
      Options::new()
        .with_sync(SyncOptions::new().with_max_shards(SyncOptions::MAX_SHARDS))
        .validate_sync()
        .is_ok()
    );
  }

  #[test]
  fn arena_id_saturation_fails_without_wrapping() {
    let counter = AtomicU64::new(u64::MAX - 1);
    assert_eq!(alloc_arena_id_from(&counter), Ok(u64::MAX - 1));
    assert_eq!(
      alloc_arena_id_from(&counter),
      Err(InitError::AllocationFailed(OsError::UNKNOWN))
    );
    assert_eq!(counter.load(Ordering::Relaxed), u64::MAX);
  }

  #[test]
  fn presence_block_generation_wraparound_and_exhaustion() {
    let pref = PresenceRef::try_new(1).unwrap();
    pref.set_wrap_limits_for_test(3, 3);
    let slot = pref.state(0).unwrap();

    // Initial state is Free(gen = 1, wrap_epoch = 0).
    let w0 = slot.load(Ordering::Acquire);
    assert_eq!(unpack_presence_state(w0), SHARD_STATE_FREE);
    assert_eq!(unpack_presence_gen(w0), 1);
    assert_eq!(unpack_presence_wrap_epoch(w0), 0);

    // Cycle through all (gen, wrap_epoch) pairs up to Exhausted(3, 3).
    for expected_wrap in 0u64..=3 {
      for expected_gen in 1u32..=3 {
        let cur = slot.load(Ordering::Acquire);
        assert_eq!(unpack_presence_state(cur), SHARD_STATE_FREE);
        assert_eq!(unpack_presence_gen(cur), expected_gen);
        assert_eq!(unpack_presence_wrap_epoch(cur), expected_wrap);

        // Once wrap_epoch > 0 and gen == 1, a stale pre-wrap CAS expecting (1, 0) must fail.
        if expected_wrap > 0 && expected_gen == 1 {
          let stale = pack_presence_word(SHARD_STATE_FREE, 1, 0);
          let target = pack_presence_word(SHARD_STATE_ACTIVE, 1, 0);
          assert!(
            slot
              .compare_exchange(stale, target, Ordering::AcqRel, Ordering::Acquire)
              .is_err()
          );
        }

        let next = pref.next_free_or_exhausted(expected_gen, expected_wrap);
        slot.store(next, Ordering::Release);
      }
    }

    let final_word = slot.load(Ordering::Acquire);
    assert_eq!(unpack_presence_state(final_word), SHARD_STATE_EXHAUSTED);
    assert_eq!(unpack_presence_gen(final_word), 3);
    assert_eq!(unpack_presence_wrap_epoch(final_word), 3);
  }

  #[cfg(feature = "std")]
  #[test]
  fn purge_with_advisor_skips_live_granules_and_conserves_bytes() {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(16 * 4096),
      )
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(4096)
          .with_huge_direct_threshold(4096),
      )
      .with_sync(SyncOptions::new().with_max_shards(2));

    let arena = SyncArena::<Pages4K<Tlsf>>::try_new(opts).unwrap();
    let l_huge = Layout::from_size_align(4096, 4096).unwrap();
    let l_small = Layout::from_size_align(128, 16).unwrap();

    let live_huge = arena.allocate(l_huge).unwrap();
    let live_small = arena.allocate(l_small).unwrap();
    let live_huge_start = live_huge.cast::<u8>().addr().get();
    let live_huge_end = live_huge_start + live_huge.len();

    let report = arena
      .cell
      .purge_with_advisor(PurgeMode::ReleasePhysical, |addr, len| {
        let end = addr + len;
        assert!(
          end <= live_huge_start || addr >= live_huge_end,
          "advisor touched live HugeSpan [{live_huge_start:#x}..{live_huge_end:#x}] via [{addr:#x}..{end:#x}]"
        );
        Ok(())
      });
    assert_eq!(
      report.advised_attempted_bytes(),
      report.advised_succeeded_bytes() + report.failed_bytes()
    );
    assert_eq!(
      report.scanned_free_bytes(),
      report.advised_attempted_bytes() + report.skipped_bytes()
    );
    assert!(report.advised_succeeded_bytes() > 0);

    // SAFETY: Both allocations are live with their original layouts.
    unsafe {
      arena.deallocate(live_huge.cast(), l_huge);
      arena.deallocate(live_small.cast(), l_small);
    }
    assert!(arena.try_destroy().is_ok());
  }
}

#[cfg(all(loom, test, feature = "std"))]
#[test]
fn loom_sync_cfg_witness_active() {
  loom::model(|| {
    let pref = super::PresenceRef::try_new(1).unwrap();
    assert_eq!(
      super::unpack_presence_state(pref.state(0).unwrap().load(super::Ordering::Acquire)),
      super::SHARD_STATE_FREE
    );
  });
}

#[cfg(all(loom, test, feature = "std"))]
mod loom_models {
  use core::{
    alloc::{Allocator, Layout},
    ptr::{self, NonNull},
  };

  use super::super::{
    Ordering, REMOTE_NONE, SHARD_STATE_ABANDONED, SHARD_STATE_ACTIVE, ShardSlot,
    pack_presence_word,
    pool::{AtomicBool, AtomicPtr, AtomicUsize},
    pop_remote, push_remote, tls_binding,
  };
  use crate::mem::{
    BackingKind, Config, Epoch, EpochOptions, MemoryOptions, Options, PurgeMode, Slab, SlabOptions,
    SyncArena, SyncOptions, Tlsf, TlsfOptions,
    test_config::{Detailed, Pages4K, Reuse},
  };
  use loom::sync::Arc;
  use loom::thread;

  #[derive(Clone, Copy)]
  struct SendPtr(NonNull<u8>);

  // SAFETY: Used in Loom tests to transfer region-derived pointers across simulated threads.
  unsafe impl Send for SendPtr {}

  impl SendPtr {
    #[inline]
    fn ptr(self) -> NonNull<u8> {
      self.0
    }
  }

  /// Every other owner is gone.
  fn destroy<C: Config>(arena: Arc<SyncArena<'static, C>>) {
    let Ok(arena) = Arc::try_unwrap(arena) else {
      panic!("somebody else has the arena");
    };
    assert!(arena.try_destroy().is_ok());
  }

  /// Checks a model in a thread with a stack of 256 KiB.
  ///
  /// The threads of a model have 32 KiB, and its first one cannot get more. That is little for the
  /// constructor of an arena: a shard with a TLSF engine has more than 7 KiB, and is passed on by value.
  /// The first thread only waits for this one, so there are no more orders to check.
  fn check(model: impl Fn() + Sync + Send + 'static) {
    /// Loom calls them bytes and takes words.
    const STACK: usize = (256 << 10) / size_of::<usize>();

    let mut builder = loom::model::Builder::new();
    builder.preemption_bound = Some(2);
    let model = std::sync::Arc::new(model);
    builder.check(move || {
      let model = std::sync::Arc::clone(&model);
      thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || model())
        .unwrap()
        .join()
        .unwrap();
    });
  }

  /// Two threads push one block each, at the offsets 64 and 128.
  ///
  /// `f` gets the slot, the memory and the two threads.
  fn with_two_pushes(
    f: impl Fn(&ShardSlot<(), ()>, NonNull<u8>, [thread::JoinHandle<()>; 2]) + Sync + Send + 'static,
  ) {
    #[repr(C, align(64))]
    struct Buf([u8; 256]);

    check(move || {
      let mut buf = Box::new(Buf([0u8; 256]));
      let root = NonNull::new(buf.0.as_mut_ptr()).unwrap();
      let send_root = SendPtr(root);
      let slot: Arc<ShardSlot<(), ()>> = Arc::new(ShardSlot::new(()));
      let pushes = [64, 128].map(|off| {
        let slot = Arc::clone(&slot);
        // SAFETY: Only this thread knows the 64 bytes at `off`, and it gives them up.
        thread::spawn(move || unsafe { push_remote(&slot, send_root.ptr(), off) })
      });
      f(&slot, root, pushes);
      drop(slot);
      drop(buf);
    });
  }

  fn pop_all(slot: &ShardSlot<(), ()>, root: NonNull<u8>) -> Vec<usize> {
    let mut inner = slot.lock.lock();
    let popped = core::iter::from_fn(|| pop_remote(slot, &mut inner, root)).collect();
    assert_eq!(inner.taken, REMOTE_NONE);
    popped
  }

  #[test]
  fn loom_l1_remote_stack_gives_each_block_once() {
    with_two_pushes(|slot, root, pushes| {
      // Take both blocks before the threads are joined. A join would order the push of a link before
      // its read, whatever the exchanges do. Without the yield the model never tries this order.
      let mut popped = Vec::new();
      while popped.len() < 2 {
        popped.extend(pop_all(slot, root));
        thread::yield_now();
      }
      for push in pushes {
        push.join().unwrap();
      }
      popped.extend(pop_all(slot, root));
      popped.sort_unstable();
      assert_eq!(popped, [64, 128]);
      assert_eq!(slot.freed.0.load(Ordering::Relaxed), REMOTE_NONE);
    });
  }

  #[test]
  fn loom_l1b_a_finished_free_is_found_while_another_is_under_way() {
    with_two_pushes(|slot, root, [finished, other]| {
      finished.join().unwrap();
      assert!(pop_all(slot, root).contains(&64));
      other.join().unwrap();
    });
  }

  #[test]
  fn loom_l2_shard_abandon_adopt_reap_and_peek_only_free() {
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(4 * 4096),
        )
        .with_slab(SlabOptions::new().with_empty_page_cache_limit(1))
        .with_sync(SyncOptions::new().with_max_shards(1));

      let handle = Arc::new(SyncArena::<Pages4K<Slab>>::try_new(opts).unwrap());
      let handoff = Arc::new(AtomicPtr::new(ptr::null_mut()));
      let layout = Layout::from_size_align(64, 8).unwrap();

      let h_a = handle.clone();
      let p_a = Arc::clone(&handoff);
      let t_a = thread::spawn(move || {
        let blk = h_a.allocate(layout).unwrap();
        // SAFETY: Exclusive write to freshly allocated 64-byte slot.
        unsafe { blk.cast::<u8>().as_ptr().write(0x5A) };
        p_a.store(blk.cast::<u8>().as_ptr(), Ordering::Release);
        // Thread A exits immediately, transitioning shard 0 Active -> Abandoned.
        tls_binding::flush_current_thread_for_loom();
      });

      let h_b = handle.clone();
      let p_b = Arc::clone(&handoff);
      let t_b = thread::spawn(move || {
        let mut raw = p_b.load(Ordering::Acquire);
        while raw.is_null() {
          thread::yield_now();
          raw = p_b.load(Ordering::Acquire);
        }
        // SAFETY: `raw` is live with `layout` and handed off via Release/Acquire.
        unsafe {
          assert_eq!(raw.read(), 0x5A);
          h_b.deallocate(NonNull::new_unchecked(raw), layout);
        }
      });

      let h_c = handle.clone();
      let t_c = thread::spawn(move || {
        let _ = h_c.purge(PurgeMode::ToPool);
        let blk = h_c.allocate(layout).unwrap();
        // SAFETY: `blk` was just allocated with `layout`.
        unsafe { h_c.deallocate(blk.cast(), layout) };
        tls_binding::flush_current_thread_for_loom();
      });

      t_a.join().unwrap();
      t_b.join().unwrap();
      t_c.join().unwrap();

      let _ = handle.purge(PurgeMode::ToPool);
      let st = handle.stats();
      assert_eq!(st.region_live_allocs(), 0);
      let sync = st.sync().unwrap();
      assert_eq!(sync.active_shards(), 0);
      assert_eq!(sync.abandoned_shards(), 0);
      assert_eq!(sync.free_shards(), 1);
      destroy(handle);
    });
  }

  #[test]
  fn loom_l2b_idle_producer_purge_reclaims_remote_free() {
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(4 * 4096),
        )
        .with_slab(SlabOptions::new().with_empty_page_cache_limit(1))
        .with_sync(SyncOptions::new().with_max_shards(1));

      let handle = Arc::new(SyncArena::<Pages4K<Slab>>::try_new(opts).unwrap());
      let handoff = Arc::new(AtomicPtr::new(ptr::null_mut()));
      let release_producer = Arc::new(AtomicBool::new(false));
      let layout = Layout::from_size_align(64, 8).unwrap();

      let h_a = handle.clone();
      let p_a = Arc::clone(&handoff);
      let r_a = Arc::clone(&release_producer);
      let t_a = thread::spawn(move || {
        let blk = h_a.allocate(layout).unwrap();
        p_a.store(blk.cast::<u8>().as_ptr(), Ordering::Release);
        while !r_a.load(Ordering::Acquire) {
          thread::yield_now();
        }
      });

      let h_b = handle.clone();
      let p_b = Arc::clone(&handoff);
      let t_b = thread::spawn(move || {
        let mut raw = p_b.load(Ordering::Acquire);
        while raw.is_null() {
          thread::yield_now();
          raw = p_b.load(Ordering::Acquire);
        }
        // SAFETY: `raw` is live with `layout`.
        unsafe { h_b.deallocate(NonNull::new_unchecked(raw), layout) };
      });

      t_b.join().unwrap();
      // Producer thread A is still alive and idle; purge must reclaim the freed slab page anyway.
      let _ = handle.purge(PurgeMode::ToPool);
      let st = handle.stats();
      assert_eq!(st.region_live_allocs(), 0);
      assert_eq!(st.pool().free_granules(), 2);

      release_producer.store(true, Ordering::Release);
      t_a.join().unwrap();
      destroy(handle);
    });
  }

  #[test]
  fn loom_l3_pagemap_publication_and_gen_wraparound() {
    // Part A: wraparound `gen = 2 -> 1`, `wrap_epoch = 0 -> 1` rejects stale pre-wrap CAS.
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(4 * 4096),
        )
        .with_sync(SyncOptions::new().with_max_shards(1));

      let arena = SyncArena::<Pages4K<Slab>>::try_new(opts).unwrap();
      arena.cell.presence.set_wrap_limits_for_test(2, 1);
      arena.cell.presence.state(0).unwrap().store(
        pack_presence_word(SHARD_STATE_ABANDONED, 2, 0),
        Ordering::Release,
      );
      let handle = Arc::new(arena);

      let h1 = handle.clone();
      let t1 = thread::spawn(move || {
        let _ = h1.purge(PurgeMode::ToPool);
      });

      let h2 = handle.clone();
      let t2 = thread::spawn(move || {
        let stale = pack_presence_word(SHARD_STATE_ABANDONED, 1, 0);
        let active = pack_presence_word(SHARD_STATE_ACTIVE, 1, 0);
        assert!(
          h2.cell
            .presence
            .state(0)
            .unwrap()
            .compare_exchange(stale, active, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        );
        let layout = Layout::from_size_align(64, 8).unwrap();
        let blk = h2.allocate(layout).unwrap();
        // SAFETY: `blk` was just allocated with `layout`.
        unsafe { h2.deallocate(blk.cast(), layout) };
      });

      t1.join().unwrap();
      t2.join().unwrap();
      let _ = handle.purge(PurgeMode::ToPool);
      assert_eq!(handle.stats().region_live_allocs(), 0);
      destroy(handle);
    });

    // Part B: terminal Exhausted transition falls back cleanly to OVERFLOW_SHARD without deadlock.
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(4 * 4096),
        )
        .with_sync(SyncOptions::new().with_max_shards(1));

      let arena = SyncArena::<Pages4K<Slab>>::try_new(opts).unwrap();
      arena.cell.presence.set_wrap_limits_for_test(1, 0);
      let handle = Arc::new(arena);
      let handoff = Arc::new(AtomicPtr::new(ptr::null_mut()));
      let layout = Layout::from_size_align(64, 8).unwrap();

      let h1 = handle.clone();
      let p1 = Arc::clone(&handoff);
      let t1 = thread::spawn(move || {
        let blk = h1.allocate(layout).unwrap();
        p1.store(blk.cast::<u8>().as_ptr(), Ordering::Release);
        tls_binding::flush_current_thread_for_loom();
      });

      let h2 = handle.clone();
      let p2 = Arc::clone(&handoff);
      let t2 = thread::spawn(move || {
        let mut raw = p2.load(Ordering::Acquire);
        while raw.is_null() {
          thread::yield_now();
          raw = p2.load(Ordering::Acquire);
        }
        // SAFETY: `raw` is live with `layout`.
        unsafe { h2.deallocate(NonNull::new_unchecked(raw), layout) };
      });

      t1.join().unwrap();
      t2.join().unwrap();
      let _ = handle.purge(PurgeMode::ToPool);
      assert_eq!(handle.stats().sync().unwrap().exhausted_shards(), 1);

      let blk = handle.allocate(layout).unwrap();
      assert_eq!(handle.stats().sync().unwrap().overflow_live_allocs(), 1);
      // SAFETY: `blk` was just allocated with `layout`.
      unsafe { handle.deallocate(blk.cast(), layout) };
      destroy(handle);
    });
  }

  #[test]
  fn loom_l4_epoch_counter_remote_free_and_auto_reset() {
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(6 * 4096)
            .with_zero_on_free(true),
        )
        .with_epoch(EpochOptions::new().with_chunk_size(4096))
        .with_sync(SyncOptions::new().with_max_shards(2));

      let handle = Arc::new(SyncArena::<Detailed<Pages4K<Epoch>>>::try_new(opts).unwrap());
      let handoff_small = Arc::new(AtomicPtr::new(ptr::null_mut()));
      let handoff_over = Arc::new(AtomicPtr::new(ptr::null_mut()));
      let l1 = Layout::from_size_align(1, 1).unwrap();
      let l_over = Layout::from_size_align(5000, 8).unwrap();

      let h1 = handle.clone();
      let ps1 = Arc::clone(&handoff_small);
      let po1 = Arc::clone(&handoff_over);
      let t1 = thread::spawn(move || {
        let b1 = h1.allocate(l1).unwrap();
        let b2 = h1.allocate(l1).unwrap();
        let ov = h1.allocate(l_over).unwrap();
        // SAFETY: Exclusive writes to freshly allocated epoch blocks.
        unsafe {
          b1.cast::<u8>().as_ptr().write(0xAB);
          b2.cast::<u8>().as_ptr().write(0xCD);
          ov.cast::<u8>().as_ptr().write(0xEF);
        }
        ps1.store(b1.cast::<u8>().as_ptr(), Ordering::Release);
        po1.store(ov.cast::<u8>().as_ptr(), Ordering::Release);
        // SAFETY: `b2` is live with `l1`.
        unsafe { h1.deallocate(b2.cast(), l1) };
        h1.advance_epoch();
      });

      let h2 = handle.clone();
      let ps2 = Arc::clone(&handoff_small);
      let po2 = Arc::clone(&handoff_over);
      let t2 = thread::spawn(move || {
        let mut r1 = ps2.load(Ordering::Acquire);
        while r1.is_null() {
          thread::yield_now();
          r1 = ps2.load(Ordering::Acquire);
        }
        // SAFETY: `r1` is a live 1-byte align-1 epoch allocation.
        unsafe {
          assert_eq!(r1.read(), 0xAB);
          h2.deallocate(NonNull::new_unchecked(r1), l1);
        }
        let mut r2 = po2.load(Ordering::Acquire);
        while r2.is_null() {
          thread::yield_now();
          r2 = po2.load(Ordering::Acquire);
        }
        // SAFETY: `r2` is a live oversize epoch allocation.
        unsafe {
          assert_eq!(r2.read(), 0xEF);
          h2.deallocate(NonNull::new_unchecked(r2), l_over);
        }
      });

      t1.join().unwrap();
      t2.join().unwrap();

      handle.try_reset_epochs().unwrap();
      let st = handle.stats();
      assert_eq!(st.region_live_allocs(), 0);
      assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 0);
      let m = st.metrics().unwrap();
      assert_eq!(m.live_returned_bytes(), 0);
      assert_eq!(m.alloc_count(), 3);
      assert_eq!(m.dealloc_count(), 3);
      destroy(handle);
    });
  }

  #[test]
  fn loom_l5a_purge_release_physical_vs_foreign_free_and_huge_resize() {
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(8 * 4096),
        )
        .with_tlsf(
          TlsfOptions::new()
            .with_span_size(4096)
            .with_huge_direct_threshold(4096),
        )
        .with_sync(SyncOptions::new().with_max_shards(2));

      let handle = Arc::new(SyncArena::<Pages4K<Tlsf>>::try_new(opts).unwrap());
      let l4k = Layout::from_size_align(4096, 4096).unwrap();
      let l8k = Layout::from_size_align(8192, 4096).unwrap();
      let l64 = Layout::from_size_align(64, 16).unwrap();

      let pinned = handle.allocate(l4k).unwrap();
      let pin_start = pinned.cast::<u8>().addr().get();
      let pin_end = pin_start + pinned.len();

      let resizable = SendPtr(handle.allocate(l4k).unwrap().cast());
      let small = SendPtr(handle.allocate(l64).unwrap().cast());

      let h1 = handle.clone();
      let t1 = thread::spawn(move || {
        let _ = h1
          .cell
          .purge_with_advisor(PurgeMode::ReleasePhysical, |addr, len| {
            let end = addr + len;
            assert!(end <= pin_start || addr >= pin_end);
            Ok(())
          });
      });

      let h2 = handle.clone();
      let t2 = thread::spawn(move || {
        // SAFETY: `small` is a live TLSF allocation handed off before spawn.
        unsafe { h2.deallocate(small.ptr(), l64) };
        // SAFETY: `resizable` is a live HugeSpan handed off before spawn.
        let grown = unsafe { h2.grow_zeroed(resizable.ptr(), l4k, l8k) };
        match grown {
          Ok(g) => {
            // SAFETY: `g` is live with `l8k`.
            let shrunk = unsafe { h2.shrink(g.cast(), l8k, l4k) }.unwrap();
            // SAFETY: `shrunk` is live with `l4k`.
            unsafe { h2.deallocate(shrunk.cast(), l4k) };
          }
          Err(_) => {
            // SAFETY: Whole-block preservation guarantees `resizable` remains live with `l4k`.
            unsafe { h2.deallocate(resizable.ptr(), l4k) };
          }
        }
      });

      t1.join().unwrap();
      t2.join().unwrap();
      // SAFETY: `pinned` remained live with `l4k`.
      unsafe { handle.deallocate(pinned.cast(), l4k) };
      destroy(handle);
    });
  }

  #[test]
  fn loom_l5b_coalesced_scavenge_prevents_spurious_oom() {
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(5 * 4096),
        )
        .with_slab(SlabOptions::new().with_empty_page_cache_limit(2))
        .with_sync(
          SyncOptions::new()
            .with_max_shards(2)
            .with_scavenge_on_oom(true),
        );

      let handle = Arc::new(SyncArena::<Pages4K<Slab>>::try_new(opts).unwrap());
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let l256 = Layout::from_size_align(256, 8).unwrap();
      let l512 = Layout::from_size_align(512, 8).unwrap();

      // Main thread occupies 1 meta + 2 empty cached pages + 1 live page -> 0 free granules.
      let p1 = handle.allocate(l64).unwrap();
      // SAFETY: `p1` is live with `l64`.
      unsafe { handle.deallocate(p1.cast(), l64) };
      let p2 = handle.allocate(l256).unwrap();
      // SAFETY: `p2` is live with `l256`.
      unsafe { handle.deallocate(p2.cast(), l256) };
      let live = handle.allocate(l512).unwrap();
      assert_eq!(handle.stats().pool().free_granules(), 0);

      let h1 = handle.clone();
      let t1 = thread::spawn(move || {
        let blk = h1
          .allocate(l64)
          .expect("scavenge must prevent spurious OOM");
        // SAFETY: `blk` is live with `l64`.
        unsafe { h1.deallocate(blk.cast(), l64) };
      });

      let h2 = handle.clone();
      let t2 = thread::spawn(move || {
        let blk = h2
          .allocate(l64)
          .expect("scavenge must prevent spurious OOM");
        // SAFETY: `blk` is live with `l64`.
        unsafe { h2.deallocate(blk.cast(), l64) };
      });

      t1.join().unwrap();
      t2.join().unwrap();

      // SAFETY: `live` is live with `l512`.
      unsafe { handle.deallocate(live.cast(), l512) };
      assert!(handle.take_diagnostics().scavenge_calls() >= 1);
      destroy(handle);
    });
  }

  const L64: Layout = Layout::new::<[u64; 8]>();
  const L256: Layout = Layout::new::<[u64; 32]>();

  type Handle<C> = Arc<SyncArena<'static, C>>;

  /// The arena has one granule, and `f` gets the block that takes it. Meanwhile another thread makes a
  /// pass over all shards, for nothing if it comes too early.
  ///
  /// The block lies in the shard of the thread that calls `f`. Every other thread uses the overflow
  /// shard.
  fn during_a_pass<C: Config>(
    make: fn(Options) -> Handle<C>,
    f: impl Fn(&Handle<C>, SendPtr) + Sync + Send + 'static,
  ) {
    check(move || {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(3 * 4096),
        )
        .with_epoch(EpochOptions::new().with_chunk_size(4096))
        .with_sync(SyncOptions::new().with_max_shards(1));
      let handle = make(opts);
      let block = SendPtr(handle.allocate(L256).unwrap().cast());

      let other = handle.clone();
      let pass = thread::spawn(move || other.cell.pass_after_miss());
      f(&handle, block);
      pass.join().unwrap();
      destroy(handle);
    });
  }

  fn slab_handle(opts: Options) -> Handle<Pages4K<Slab>> {
    Arc::new(SyncArena::try_new(opts).unwrap())
  }

  fn epoch_handle(opts: Options) -> Handle<Pages4K<Epoch>> {
    Arc::new(SyncArena::try_new(opts).unwrap())
  }

  /// Gives back the block that takes the only granule.
  fn free_the_granule<C: Config>(handle: &Handle<C>, block: SendPtr) {
    // SAFETY: Each model frees the block of `during_a_pass` once.
    unsafe { handle.deallocate(block.ptr(), L256) };
  }

  /// Allocates a block that needs the granule. It was free before this call, and nobody else wants it.
  fn take_the_granule<C: Config>(handle: &Handle<C>) {
    let block = handle.allocate(L64).expect("a pass has missed a free");
    // SAFETY: The block is new.
    unsafe { handle.deallocate(block.cast(), L64) };
  }

  /// The pass can have left the shard already when the free comes.
  #[test]
  fn loom_l5c_a_free_into_the_own_shard_during_a_pass() {
    during_a_pass(slab_handle, |handle, block| {
      free_the_granule(handle, block);
      take_the_granule(handle);
    });
  }

  /// As before, but another thread learns of the free, and is the one that needs the granule.
  #[test]
  fn loom_l5d_a_free_into_the_shard_of_another_thread_during_a_pass() {
    during_a_pass(slab_handle, |handle, block| {
      free_the_granule(handle, block);
      let other = handle.clone();
      let needs = thread::spawn(move || take_the_granule(&other));
      needs.join().unwrap();
    });
  }

  /// A free from another thread takes no lock, so only the fences order it with the pass.
  #[test]
  fn loom_l5e_a_free_from_another_thread_during_a_pass() {
    fn free_and_take<C: Config>(handle: &Handle<C>, block: SendPtr) {
      let other = handle.clone();
      let both = thread::spawn(move || {
        free_the_granule(&other, block);
        take_the_granule(&other);
      });
      both.join().unwrap();
    }
    // Onto the stack of the shard.
    during_a_pass(slab_handle, free_and_take);
    // Into the counter of a chunk.
    during_a_pass(epoch_handle, free_and_take);
  }

  /// The arena is one span, and two blocks fill it. While its neighbour is freed, the first one grows in a thread
  /// that has no part in its shard.
  #[test]
  fn loom_l5f_a_block_of_another_shard_grows_while_its_neighbour_is_freed() {
    const SMALL: Layout = Layout::new::<[u64; 125]>();
    const LARGE: Layout = Layout::new::<[u64; 375]>();
    const TAG: u64 = 0x1122_3344_5566_7788;

    /// The neighbour is freed by the thread that has the shard, or by one more that has not.
    fn model(by_the_owner: bool) {
      check(move || {
        let opts = Options::new()
          .with_memory(
            MemoryOptions::new()
              .with_backing(BackingKind::AlignedHeap)
              .with_virtual_capacity(3 * 4096),
          )
          .with_tlsf(
            TlsfOptions::new()
              .with_span_size(4096)
              .with_huge_direct_threshold(4096),
          )
          .with_sync(SyncOptions::new().with_max_shards(1));
        let handle: Handle<Pages4K<Tlsf>> = Arc::new(SyncArena::try_new(opts).unwrap());
        let block = SendPtr(handle.allocate(SMALL).unwrap().cast());
        let neighbour = SendPtr(handle.allocate(LARGE).unwrap().cast());
        // SAFETY: The block is new, and has as many words as its layout.
        unsafe { block.ptr().cast::<u64>().add(124).write(TAG) };
        let freed = Arc::new(AtomicBool::new(false));

        let free = {
          let (handle, freed) = (handle.clone(), Arc::clone(&freed));
          move || {
            // SAFETY: The neighbour is live, and nobody else frees it.
            unsafe { handle.deallocate(neighbour.ptr(), LARGE) };
            freed.store(true, Ordering::Release);
          }
        };
        let grow = {
          let handle = handle.clone();
          move || {
            // SAFETY: The block is live until it has grown, and it is known to this thread alone.
            let grow = || unsafe { handle.grow(block.ptr(), SMALL, LARGE) };
            let grown = grow().or_else(|_| {
              while !freed.load(Ordering::Acquire) {
                thread::yield_now();
              }
              grow()
            });
            let grown: NonNull<u8> = grown.expect("the memory behind the block is free").cast();
            assert_eq!(grown, block.ptr());
            // SAFETY: The block is live, and the word was written before it has grown.
            unsafe {
              assert_eq!(grown.cast::<u64>().add(124).read(), TAG);
              handle.deallocate(grown, LARGE);
            }
          }
        };
        let grow = thread::spawn(grow);
        if by_the_owner {
          free();
          drop(free);
        } else {
          thread::spawn(free).join().unwrap();
        }
        grow.join().unwrap();
        destroy(handle);
      });
    }
    model(true);
    model(false);
  }

  #[test]
  fn loom_l6a_try_reset_epochs_ascending_barrier() {
    check(|| {
      let opts = Options::new()
        .with_memory(
          MemoryOptions::new()
            .with_backing(BackingKind::AlignedHeap)
            .with_virtual_capacity(4 * 4096),
        )
        .with_epoch(EpochOptions::new().with_chunk_size(4096))
        .with_sync(SyncOptions::new().with_max_shards(2));

      let handle =
        Arc::new(SyncArena::<Reuse<Pages4K<Epoch>, true, false>>::try_new(opts).unwrap());
      let phase = Arc::new(AtomicUsize::new(0)); // 0 = before alloc, 1 = live, 2 = freed.
      let layout = Layout::from_size_align(16, 8).unwrap();

      let h1 = handle.clone();
      let p1 = Arc::clone(&phase);
      let t1 = thread::spawn(move || {
        let blk = h1.allocate(layout).unwrap();
        // SAFETY: Exclusive write to live allocation.
        unsafe { blk.cast::<u64>().as_ptr().write(0x1122_3344_5566_7788) };
        p1.store(1, Ordering::Release);
        thread::yield_now();
        // SAFETY: Allocation must remain intact until freed.
        assert_eq!(
          unsafe { blk.cast::<u64>().as_ptr().read() },
          0x1122_3344_5566_7788
        );
        p1.store(2, Ordering::Release);
        // SAFETY: `blk` is live with `layout`.
        unsafe { h1.deallocate(blk.cast(), layout) };
      });

      let h2 = handle.clone();
      let p2 = Arc::clone(&phase);
      let t2 = thread::spawn(move || {
        let before = p2.load(Ordering::Acquire);
        let res = h2.try_reset_epochs();
        let after = p2.load(Ordering::Acquire);
        if before == 1 && after == 1 {
          assert!(
            res.is_err(),
            "try_reset_epochs must never succeed while live"
          );
        }
      });

      t1.join().unwrap();
      t2.join().unwrap();
      handle.try_reset_epochs().unwrap();
      destroy(handle);
    });
  }
}
