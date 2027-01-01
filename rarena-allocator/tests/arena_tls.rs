#![cfg(all(
  feature = "arena",
  feature = "std",
  not(target_family = "wasm"),
  any(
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
  )
))]

use core::alloc::{Allocator, Layout};
use std::sync::{
  Arc,
  atomic::{AtomicUsize, Ordering},
};

use rarena_allocator::{
  arena::{
    ArenaOptions, BackingKind, DestroyError, Epoch, EpochOptions, Hybrid, InitError, MemoryOptions,
    PurgeMode, Slab, SlabEpoch, SlabOptions, SlabTlsf, Tlsf, TlsfEpoch, TlsfOptions,
  },
  thread_local_arena,
};

mod support;

use support::config::Detailed;

/// How many live blocks have kept an arena from being destroyed.
#[track_caller]
fn live_blocks(result: Result<(), DestroyError>) -> usize {
  match result {
    Err(DestroyError::Busy(busy)) => busy.live_allocs(),
    other => panic!("{other:?}"),
  }
}

fn small_heap_opts() -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
}

#[test]
fn c8_c9_tls_full_lifecycle_reinit_and_detailed_metrics() {
  thread_local_arena! { struct TlsLifecycle: Detailed<Epoch>; }

  assert_eq!(core::mem::size_of::<TlsLifecycle>(), 0);

  std::thread::spawn(|| {
    let h = TlsLifecycle;
    let zst = Layout::from_size_align(0, 8).unwrap();
    let l64 = Layout::from_size_align(64, 8).unwrap();
    let l128 = Layout::from_size_align(128, 8).unwrap();

    // Uninitialized state: pure ZST succeeds BEFORE touching TLS; nonzero fails / no-ops.
    assert_eq!(h.allocate(zst).unwrap().len(), 0);
    // SAFETY: zst has size 0.
    unsafe { h.deallocate(zst.dangling_ptr(), zst) };
    assert!(h.allocate(l64).is_err());
    // SAFETY: Uninitialized deallocate is a safe no-op.
    unsafe { h.deallocate(l64.dangling_ptr(), l64) };
    assert_eq!(TlsLifecycle.try_destroy(), Err(DestroyError::NoArena));

    // Initialize and reject double init.
    TlsLifecycle.init(small_heap_opts()).expect("init");
    assert_eq!(
      TlsLifecycle.init(small_heap_opts()),
      Err(InitError::AlreadyInitialized)
    );

    // Allocate, grow_zeroed, shrink, check try_destroy Busy stays Ready.
    let p = h.allocate(l64).expect("alloc");
    // SAFETY: p is live with l64.
    unsafe { p.cast::<u8>().as_ptr().write_bytes(0x2A, 64) };
    assert_eq!(live_blocks(TlsLifecycle.try_destroy()), 1);
    let busy = TlsLifecycle.with(|arena| arena.try_reset_epochs()).unwrap();
    assert_eq!(busy.unwrap_err().live_allocs(), 1);

    // SAFETY: p is live with l64.
    let p = unsafe { h.grow_zeroed(p.cast(), l64, l128) }.expect("grow_zeroed");
    // SAFETY: p preserves 0..64 and zeroes 64..128.
    unsafe {
      let s = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), 128);
      assert!(s[..64].iter().all(|&b| b == 0x2A));
      assert!(s[64..].iter().all(|&b| b == 0));
    }
    let m = TlsLifecycle
      .with(|arena| arena.stats())
      .unwrap()
      .metrics()
      .unwrap();
    assert_eq!(m.alloc_count(), 1);
    assert_eq!(m.realloc_count(), 1);
    assert_eq!(m.in_place_grow_hits(), 1);

    // Free and destroy cleanly -> Destroyed -> re-init on live thread succeeds!
    // SAFETY: p is live with l128.
    unsafe { h.deallocate(p.cast(), l128) };
    TlsLifecycle.with(|arena| arena.advance_epoch()).unwrap();
    TlsLifecycle
      .with(|arena| arena.reset_idle_epochs())
      .unwrap();
    TlsLifecycle
      .with(|arena| arena.try_reset_epochs())
      .unwrap()
      .unwrap();
    let _ = TlsLifecycle
      .with(|arena| arena.purge(PurgeMode::ToPool))
      .unwrap();
    assert_eq!(
      TlsLifecycle
        .with(|arena| arena.take_diagnostics())
        .unwrap()
        .purge_calls(),
      1
    );

    TlsLifecycle.try_destroy().expect("destroy cleanly");

    // Re-init on the same live thread!
    TlsLifecycle.init(small_heap_opts()).expect("re-init");
    let q = h.allocate_zeroed(l64).expect("alloc after re-init");
    // SAFETY: q is live with l64.
    unsafe { h.deallocate(q.cast(), l64) };
    // Exit thread with Ready + can_destroy() == true -> TlsSlot::drop frees cleanly (0 leaks).
  })
  .join()
  .expect("worker thread panicked");
}

#[test]
fn c8_tls_double_key_teardown_trap() {
  thread_local_arena! { struct TlsKeyA: Epoch; }
  thread_local_arena! { struct TlsKeyB: Epoch; }

  struct LateGuard(Arc<AtomicUsize>);

  impl Drop for LateGuard {
    fn drop(&mut self) {
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let hb = TlsKeyB;
      let ha = TlsKeyA;
      // Even if TlsKeyB was never initialized, once TlsKeyA's slot destructor ran
      // mark_terminated(), TlsKeyB has no arena any more, and gets none!
      if TlsKeyB.init(small_heap_opts()) == Err(InitError::ThreadTeardown) {
        self.0.fetch_add(1, Ordering::SeqCst);
      }
      assert!(hb.allocate(l64).is_err());
      assert!(ha.allocate(l64).is_err());
      // SAFETY: safe no-op during teardown.
      unsafe {
        hb.deallocate(l64.dangling_ptr(), l64);
        ha.deallocate(l64.dangling_ptr(), l64);
      }
      assert_eq!(TlsKeyB.try_destroy(), Err(DestroyError::NoArena));
    }
  }

  let observed_teardown = Arc::new(AtomicUsize::new(0));
  let flag = Arc::clone(&observed_teardown);

  std::thread::spawn(move || {
    std::thread_local! {
      static LATE_GUARD: std::cell::RefCell<Option<LateGuard>> = const { std::cell::RefCell::new(None) };
    }
    // Register LATE_GUARD FIRST so (in LIFO TLS destruction order) TlsKeyA drops BEFORE LATE_GUARD!
    LATE_GUARD.with(|g| *g.borrow_mut() = Some(LateGuard(flag)));
    TlsKeyA.init(small_heap_opts()).expect("init key A");
    let h = TlsKeyA;
    let l = Layout::from_size_align(64, 8).unwrap();
    let p = h.allocate(l).unwrap();
    // SAFETY: p is live with l.
    unsafe { h.deallocate(p.cast(), l) };
  })
  .join()
  .expect("teardown trap thread panicked");

  // On LIFO TLS platforms (Linux/macOS/Windows/Miri), LATE_GUARD drops after TlsKeyA and observes
  // ThreadTeardown on untouched TlsKeyB. (Even if an OS destroyed keys in FIFO order, LATE_GUARD
  // ran before TlsKeyA and we still assert no panic/UAF.)
  assert!(observed_teardown.load(Ordering::SeqCst) <= 1);
}

#[test]
fn c8_tls_macro_cfg_and_attrs() {
  #[derive(Clone, Copy)]
  struct PreExistingSendSync;

  fn assert_send_sync<T: Send + Sync>() {}
  fn assert_copy_and_debug<T: Copy + core::fmt::Debug>(_: T) {}

  // A disabled cfg hides the type and everything that belongs to it, so there is no conflict with the
  // type of the same name.
  thread_local_arena! {
    #[cfg(any())]
    struct PreExistingSendSync: Epoch;
  }

  // The attributes can stand in any order.
  thread_local_arena! {
    /// The arena of a test.
    #[cfg(all())]
    #[allow(dead_code)]
    /// And one more line about it.
    struct AttrTestedTls: Epoch;
  }

  assert_send_sync::<PreExistingSendSync>();
  let _ = PreExistingSendSync;
  assert_copy_and_debug(AttrTestedTls);
}

#[test]
fn c8_unregistered_tls_slot_drop_leaves_live_keys_usable() {
  thread_local_arena! { struct TlsLiveIsolated: Epoch; }

  std::thread::spawn(|| {
    TlsLiveIsolated
      .init(small_heap_opts())
      .expect("init live key");
    let handle = TlsLiveIsolated;
    let l64 = Layout::from_size_align(64, 8).unwrap();
    let p = handle.allocate(l64).expect("alloc before standalone drop");

    // A slot that has never held an arena says nothing about the thread when it is dropped.
    drop(rarena_allocator::arena::tls::ThreadSlot::<Epoch>::new());

    assert_eq!(
      TlsLiveIsolated
        .with(|arena| arena.stats())
        .unwrap()
        .region_live_allocs(),
      1
    );
    let q = handle.allocate(l64).expect("alloc after standalone drop");
    // SAFETY: p and q are live allocations with layout l64.
    unsafe {
      handle.deallocate(q.cast(), l64);
      handle.deallocate(p.cast(), l64);
    }
    TlsLiveIsolated
      .try_destroy()
      .expect("destroy cleanly after standalone drop");
    TlsLiveIsolated
      .init(small_heap_opts())
      .expect("re-init cleanly after standalone drop");
    TlsLiveIsolated
      .try_destroy()
      .expect("final destroy cleanly");
  })
  .join()
  .expect("unregistered slot isolation thread panicked");
}

#[test]
fn c8_c9_tls_tlsf_lifecycle_reinit_and_detailed_metrics() {
  thread_local_arena! { struct TlsTlsfLifecycle: Detailed<Tlsf>; }

  assert_eq!(core::mem::size_of::<TlsTlsfLifecycle>(), 0);

  std::thread::spawn(|| {
    let h = TlsTlsfLifecycle;
    let zst = Layout::from_size_align(0, 8).unwrap();
    let l64 = Layout::from_size_align(64, 16).unwrap();
    let l128 = Layout::from_size_align(128, 64).unwrap();

    assert_eq!(h.allocate(zst).unwrap().len(), 0);
    // SAFETY: zst has size 0.
    unsafe { h.deallocate(zst.dangling_ptr(), zst) };
    assert!(h.allocate(l64).is_err());
    // SAFETY: uninitialized deallocate is a safe no-op.
    unsafe { h.deallocate(l64.dangling_ptr(), l64) };
    assert_eq!(TlsTlsfLifecycle.try_destroy(), Err(DestroyError::NoArena));

    TlsTlsfLifecycle.init(small_heap_opts()).expect("init tlsf");
    assert_eq!(
      TlsTlsfLifecycle.init(small_heap_opts()),
      Err(InitError::AlreadyInitialized)
    );

    let p = h.allocate(l64).expect("alloc");
    // SAFETY: p is live over 0..64.
    unsafe { p.cast::<u8>().as_ptr().write_bytes(0x3B, 64) };
    assert_eq!(live_blocks(TlsTlsfLifecycle.try_destroy()), 1);

    // SAFETY: p is live with l64.
    let p = unsafe { h.grow_zeroed(p.cast(), l64, l128) }.expect("grow_zeroed");
    assert!(p.cast::<u8>().addr().get().is_multiple_of(64));
    // SAFETY: p preserves 0..64 and zeroes 64..p.len().
    unsafe {
      let s = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), p.len());
      assert!(s[..64].iter().all(|&b| b == 0x3B));
      assert!(s[64..].iter().all(|&b| b == 0));
    }
    let st = TlsTlsfLifecycle.with(|arena| arena.stats()).unwrap();
    assert!(st.tlsf().is_some() && st.epoch().is_none());
    let m = st.metrics().unwrap();
    assert_eq!(m.alloc_count(), 1);
    assert_eq!(m.realloc_count(), 1);
    assert_eq!(m.tail_lifo_hits(), 0);

    // SAFETY: p is live with l128.
    unsafe { h.deallocate(p.cast(), l128) };
    let rep = TlsTlsfLifecycle
      .with(|arena| arena.purge(PurgeMode::ReleasePhysical))
      .unwrap();
    assert_eq!(rep.scanned_free_bytes(), 0);
    assert_eq!(
      TlsTlsfLifecycle
        .with(|arena| arena.take_diagnostics())
        .unwrap()
        .purge_calls(),
      1
    );

    TlsTlsfLifecycle.try_destroy().expect("destroy cleanly");

    // Re-init on the same live thread.
    TlsTlsfLifecycle
      .init(small_heap_opts())
      .expect("re-init tlsf");
    let q = h.allocate_zeroed(l64).expect("alloc after re-init");
    // SAFETY: q is live with l64.
    unsafe { h.deallocate(q.cast(), l64) };
  })
  .join()
  .expect("TLS TLSF lifecycle thread panicked");
}

#[test]
fn tls_slab_lifecycle_reinit_cache_limit_and_detailed_metrics() {
  thread_local_arena! { struct TlsSlabFl: Detailed<Slab>; }
  thread_local_arena! { struct TlsSlabPlain: Slab; }

  assert_eq!(core::mem::size_of::<TlsSlabFl>(), 0);
  assert_eq!(core::mem::size_of::<TlsSlabPlain>(), 0);

  std::thread::spawn(|| {
    let h = TlsSlabFl;
    let zst = Layout::from_size_align(0, 8).unwrap();
    let l40 = Layout::from_size_align(40, 8).unwrap();
    let l60 = Layout::from_size_align(60, 8).unwrap();

    assert_eq!(h.allocate(zst).unwrap().len(), 0);
    // SAFETY: zst has size 0.
    unsafe { h.deallocate(zst.dangling_ptr(), zst) };
    assert!(h.allocate(l40).is_err());
    assert_eq!(TlsSlabFl.try_destroy(), Err(DestroyError::NoArena));

    let opts = ArenaOptions::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(512 * 1024),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(2));

    TlsSlabFl.init(opts).expect("init slab");
    assert_eq!(TlsSlabFl.init(opts), Err(InitError::AlreadyInitialized));

    let p = h.allocate(l40).expect("alloc");
    assert_eq!(p.len(), 40);
    // SAFETY: p is live over 0..40.
    unsafe { p.cast::<u8>().as_ptr().write_bytes(0x6D, 40) };
    assert_eq!(live_blocks(TlsSlabFl.try_destroy()), 1);

    // SAFETY: p is live with l40.
    let p = unsafe { h.grow_zeroed(p.cast(), l40, l60) }.expect("grow_zeroed relocate");
    assert_eq!(p.len(), 64);
    let l64 = Layout::from_size_align(64, 8).unwrap();
    // SAFETY: p is live with l60 inside a 64 B slot.
    let p2 = unsafe { h.grow_zeroed(p.cast(), l60, l64) }.expect("grow_zeroed in-place");
    assert_eq!(p2.cast::<u8>(), p.cast::<u8>());
    // SAFETY: preserves 0..40 and zeroes 40..64.
    unsafe {
      let s = core::slice::from_raw_parts(p2.cast::<u8>().as_ptr(), 64);
      assert!(s[..40].iter().all(|&b| b == 0x6D));
      assert!(s[40..].iter().all(|&b| b == 0));
      h.deallocate(p2.cast(), l64);
    }

    let st = TlsSlabFl.with(|arena| arena.stats()).unwrap();
    assert!(st.slab().is_some() && st.epoch().is_none() && st.tlsf().is_none());
    let m = st.metrics().unwrap();
    assert_eq!(m.alloc_count(), 1);
    assert_eq!(m.dealloc_count(), 1);
    assert_eq!(m.realloc_count(), 2);
    assert_eq!(m.in_place_grow_hits(), 1);
    assert_eq!(st.slab().unwrap().cached_slots(), 2);
    assert_eq!(st.slab().unwrap().partial_pages(), 2);

    TlsSlabFl
      .with(|arena| arena.set_slab_empty_page_cache_limit(0))
      .unwrap();
    assert_eq!(
      TlsSlabFl
        .with(|arena| arena.stats())
        .unwrap()
        .slab()
        .unwrap()
        .empty_cached_pages(),
      0
    );
    let _ = TlsSlabFl
      .with(|arena| arena.purge(PurgeMode::ToPool))
      .unwrap();
    assert_eq!(
      TlsSlabFl
        .with(|arena| arena.take_diagnostics())
        .unwrap()
        .purge_calls(),
      1
    );

    TlsSlabFl.try_destroy().expect("destroy cleanly");

    TlsSlabFl.init(opts).expect("re-init slab");
    let q = h.allocate_zeroed(l64).expect("alloc after re-init");
    // SAFETY: q is live with l64.
    unsafe { h.deallocate(q.cast(), l64) };
    TlsSlabFl.try_destroy().expect("destroy final");

    TlsSlabPlain.init(opts).expect("init plain slab");
    let plain = TlsSlabPlain;
    let b = plain.allocate_zeroed(l64).expect("plain alloc");
    assert!(
      TlsSlabPlain
        .with(|arena| arena.stats())
        .unwrap()
        .metrics()
        .is_none()
    );
    // SAFETY: b is live with l64.
    unsafe { plain.deallocate(b.cast(), l64) };
    TlsSlabPlain.try_destroy().expect("destroy plain");
  })
  .join()
  .expect("TLS slab lifecycle thread panicked");
}

#[test]
fn tls_dual_view_composite_lifecycle_and_handles() {
  thread_local_arena! { struct TlsSlabTlsf: Detailed<SlabTlsf>; }
  thread_local_arena! { struct TlsTlsfEpoch: Detailed<TlsfEpoch>; }
  thread_local_arena! { struct TlsSlabEpoch: Detailed<SlabEpoch>; }
  thread_local_arena! { struct TlsHybrid: Detailed<Hybrid>; }

  assert_eq!(core::mem::size_of::<TlsSlabTlsf>(), 0);
  assert_eq!(core::mem::size_of::<TlsTlsfEpoch>(), 0);
  assert_eq!(core::mem::size_of_val(&TlsTlsfEpoch.epoch()), 0);
  assert_eq!(core::mem::size_of::<TlsSlabEpoch>(), 0);
  assert_eq!(core::mem::size_of_val(&TlsSlabEpoch.epoch()), 0);
  assert_eq!(core::mem::size_of::<TlsHybrid>(), 0);
  assert_eq!(core::mem::size_of_val(&TlsHybrid.epoch()), 0);

  std::thread::spawn(|| {
    let opts = ArenaOptions::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(2 * 1024 * 1024),
      )
      .with_epoch(
        EpochOptions::new()
          .with_chunk_size(64 * 1024)
          .with_initial_chunks(1),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(2))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(256 * 1024)
          .with_huge_direct_threshold(256 * 1024)
          .with_empty_span_cache_limit(2),
      );

    let l64 = Layout::from_size_align(64, 8).unwrap();
    let l16k = Layout::from_size_align(16 * 1024, 64).unwrap();
    let l256k = Layout::from_size_align(256 * 1024, 64 * 1024).unwrap();

    // Uninitialized state on dual-view handle and epoch view.
    let hyb = TlsHybrid;
    let ep = hyb.epoch();
    assert!(hyb.allocate(l64).is_err());
    assert!(ep.allocate(l64).is_err());

    // Initialize Hybrid in TLS and exercise primary + epoch views sharing one slot.
    TlsHybrid.init(opts).expect("init hybrid");
    assert_eq!(TlsHybrid.init(opts), Err(InitError::AlreadyInitialized));

    let p_slab = hyb.allocate(l64).expect("slab");
    let p_tlsf = hyb.allocate(l16k).expect("tlsf");
    let p_huge = hyb.allocate(l256k).expect("huge");
    let p_ep = ep.allocate(l16k).expect("epoch");

    let st = TlsHybrid.with(|arena| arena.stats()).unwrap();
    assert_eq!(st.region_live_allocs(), 4);
    assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 1);
    assert_eq!(live_blocks(TlsHybrid.try_destroy()), 4);

    // Cross-view relocation: Slab -> Epoch via ep.grow_zeroed updates epoch_region_live_allocs.
    // SAFETY: p_slab is live over 0..64.
    unsafe { p_slab.cast::<u8>().as_ptr().write_bytes(0x7E, 64) };
    // SAFETY: p_slab is live with l64.
    let moved_ep = unsafe { ep.grow_zeroed(p_slab.cast(), l64, l16k) }.expect("slab -> epoch");
    assert_eq!(
      TlsHybrid
        .with(|arena| arena.stats())
        .unwrap()
        .epoch()
        .unwrap()
        .epoch_region_live_allocs(),
      2
    );
    // SAFETY: 0..64 preserved and 64..16384 zeroed.
    unsafe {
      let s = core::slice::from_raw_parts(moved_ep.cast::<u8>().as_ptr(), 16 * 1024);
      assert!(s[..64].iter().all(|&b| b == 0x7E));
      assert!(s[64..].iter().all(|&b| b == 0));
      ep.deallocate(p_tlsf.cast(), l16k);
      ep.deallocate(p_huge.cast(), l256k);
      hyb.deallocate(p_ep.cast(), l16k);
      hyb.deallocate(moved_ep.cast(), l16k);
    }

    TlsHybrid
      .with(|arena| arena.set_slab_empty_page_cache_limit(1))
      .unwrap();
    TlsHybrid
      .with(|arena| arena.set_tlsf_empty_span_cache_limit(1))
      .unwrap();
    TlsHybrid
      .with(|arena| {
        arena.advance_epoch();
        arena.reset_idle_epochs();
        arena.try_reset_epochs().unwrap();
        arena.purge(PurgeMode::ToPool);
        assert_eq!(arena.take_diagnostics().purge_calls(), 1);
      })
      .unwrap();
    TlsHybrid.try_destroy().expect("destroy hybrid");

    // Re-init on the same live thread.
    TlsHybrid.init(opts).expect("re-init hybrid");
    let q = ep.allocate_zeroed(l64).expect("alloc after re-init");
    // SAFETY: q is live with l64.
    unsafe { hyb.deallocate(q.cast(), l64) };
    TlsHybrid.try_destroy().expect("destroy hybrid final");

    // Exercise the remaining three composite TLS arena types.
    TlsSlabTlsf.init(opts).expect("init slab+tlsf");
    let st_h = TlsSlabTlsf;
    let a = st_h.allocate(l64).unwrap();
    let b = st_h.allocate(l16k).unwrap();
    // SAFETY: a and b are live with l64 and l16k.
    unsafe {
      st_h.deallocate(a.cast(), l64);
      st_h.deallocate(b.cast(), l16k);
    }
    TlsSlabTlsf
      .with(|arena| arena.set_slab_empty_page_cache_limit(0))
      .unwrap();
    TlsSlabTlsf
      .with(|arena| arena.set_tlsf_empty_span_cache_limit(0))
      .unwrap();
    TlsSlabTlsf.try_destroy().expect("destroy slab+tlsf");

    TlsTlsfEpoch.init(opts).expect("init tlsf+epoch");
    let te_h = TlsTlsfEpoch;
    let te_e = te_h.epoch();
    let a = te_h.allocate(l16k).unwrap();
    let b = te_e.allocate(l64).unwrap();
    // SAFETY: a and b are live with l16k and l64.
    unsafe {
      te_e.deallocate(a.cast(), l16k);
      te_h.deallocate(b.cast(), l64);
    }
    TlsTlsfEpoch
      .with(|arena| arena.set_tlsf_empty_span_cache_limit(0))
      .unwrap();
    TlsTlsfEpoch
      .with(|arena| arena.try_reset_epochs())
      .unwrap()
      .unwrap();
    TlsTlsfEpoch.try_destroy().expect("destroy tlsf+epoch");

    TlsSlabEpoch.init(opts).expect("init slab+epoch");
    let se_h = TlsSlabEpoch;
    let se_e = se_h.epoch();
    assert!(se_h.allocate(l16k).is_err());
    let a = se_h.allocate(l64).unwrap();
    let b = se_e.allocate(l16k).unwrap();
    // SAFETY: a and b are live with l64 and l16k.
    unsafe {
      se_e.deallocate(a.cast(), l64);
      se_h.deallocate(b.cast(), l16k);
    }
    TlsSlabEpoch
      .with(|arena| arena.set_slab_empty_page_cache_limit(0))
      .unwrap();
    TlsSlabEpoch
      .with(|arena| arena.try_reset_epochs())
      .unwrap()
      .unwrap();
    TlsSlabEpoch.try_destroy().expect("destroy slab+epoch");
  })
  .join()
  .expect("TLS composite dual-view thread panicked");
}
