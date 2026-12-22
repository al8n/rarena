#![cfg(all(
  feature = "mem",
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

use rarena_allocator::mem::{
  BackingKind, BitmapTracker, DefaultSlabClasses, DefaultTlsfProfile, DestroyError,
  DetailedMetrics, EpochOptions, InitError, IntrusiveFreelist, LocalEpochInner, LocalHybridInner,
  LocalSlabEpochInner, LocalSlabInner, LocalSlabTlsfInner, LocalTlsfEpochInner, LocalTlsfInner,
  MemoryOptions, NoMetrics, Options, PurgeMode, ReturnError, SlabOptions, TlsControlError,
  TlsResetError, TlsfOptions,
  tls::{TlsEpochHandle, define_tls_arena},
};

fn small_heap_opts() -> Options {
  Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
}

#[test]
fn c8_c9_tls_full_lifecycle_reinit_and_detailed_metrics() {
  define_tls_arena!(struct TlsLifecycle: LocalEpochInner<'static, 16, true, true, ReturnError, DetailedMetrics>;);

  assert_eq!(core::mem::size_of::<TlsLifecycle>(), 0);

  std::thread::spawn(|| {
    let h = TlsLifecycle::new();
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
    assert_eq!(
      TlsLifecycle::try_destroy(),
      Err(DestroyError::NotInitialized)
    );
    assert_eq!(TlsLifecycle::stats(), Err(TlsControlError::NotInitialized));
    assert_eq!(
      TlsLifecycle::take_diagnostics(),
      Err(TlsControlError::NotInitialized)
    );
    assert_eq!(
      TlsLifecycle::purge(PurgeMode::ToPool),
      Err(TlsControlError::NotInitialized)
    );
    assert_eq!(
      TlsLifecycle::advance_epoch(),
      Err(TlsControlError::NotInitialized)
    );
    assert_eq!(
      TlsLifecycle::reset_idle(),
      Err(TlsControlError::NotInitialized)
    );
    assert_eq!(
      TlsLifecycle::try_reset_all(),
      Err(TlsResetError::NotInitialized)
    );

    // Initialize and reject double init.
    TlsLifecycle::init(small_heap_opts()).expect("init");
    assert_eq!(
      TlsLifecycle::init(small_heap_opts()),
      Err(InitError::AlreadyInitialized)
    );

    // Allocate, grow_zeroed, shrink, check try_destroy Busy stays Ready.
    let p = h.allocate(l64).expect("alloc");
    // SAFETY: p is live with l64.
    unsafe { p.cast::<u8>().as_ptr().write_bytes(0x2A, 64) };
    assert_eq!(
      TlsLifecycle::try_destroy(),
      Err(DestroyError::Busy { live_allocs: 1 })
    );
    assert_eq!(
      TlsLifecycle::try_reset_all(),
      Err(TlsResetError::Busy { live_allocs: 1 })
    );

    // SAFETY: p is live with l64.
    let p = unsafe { h.grow_zeroed(p.cast(), l64, l128) }.expect("grow_zeroed");
    // SAFETY: p preserves 0..64 and zeroes 64..128.
    unsafe {
      let s = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), 128);
      assert!(s[..64].iter().all(|&b| b == 0x2A));
      assert!(s[64..].iter().all(|&b| b == 0));
    }
    let m = TlsLifecycle::stats().unwrap().metrics().unwrap();
    assert_eq!(m.alloc_count(), 1);
    assert_eq!(m.realloc_count(), 1);
    assert_eq!(m.in_place_grow_hits(), 1);

    // Free and destroy cleanly -> Destroyed -> re-init on live thread succeeds!
    // SAFETY: p is live with l128.
    unsafe { h.deallocate(p.cast(), l128) };
    TlsLifecycle::advance_epoch().unwrap();
    TlsLifecycle::reset_idle().unwrap();
    TlsLifecycle::try_reset_all().unwrap();
    let _ = TlsLifecycle::purge(PurgeMode::ToPool).unwrap();
    assert_eq!(TlsLifecycle::take_diagnostics().unwrap().purge_calls(), 1);

    TlsLifecycle::try_destroy().expect("destroy cleanly");
    assert_eq!(TlsLifecycle::stats(), Err(TlsControlError::NotInitialized));

    // Re-init on the same live thread!
    TlsLifecycle::init(small_heap_opts()).expect("re-init");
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
  define_tls_arena!(struct TlsKeyA: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
  define_tls_arena!(struct TlsKeyB: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);

  struct LateGuard(Arc<AtomicUsize>);

  impl Drop for LateGuard {
    fn drop(&mut self) {
      let l64 = Layout::from_size_align(64, 8).unwrap();
      let hb = TlsKeyB::new();
      let ha = TlsKeyA::new();
      // Even if TlsKeyB was never initialized, once TlsKeyA's slot destructor ran
      // mark_terminated(), TlsKeyB must permanently observe ThreadTeardown!
      if TlsKeyB::init(small_heap_opts()) == Err(InitError::ThreadTeardown) {
        self.0.fetch_add(1, Ordering::SeqCst);
      }
      assert!(hb.allocate(l64).is_err());
      assert!(ha.allocate(l64).is_err());
      // SAFETY: safe no-op during teardown.
      unsafe {
        hb.deallocate(l64.dangling_ptr(), l64);
        ha.deallocate(l64.dangling_ptr(), l64);
      }
      assert_eq!(TlsKeyB::stats(), Err(TlsControlError::ThreadTeardown));
      assert_eq!(TlsKeyB::try_destroy(), Err(DestroyError::ThreadTeardown));
      assert_eq!(TlsKeyB::try_reset_all(), Err(TlsResetError::ThreadTeardown));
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
    TlsKeyA::init(small_heap_opts()).expect("init key A");
    let h = TlsKeyA::new();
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
  #[derive(Clone, Copy, Default)]
  struct PreExistingSendSync;

  impl PreExistingSendSync {
    const fn new() -> Self {
      Self
    }
  }

  fn assert_send_sync<T: Send + Sync>() {}
  fn assert_copy_clone_default<T: Copy + Clone + Default>() {}

  // Disabled cfg must omit both the struct and all generated impls without colliding with
  // the pre-existing Send + Sync type of the same name.
  define_tls_arena!(
    #[cfg(any())]
    struct PreExistingSendSync: LocalEpochInner<'static>;
  );

  // Interleaved doc, cfg, and allow attributes must compile cleanly with manual Clone/Copy/Default.
  define_tls_arena!(
    /// Custom doc on an active TLS arena handle.
    #[cfg(all())]
    #[allow(dead_code)]
    struct AttrTestedTls: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;
  );

  assert_send_sync::<PreExistingSendSync>();
  assert_copy_clone_default::<AttrTestedTls>();
  let _ = PreExistingSendSync::new();
  let a = AttrTestedTls::default();
  let _b = a;
}

#[test]
fn c8_unregistered_tls_slot_drop_leaves_live_keys_usable() {
  define_tls_arena!(struct TlsLiveIsolated: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);

  std::thread::spawn(|| {
    TlsLiveIsolated::init(small_heap_opts()).expect("init live key");
    let handle = TlsLiveIsolated::new();
    let l64 = Layout::from_size_align(64, 8).unwrap();
    let p = handle.allocate(l64).expect("alloc before standalone drop");

    // Dropping a standalone TlsSlot::new() that was never accessed via a TlsKey
    // must leave the thread active and unrelated live keys usable.
    let standalone = rarena_allocator::mem::tls::TlsSlot::<
      LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>,
    >::new();
    drop(standalone);

    assert_eq!(TlsLiveIsolated::stats().unwrap().region_live_allocs(), 1);
    let q = handle.allocate(l64).expect("alloc after standalone drop");
    // SAFETY: p and q are live allocations with layout l64.
    unsafe {
      handle.deallocate(q.cast(), l64);
      handle.deallocate(p.cast(), l64);
    }
    TlsLiveIsolated::try_destroy().expect("destroy cleanly after standalone drop");
    TlsLiveIsolated::init(small_heap_opts()).expect("re-init cleanly after standalone drop");
    TlsLiveIsolated::try_destroy().expect("final destroy cleanly");
  })
  .join()
  .expect("unregistered slot isolation thread panicked");
}

#[test]
fn c8_c9_tls_tlsf_lifecycle_reinit_and_detailed_metrics() {
  define_tls_arena!(struct TlsTlsfLifecycle: LocalTlsfInner<'static, DefaultTlsfProfile, ReturnError, DetailedMetrics>;);

  assert_eq!(core::mem::size_of::<TlsTlsfLifecycle>(), 0);

  std::thread::spawn(|| {
    let h = TlsTlsfLifecycle::new();
    let zst = Layout::from_size_align(0, 8).unwrap();
    let l64 = Layout::from_size_align(64, 16).unwrap();
    let l128 = Layout::from_size_align(128, 64).unwrap();

    assert_eq!(h.allocate(zst).unwrap().len(), 0);
    // SAFETY: zst has size 0.
    unsafe { h.deallocate(zst.dangling_ptr(), zst) };
    assert!(h.allocate(l64).is_err());
    // SAFETY: uninitialized deallocate is a safe no-op.
    unsafe { h.deallocate(l64.dangling_ptr(), l64) };
    assert_eq!(
      TlsTlsfLifecycle::try_destroy(),
      Err(DestroyError::NotInitialized)
    );
    assert_eq!(
      TlsTlsfLifecycle::stats(),
      Err(TlsControlError::NotInitialized)
    );

    TlsTlsfLifecycle::init(small_heap_opts()).expect("init tlsf");
    assert_eq!(
      TlsTlsfLifecycle::init(small_heap_opts()),
      Err(InitError::AlreadyInitialized)
    );

    let p = h.allocate(l64).expect("alloc");
    // SAFETY: p is live over 0..64.
    unsafe { p.cast::<u8>().as_ptr().write_bytes(0x3B, 64) };
    assert_eq!(
      TlsTlsfLifecycle::try_destroy(),
      Err(DestroyError::Busy { live_allocs: 1 })
    );

    // SAFETY: p is live with l64.
    let p = unsafe { h.grow_zeroed(p.cast(), l64, l128) }.expect("grow_zeroed");
    assert!(p.cast::<u8>().addr().get().is_multiple_of(64));
    // SAFETY: p preserves 0..64 and zeroes 64..p.len().
    unsafe {
      let s = core::slice::from_raw_parts(p.cast::<u8>().as_ptr(), p.len());
      assert!(s[..64].iter().all(|&b| b == 0x3B));
      assert!(s[64..].iter().all(|&b| b == 0));
    }
    let st = TlsTlsfLifecycle::stats().unwrap();
    assert!(st.tlsf().is_some() && st.epoch().is_none());
    let m = st.metrics().unwrap();
    assert_eq!(m.alloc_count(), 1);
    assert_eq!(m.realloc_count(), 1);
    assert_eq!(m.tail_lifo_hits(), 0);

    // SAFETY: p is live with l128.
    unsafe { h.deallocate(p.cast(), l128) };
    let rep = TlsTlsfLifecycle::purge(PurgeMode::ReleasePhysical).unwrap();
    assert_eq!(rep.scanned_free_bytes(), 0);
    assert_eq!(
      TlsTlsfLifecycle::take_diagnostics().unwrap().purge_calls(),
      1
    );

    TlsTlsfLifecycle::try_destroy().expect("destroy cleanly");
    assert_eq!(
      TlsTlsfLifecycle::stats(),
      Err(TlsControlError::NotInitialized)
    );

    // Re-init on the same live thread.
    TlsTlsfLifecycle::init(small_heap_opts()).expect("re-init tlsf");
    let q = h.allocate_zeroed(l64).expect("alloc after re-init");
    // SAFETY: q is live with l64.
    unsafe { h.deallocate(q.cast(), l64) };
  })
  .join()
  .expect("TLS TLSF lifecycle thread panicked");
}

#[test]
fn tls_slab_lifecycle_reinit_cache_limit_and_detailed_metrics() {
  define_tls_arena!(struct TlsSlabFl: LocalSlabInner<'static, DefaultSlabClasses, IntrusiveFreelist, 16, 13, ReturnError, DetailedMetrics>;);
  define_tls_arena!(struct TlsSlabBm: LocalSlabInner<'static, DefaultSlabClasses, BitmapTracker, 16, 13, ReturnError, NoMetrics>;);

  assert_eq!(core::mem::size_of::<TlsSlabFl>(), 0);
  assert_eq!(core::mem::size_of::<TlsSlabBm>(), 0);

  std::thread::spawn(|| {
    let h = TlsSlabFl::new();
    let zst = Layout::from_size_align(0, 8).unwrap();
    let l40 = Layout::from_size_align(40, 8).unwrap();
    let l60 = Layout::from_size_align(60, 8).unwrap();

    assert_eq!(h.allocate(zst).unwrap().len(), 0);
    // SAFETY: zst has size 0.
    unsafe { h.deallocate(zst.dangling_ptr(), zst) };
    assert!(h.allocate(l40).is_err());
    assert_eq!(TlsSlabFl::try_destroy(), Err(DestroyError::NotInitialized));
    assert_eq!(
      TlsSlabFl::set_slab_empty_page_cache_limit(1),
      Err(TlsControlError::NotInitialized)
    );

    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(512 * 1024),
      )
      .with_slab(SlabOptions::new().with_empty_page_cache_limit(2));

    TlsSlabFl::init(opts).expect("init slab");
    assert_eq!(TlsSlabFl::init(opts), Err(InitError::AlreadyInitialized));

    let p = h.allocate(l40).expect("alloc");
    assert_eq!(p.len(), 40);
    // SAFETY: p is live over 0..40.
    unsafe { p.cast::<u8>().as_ptr().write_bytes(0x6D, 40) };
    assert_eq!(
      TlsSlabFl::try_destroy(),
      Err(DestroyError::Busy { live_allocs: 1 })
    );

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

    let st = TlsSlabFl::stats().unwrap();
    assert!(st.slab().is_some() && st.epoch().is_none() && st.tlsf().is_none());
    let m = st.metrics().unwrap();
    assert_eq!(m.alloc_count(), 1);
    assert_eq!(m.dealloc_count(), 1);
    assert_eq!(m.realloc_count(), 2);
    assert_eq!(m.in_place_grow_hits(), 1);
    assert_eq!(st.slab().unwrap().empty_cached_pages(), 2);

    TlsSlabFl::set_slab_empty_page_cache_limit(0).unwrap();
    assert_eq!(
      TlsSlabFl::stats()
        .unwrap()
        .slab()
        .unwrap()
        .empty_cached_pages(),
      0
    );
    let _ = TlsSlabFl::purge(PurgeMode::ToPool).unwrap();
    assert_eq!(TlsSlabFl::take_diagnostics().unwrap().purge_calls(), 1);

    TlsSlabFl::try_destroy().expect("destroy cleanly");
    assert_eq!(TlsSlabFl::stats(), Err(TlsControlError::NotInitialized));

    TlsSlabFl::init(opts).expect("re-init slab");
    let q = h.allocate_zeroed(l64).expect("alloc after re-init");
    // SAFETY: q is live with l64.
    unsafe { h.deallocate(q.cast(), l64) };
    TlsSlabFl::try_destroy().expect("destroy final");

    TlsSlabBm::init(opts).expect("init bitmap slab");
    let bh = TlsSlabBm::new();
    let b = bh.allocate_zeroed(l64).expect("bitmap alloc");
    assert!(TlsSlabBm::stats().unwrap().metrics().is_none());
    // SAFETY: b is live with l64.
    unsafe { bh.deallocate(b.cast(), l64) };
    TlsSlabBm::try_destroy().expect("destroy bitmap");
  })
  .join()
  .expect("TLS slab lifecycle thread panicked");
}

#[test]
fn tls_dual_view_composite_lifecycle_and_handles() {
  define_tls_arena!(struct TlsSlabTlsf: LocalSlabTlsfInner<'static, DefaultSlabClasses, IntrusiveFreelist, DefaultTlsfProfile, 16, 13, ReturnError, DetailedMetrics>;);
  define_tls_arena!(struct TlsTlsfEpoch: LocalTlsfEpochInner<'static, DefaultTlsfProfile, 16, true, true, ReturnError, DetailedMetrics>;);
  define_tls_arena!(struct TlsSlabEpoch: LocalSlabEpochInner<'static, DefaultSlabClasses, IntrusiveFreelist, 16, 13, true, true, ReturnError, DetailedMetrics>;);
  define_tls_arena!(struct TlsHybrid: LocalHybridInner<'static, DefaultSlabClasses, IntrusiveFreelist, DefaultTlsfProfile, 16, 13, true, true, ReturnError, DetailedMetrics>;);

  assert_eq!(core::mem::size_of::<TlsSlabTlsf>(), 0);
  assert_eq!(core::mem::size_of::<TlsTlsfEpoch>(), 0);
  assert_eq!(core::mem::size_of::<TlsEpochHandle<TlsTlsfEpoch>>(), 0);
  assert_eq!(core::mem::size_of::<TlsSlabEpoch>(), 0);
  assert_eq!(core::mem::size_of::<TlsEpochHandle<TlsSlabEpoch>>(), 0);
  assert_eq!(core::mem::size_of::<TlsHybrid>(), 0);
  assert_eq!(core::mem::size_of::<TlsEpochHandle<TlsHybrid>>(), 0);

  std::thread::spawn(|| {
    let opts = Options::new()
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
    let hyb = TlsHybrid::new();
    let ep = hyb.epoch();
    assert!(hyb.allocate(l64).is_err());
    assert!(ep.allocate(l64).is_err());
    assert_eq!(ep.stats(), Err(TlsControlError::NotInitialized));
    assert_eq!(
      TlsHybrid::set_tlsf_empty_span_cache_limit(1),
      Err(TlsControlError::NotInitialized)
    );

    // Initialize LocalHybridInner in TLS and exercise primary + epoch views sharing one slot.
    TlsHybrid::init(opts).expect("init hybrid");
    assert_eq!(TlsHybrid::init(opts), Err(InitError::AlreadyInitialized));

    let p_slab = hyb.allocate(l64).expect("slab");
    let p_tlsf = hyb.allocate(l16k).expect("tlsf");
    let p_huge = hyb.allocate(l256k).expect("huge");
    let p_ep = ep.allocate(l16k).expect("epoch");

    let st = ep.stats().expect("stats via epoch handle");
    assert_eq!(st.region_live_allocs(), 4);
    assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 1);
    assert_eq!(
      TlsHybrid::try_destroy(),
      Err(DestroyError::Busy { live_allocs: 4 })
    );

    // Cross-view relocation: Slab -> Epoch via ep.grow_zeroed updates epoch_region_live_allocs.
    // SAFETY: p_slab is live over 0..64.
    unsafe { p_slab.cast::<u8>().as_ptr().write_bytes(0x7E, 64) };
    // SAFETY: p_slab is live with l64.
    let moved_ep = unsafe { ep.grow_zeroed(p_slab.cast(), l64, l16k) }.expect("slab -> epoch");
    assert_eq!(
      TlsHybrid::stats()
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

    TlsHybrid::set_slab_empty_page_cache_limit(1).unwrap();
    TlsHybrid::set_tlsf_empty_span_cache_limit(1).unwrap();
    ep.advance_epoch().unwrap();
    ep.reset_idle().unwrap();
    ep.try_reset_all().unwrap();
    let _ = ep.purge(PurgeMode::ToPool).unwrap();
    assert_eq!(ep.take_diagnostics().unwrap().purge_calls(), 1);
    TlsHybrid::try_destroy().expect("destroy hybrid");

    // Re-init on the same live thread.
    TlsHybrid::init(opts).expect("re-init hybrid");
    let q = ep.allocate_zeroed(l64).expect("alloc after re-init");
    // SAFETY: q is live with l64.
    unsafe { hyb.deallocate(q.cast(), l64) };
    TlsHybrid::try_destroy().expect("destroy hybrid final");

    // Exercise the remaining three composite TLS arena types.
    TlsSlabTlsf::init(opts).expect("init slab+tlsf");
    let st_h = TlsSlabTlsf::new();
    let a = st_h.allocate(l64).unwrap();
    let b = st_h.allocate(l16k).unwrap();
    // SAFETY: a and b are live with l64 and l16k.
    unsafe {
      st_h.deallocate(a.cast(), l64);
      st_h.deallocate(b.cast(), l16k);
    }
    TlsSlabTlsf::set_slab_empty_page_cache_limit(0).unwrap();
    TlsSlabTlsf::set_tlsf_empty_span_cache_limit(0).unwrap();
    TlsSlabTlsf::try_destroy().expect("destroy slab+tlsf");

    TlsTlsfEpoch::init(opts).expect("init tlsf+epoch");
    let te_h = TlsTlsfEpoch::new();
    let te_e = te_h.epoch();
    let a = te_h.allocate(l16k).unwrap();
    let b = te_e.allocate(l64).unwrap();
    // SAFETY: a and b are live with l16k and l64.
    unsafe {
      te_e.deallocate(a.cast(), l16k);
      te_h.deallocate(b.cast(), l64);
    }
    TlsTlsfEpoch::set_tlsf_empty_span_cache_limit(0).unwrap();
    te_e.try_reset_all().unwrap();
    TlsTlsfEpoch::try_destroy().expect("destroy tlsf+epoch");

    TlsSlabEpoch::init(opts).expect("init slab+epoch");
    let se_h = TlsSlabEpoch::new();
    let se_e = se_h.epoch();
    assert!(se_h.allocate(l16k).is_err());
    let a = se_h.allocate(l64).unwrap();
    let b = se_e.allocate(l16k).unwrap();
    // SAFETY: a and b are live with l64 and l16k.
    unsafe {
      se_e.deallocate(a.cast(), l64);
      se_h.deallocate(b.cast(), l16k);
    }
    TlsSlabEpoch::set_slab_empty_page_cache_limit(0).unwrap();
    se_e.try_reset_all().unwrap();
    TlsSlabEpoch::try_destroy().expect("destroy slab+epoch");
  })
  .join()
  .expect("TLS composite dual-view thread panicked");
}
