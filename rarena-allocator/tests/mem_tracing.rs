#![cfg(all(
  feature = "mem",
  feature = "tracing",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  sync::atomic::{AtomicBool, Ordering},
};
use std::sync::{Arc, Mutex};

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
use rarena_allocator::mem::SyncHybridArena;
use rarena_allocator::mem::{
  BackingKind, BitmapTracker, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics,
  EpochOptions, FallbackGlobal, IntrusiveFreelist, LocalEpochArena, LocalHybridArena,
  LocalSlabArena, LocalTlsfArena, MemoryOptions, NoMetrics, Options, PurgeMode, ReturnError,
  SyncOptions, TlsfOptions,
};
use tracing::{Event, Id, Metadata, Subscriber, span};

struct GuardSubscriber {
  forbid: Arc<AtomicBool>,
  targets: Arc<Mutex<Vec<String>>>,
}

impl Subscriber for GuardSubscriber {
  fn enabled(&self, _metadata: &Metadata<'_>) -> bool {
    true
  }

  fn new_span(&self, _span: &span::Attributes<'_>) -> Id {
    if self.forbid.load(Ordering::SeqCst) {
      panic!("library-controlled mem method must NEVER invoke tracing subscriber (new_span)");
    }
    Id::from_u64(1)
  }

  fn record(&self, _span: &Id, _values: &span::Record<'_>) {
    if self.forbid.load(Ordering::SeqCst) {
      panic!("library-controlled mem method must NEVER invoke tracing subscriber (record)");
    }
  }

  fn record_follows_from(&self, _span: &Id, _follows: &Id) {
    if self.forbid.load(Ordering::SeqCst) {
      panic!("library-controlled mem method must NEVER invoke tracing subscriber (follows_from)");
    }
  }

  fn event(&self, event: &Event<'_>) {
    if self.forbid.load(Ordering::SeqCst) {
      panic!(
        "library-controlled mem method must NEVER invoke tracing subscriber (event target={})",
        event.metadata().target()
      );
    }
    self
      .targets
      .lock()
      .unwrap()
      .push(event.metadata().target().to_string());
  }

  fn enter(&self, _span: &Id) {}
  fn exit(&self, _span: &Id) {}
}

#[derive(Clone, Copy)]
#[repr(C, align(4096))]
struct AlignedPage([MaybeUninit<u8>; 4096]);

#[test]
fn c9_zero_subscriber_calls_inside_mem_and_explicit_caller_export() {
  let forbid = Arc::new(AtomicBool::new(true));
  let targets = Arc::new(Mutex::new(Vec::new()));
  let sub = GuardSubscriber {
    forbid: Arc::clone(&forbid),
    targets: Arc::clone(&targets),
  };

  tracing::subscriber::with_default(sub, || {
    // Two independent mem arenas exercised while subscriber panics on ANY trace call!
    let opts1 = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(256 * 1024),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
    let arena1 =
      LocalEpochArena::<16, true, true, ReturnError, DetailedMetrics>::try_new(opts1).unwrap();

    let mut pages = vec![AlignedPage([MaybeUninit::new(0); 4096]); 8];
    let len = pages.len() * 4096;
    // SAFETY: contiguous AlignedPage array reinterpreted as [MaybeUninit<u8>].
    let slice =
      unsafe { core::slice::from_raw_parts_mut(pages.as_mut_ptr().cast::<MaybeUninit<u8>>(), len) };
    let opts2 = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
    let arena2 =
      LocalEpochArena::<12, false, false, FallbackGlobal, NoMetrics>::try_from_slice(slice, opts2)
        .unwrap();

    let l64 = Layout::from_size_align(64, 8).unwrap();
    let l128 = Layout::from_size_align(128, 8).unwrap();
    let l32 = Layout::from_size_align(32, 8).unwrap();

    let p1 = arena1.allocate(l64).unwrap();
    // SAFETY: p1 is live with l64.
    let p1 = unsafe { arena1.grow_zeroed(p1.cast(), l64, l128) }.unwrap();
    // SAFETY: p1 is live with l128.
    let p1 = unsafe { arena1.shrink(p1.cast(), l128, l32) }.unwrap();
    // SAFETY: p1 is live with l32.
    unsafe { arena1.deallocate(p1.cast(), l32) };

    let p2 = arena2.allocate_zeroed(l64).unwrap();
    // SAFETY: p2 is live with l64.
    unsafe { arena2.deallocate(p2.cast(), l64) };

    arena1.advance_epoch().unwrap();
    arena1.reset_idle().unwrap();
    arena1.try_reset_all().unwrap();
    let stats = arena1.stats().unwrap();
    let report = arena1.purge(PurgeMode::ToPool).unwrap();
    let diag = arena1.take_diagnostics().unwrap();

    let h = arena2.into_handle();
    let _ = h.stats().unwrap();
    drop(h);
    drop(arena1);

    // Also exercise LocalTlsfArena while subscriber panics on ANY trace call!
    let tlsf_arena =
      LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_new(opts1).unwrap();
    let pt = tlsf_arena.allocate(l64).unwrap();
    // SAFETY: pt is live with l64.
    let pt = unsafe { tlsf_arena.grow_zeroed(pt.cast(), l64, l128) }.unwrap();
    // SAFETY: pt is live with l128.
    let pt = unsafe { tlsf_arena.shrink(pt.cast(), l128, l32) }.unwrap();
    // SAFETY: pt is live with l32.
    unsafe { tlsf_arena.deallocate(pt.cast(), l32) };
    let tlsf_stats = tlsf_arena.stats().unwrap();
    let _ = tlsf_arena.purge(PurgeMode::ToPool).unwrap();
    let _ = tlsf_arena.take_diagnostics().unwrap();
    drop(tlsf_arena);

    let slab_fl = LocalSlabArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      16,
      13,
      ReturnError,
      DetailedMetrics,
    >::try_new(opts1)
    .unwrap();
    let ps = slab_fl.allocate(l64).unwrap();
    // SAFETY: ps is live with l64.
    let ps = unsafe { slab_fl.grow_zeroed(ps.cast(), l64, l128) }.unwrap();
    // SAFETY: ps is live with l128.
    let ps = unsafe { slab_fl.shrink(ps.cast(), l128, l32) }.unwrap();
    // SAFETY: ps is live with l32.
    unsafe { slab_fl.deallocate(ps.cast(), l32) };
    slab_fl.set_slab_empty_page_cache_limit(1).unwrap();
    let slab_stats = slab_fl.stats().unwrap();
    let _ = slab_fl.purge(PurgeMode::ToPool).unwrap();
    let _ = slab_fl.take_diagnostics().unwrap();
    drop(slab_fl);

    let slab_bm =
      LocalSlabArena::<DefaultSlabClasses, BitmapTracker, 16, 13, ReturnError, NoMetrics>::try_new(
        opts1,
      )
      .unwrap();
    let pb = slab_bm.allocate_zeroed(l64).unwrap();
    // SAFETY: pb is live with l64.
    unsafe { slab_bm.deallocate(pb.cast(), l64) };
    let _ = slab_bm.purge(PurgeMode::ToPool).unwrap();
    drop(slab_bm);

    let hyb_opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(2 * 1024 * 1024),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(256 * 1024)
          .with_huge_direct_threshold(256 * 1024),
      );
    let hybrid = LocalHybridArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      16,
      13,
      true,
      true,
      ReturnError,
      DetailedMetrics,
    >::try_new(hyb_opts)
    .unwrap();
    let l16k = Layout::from_size_align(16 * 1024, 64).unwrap();
    let l256k = Layout::from_size_align(256 * 1024, 64 * 1024).unwrap();
    let hs = hybrid.allocate(l64).unwrap();
    let ht = hybrid.allocate(l16k).unwrap();
    let hh = hybrid.allocate(l256k).unwrap();
    let he = hybrid.epoch().allocate(l64).unwrap();
    let hybrid_stats = hybrid.stats().unwrap();
    // SAFETY: All four allocations are live with their layouts.
    unsafe {
      hybrid.deallocate(hs.cast(), l64);
      hybrid.deallocate(ht.cast(), l16k);
      hybrid.deallocate(hh.cast(), l256k);
      hybrid.epoch().deallocate(he.cast(), l64);
    }
    hybrid.set_slab_empty_page_cache_limit(1).unwrap();
    hybrid.set_tlsf_empty_span_cache_limit(1).unwrap();
    hybrid.advance_epoch().unwrap();
    hybrid.reset_idle().unwrap();
    hybrid.try_reset_all().unwrap();
    let _ = hybrid.purge(PurgeMode::ToPool).unwrap();
    let _ = hybrid.take_diagnostics().unwrap();
    drop(hybrid);

    #[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
    let (sync_stats, sync_diag) = {
      let sync_opts = hyb_opts.with_sync(SyncOptions::new().with_max_shards(4));
      let sync_arena = SyncHybridArena::<
        16,
        13,
        DefaultSlabClasses,
        IntrusiveFreelist,
        DefaultTlsfProfile,
        true,
        true,
        ReturnError,
        DetailedMetrics,
      >::try_new(sync_opts)
      .unwrap();
      let ss = sync_arena.allocate(l64).unwrap();
      let st = sync_arena.allocate(l16k).unwrap();
      let sh = sync_arena.allocate(l256k).unwrap();
      let se = sync_arena.epoch().allocate(l64).unwrap();
      let stats_snap = sync_arena.stats();
      // SAFETY: All four allocations are live with their layouts.
      unsafe {
        sync_arena.deallocate(ss.cast(), l64);
        sync_arena.deallocate(st.cast(), l16k);
        sync_arena.deallocate(sh.cast(), l256k);
        sync_arena.epoch().deallocate(se.cast(), l64);
      }
      let _ = sync_arena.set_slab_empty_page_cache_limit(1);
      let _ = sync_arena.set_tlsf_empty_span_cache_limit(1);
      sync_arena.advance_epoch();
      sync_arena.reset_idle();
      sync_arena.try_reset_all().unwrap();
      let _ = sync_arena.purge(PurgeMode::ToPool);
      let diag_snap = sync_arena.take_diagnostics();
      drop(sync_arena);
      (stats_snap, diag_snap)
    };

    // Zero events emitted during all library-controlled mem calls!
    assert!(targets.lock().unwrap().is_empty());

    // Now caller explicitly invokes emit_* outside allocator call stacks!
    forbid.store(false, Ordering::SeqCst);
    rarena_allocator::tracing::emit_stats(&stats);
    rarena_allocator::tracing::emit_stats(&tlsf_stats);
    rarena_allocator::tracing::emit_stats(&slab_stats);
    rarena_allocator::tracing::emit_stats(&hybrid_stats);
    #[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
    {
      rarena_allocator::tracing::emit_stats(&sync_stats);
      rarena_allocator::tracing::emit_diagnostics(&sync_diag);
    }
    rarena_allocator::tracing::emit_purge(&report);
    rarena_allocator::tracing::emit_diagnostics(&diag);

    let recorded = targets.lock().unwrap().clone();
    #[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
    let expected = vec![
      "rarena::stats".to_string(),
      "rarena::stats".to_string(),
      "rarena::stats".to_string(),
      "rarena::stats".to_string(),
      "rarena::stats".to_string(),
      "rarena::diagnostics".to_string(),
      "rarena::purge".to_string(),
      "rarena::diagnostics".to_string(),
    ];
    #[cfg(not(all(target_has_atomic = "64", target_has_atomic = "ptr")))]
    let expected = vec![
      "rarena::stats".to_string(),
      "rarena::stats".to_string(),
      "rarena::stats".to_string(),
      "rarena::stats".to_string(),
      "rarena::purge".to_string(),
      "rarena::diagnostics".to_string(),
    ];
    assert_eq!(recorded, expected);
  });
}
