#![cfg(all(
  feature = "arena",
  feature = "tracing",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  sync::atomic::{AtomicBool, Ordering},
};
use std::{
  rc::Rc,
  sync::{Arc, Mutex},
};

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
use rarena_allocator::arena::{
  Arena, ArenaOptions, BackingKind, Epoch, EpochOptions, Hybrid, LocalArena, MemoryOptions,
  PurgeMode, Slab, SyncOptions, Tlsf, TlsfOptions,
};

mod support;

use support::config::{Detailed, Fallback, Pages4K, Reuse};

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
    let opts1 = ArenaOptions::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(256 * 1024),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
    let arena1 = LocalArena::<Detailed<Epoch>>::try_new(opts1).unwrap();

    let mut pages = vec![AlignedPage([MaybeUninit::new(0); 4096]); 8];
    let len = pages.len() * 4096;
    // SAFETY: contiguous AlignedPage array reinterpreted as [MaybeUninit<u8>].
    let slice =
      unsafe { core::slice::from_raw_parts_mut(pages.as_mut_ptr().cast::<MaybeUninit<u8>>(), len) };
    let opts2 = ArenaOptions::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
    let arena2 =
      LocalArena::<Fallback<Reuse<Pages4K<Epoch>, false, false>>>::try_from_slice(slice, opts2)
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

    arena1.advance_epoch();
    arena1.reset_idle_epochs();
    arena1.try_reset_epochs().unwrap();
    let stats = arena1.stats();
    let report = arena1.purge(PurgeMode::ToPool);
    let diag = arena1.take_diagnostics();

    let h = Rc::new(arena2);
    let _ = h.stats();
    drop(h);
    drop(arena1);

    // Also exercise LocalTlsfArena while subscriber panics on ANY trace call!
    let tlsf_arena = LocalArena::<Detailed<Tlsf>>::try_new(opts1).unwrap();
    let pt = tlsf_arena.allocate(l64).unwrap();
    // SAFETY: pt is live with l64.
    let pt = unsafe { tlsf_arena.grow_zeroed(pt.cast(), l64, l128) }.unwrap();
    // SAFETY: pt is live with l128.
    let pt = unsafe { tlsf_arena.shrink(pt.cast(), l128, l32) }.unwrap();
    // SAFETY: pt is live with l32.
    unsafe { tlsf_arena.deallocate(pt.cast(), l32) };
    let tlsf_stats = tlsf_arena.stats();
    let _ = tlsf_arena.purge(PurgeMode::ToPool);
    let _ = tlsf_arena.take_diagnostics();
    drop(tlsf_arena);

    let slab_fl = LocalArena::<Detailed<Slab>>::try_new(opts1).unwrap();
    let ps = slab_fl.allocate(l64).unwrap();
    // SAFETY: ps is live with l64.
    let ps = unsafe { slab_fl.grow_zeroed(ps.cast(), l64, l128) }.unwrap();
    // SAFETY: ps is live with l128.
    let ps = unsafe { slab_fl.shrink(ps.cast(), l128, l32) }.unwrap();
    // SAFETY: ps is live with l32.
    unsafe { slab_fl.deallocate(ps.cast(), l32) };
    slab_fl.set_slab_empty_page_cache_limit(1);
    let slab_stats = slab_fl.stats();
    let _ = slab_fl.purge(PurgeMode::ToPool);
    let _ = slab_fl.take_diagnostics();
    drop(slab_fl);

    let slab_plain = LocalArena::<Slab>::try_new(opts1).unwrap();
    let pb = slab_plain.allocate_zeroed(l64).unwrap();
    // SAFETY: pb is live with l64.
    unsafe { slab_plain.deallocate(pb.cast(), l64) };
    let _ = slab_plain.purge(PurgeMode::ToPool);
    drop(slab_plain);

    let hyb_opts = ArenaOptions::new()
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
    let hybrid = LocalArena::<Detailed<Hybrid>>::try_new(hyb_opts).unwrap();
    let l16k = Layout::from_size_align(16 * 1024, 64).unwrap();
    let l256k = Layout::from_size_align(256 * 1024, 64 * 1024).unwrap();
    let hs = hybrid.allocate(l64).unwrap();
    let ht = hybrid.allocate(l16k).unwrap();
    let hh = hybrid.allocate(l256k).unwrap();
    let he = hybrid.epoch().allocate(l64).unwrap();
    let hybrid_stats = hybrid.stats();
    // SAFETY: All four allocations are live with their layouts.
    unsafe {
      hybrid.deallocate(hs.cast(), l64);
      hybrid.deallocate(ht.cast(), l16k);
      hybrid.deallocate(hh.cast(), l256k);
      hybrid.epoch().deallocate(he.cast(), l64);
    }
    hybrid.set_slab_empty_page_cache_limit(1);
    hybrid.set_tlsf_empty_span_cache_limit(1);
    hybrid.advance_epoch();
    hybrid.reset_idle_epochs();
    hybrid.try_reset_epochs().unwrap();
    let _ = hybrid.purge(PurgeMode::ToPool);
    let _ = hybrid.take_diagnostics();
    drop(hybrid);

    #[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
    let (sync_stats, sync_diag) = {
      let sync_opts = hyb_opts.with_sync(SyncOptions::new().with_max_shards(4));
      let sync_arena = Arena::<Detailed<Hybrid>>::try_new(sync_opts).unwrap();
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
      sync_arena.reset_idle_epochs();
      sync_arena.try_reset_epochs().unwrap();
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
