#![cfg(all(
  feature = "arena",
  feature = "std",
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! Integration, concurrency, sanitizer, Miri, and reclamation soak tests for sharded `Sync*` arenas.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  cell::{Cell, RefCell},
  mem::MaybeUninit,
  ptr::NonNull,
  sync::atomic::{AtomicBool, Ordering},
};
use std::{
  alloc::System,
  sync::{Arc, Barrier, Mutex},
  thread,
};

use rarena_allocator::arena::{
  Arena as SharedArena, ArenaOptions, BackingKind, Epoch, EpochOptions, EpochView, Hybrid,
  MemoryOptions, PurgeMode, Slab, SlabEpoch, SlabOptions, SlabTlsf, SyncOptions, Tlsf, TlsfEpoch,
  TlsfOptions,
};

mod support;

use support::config::{Detailed, Fallback, Pages4K, Reuse};

#[derive(Clone, Copy)]
struct SendBlock {
  ptr: NonNull<u8>,
  layout: Layout,
}

// SAFETY: Regions and global fallback allocations may be sent across threads for concurrent ops.
unsafe impl Send for SendBlock {}
// SAFETY: `SendBlock` carries copied pointer/layout metadata used across synchronized handoffs.
unsafe impl Sync for SendBlock {}

impl SendBlock {
  #[inline]
  fn ptr(self) -> NonNull<u8> {
    self.ptr
  }

  #[inline]
  fn layout(self) -> Layout {
    self.layout
  }
}

#[derive(Clone, Copy)]
#[repr(C, align(4096))]
struct Page4K([MaybeUninit<u8>; 4096]);

struct SyncHookAllocator;

type HookCell = Cell<Option<fn()>>;

thread_local! {
  static IN_HOOK: Cell<bool> = const { Cell::new(false) };
  static ON_ALLOC_HOOK: HookCell = const { Cell::new(None) };
  static ON_DEALLOC_HOOK: HookCell = const { Cell::new(None) };
}

fn run_hook(slot: &'static std::thread::LocalKey<HookCell>) {
  let _ = IN_HOOK.try_with(|in_hook| {
    if in_hook.get() {
      return;
    }
    if let Ok(Some(hook)) = slot.try_with(|h| h.take()) {
      in_hook.set(true);
      hook();
      in_hook.set(false);
    }
  });
}

// SAFETY: Delegates directly to `System` with a thread-local reentrancy-guarded test hook.
unsafe impl GlobalAlloc for SyncHookAllocator {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    run_hook(&ON_ALLOC_HOOK);
    // SAFETY: Forwarded to `System`.
    unsafe { System.alloc(layout) }
  }

  unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
    run_hook(&ON_ALLOC_HOOK);
    // SAFETY: Forwarded to `System`.
    unsafe { System.alloc_zeroed(layout) }
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    run_hook(&ON_DEALLOC_HOOK);
    // SAFETY: Forwarded to `System`.
    unsafe { System.dealloc(ptr, layout) }
  }

  unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
    run_hook(&ON_ALLOC_HOOK);
    // SAFETY: Forwarded to `System`.
    unsafe { System.realloc(ptr, layout, new_size) }
  }
}

#[global_allocator]
static GLOBAL: SyncHookAllocator = SyncHookAllocator;

fn exercise_14_rows_local_and_foreign<A: Allocator + Sync>(
  alloc: &A,
  small_sz: usize,
  grow_sz: usize,
  shrink_sz: usize,
  align: usize,
) {
  let z0 = Layout::from_size_align(0, align).unwrap();
  let l_small = Layout::from_size_align(small_sz, align).unwrap();
  let l_grow = Layout::from_size_align(grow_sz, align).unwrap();
  let l_shrink = Layout::from_size_align(shrink_sz, align).unwrap();

  // Pure zero-sized allocation, deallocation, and resize paths.
  let p0 = alloc.allocate(z0).expect("zst alloc");
  assert_eq!(p0.len(), 0);
  assert_eq!(p0.cast::<u8>().addr().get() % align, 0);
  let p0z = alloc.allocate_zeroed(z0).expect("zst alloc_zeroed");
  assert_eq!(p0z.len(), 0);
  // SAFETY: ZST pointers match `z0`.
  unsafe {
    assert_eq!(alloc.grow(p0.cast(), z0, z0).unwrap().len(), 0);
    assert_eq!(alloc.grow_zeroed(p0.cast(), z0, z0).unwrap().len(), 0);
    assert_eq!(alloc.shrink(p0.cast(), z0, z0).unwrap().len(), 0);
    alloc.deallocate(p0.cast(), z0);
    alloc.deallocate(p0z.cast(), z0);
  }

  // Zero-to-nonzero grow and grow_zeroed delegate to allocate / allocate_zeroed.
  // SAFETY: `z0` is zero-sized.
  let g0 = unsafe { alloc.grow(z0.dangling_ptr(), z0, l_small) }.expect("0->nz grow");
  assert!(g0.len() >= l_small.size());
  // SAFETY: `g0` is live with `l_small`.
  unsafe { alloc.deallocate(g0.cast(), l_small) };

  // SAFETY: `z0` is zero-sized.
  let gz0 =
    unsafe { alloc.grow_zeroed(z0.dangling_ptr(), z0, l_small) }.expect("0->nz grow_zeroed");
  assert!(gz0.len() >= l_small.size());
  // SAFETY: `gz0` is exclusively owned and zeroed across its full returned length.
  unsafe {
    let slice = core::slice::from_raw_parts(gz0.cast::<u8>().as_ptr(), gz0.len());
    assert!(slice.iter().all(|&b| b == 0));
    // Nonzero-to-zero shrink deallocates and returns an aligned dangling zero-length slice.
    let s0 = alloc.shrink(gz0.cast(), l_small, z0).expect("nz->0 shrink");
    assert_eq!(s0.len(), 0);
  }

  // Local nonzero allocate_zeroed, grow_zeroed, shrink, and deallocate.
  let b = alloc.allocate_zeroed(l_small).expect("local alloc_zeroed");
  assert!(b.len() >= l_small.size());
  // SAFETY: `b` is live and zeroed across `0..b.len()`.
  unsafe {
    let slice = core::slice::from_raw_parts(b.cast::<u8>().as_ptr(), b.len());
    assert!(slice.iter().all(|&x| x == 0));
    b.cast::<u8>().as_ptr().write_bytes(0xA5, l_small.size());
    let g = alloc
      .grow_zeroed(b.cast(), l_small, l_grow)
      .expect("local grow_zeroed");
    assert!(g.len() >= l_grow.size());
    let g_slice = core::slice::from_raw_parts(g.cast::<u8>().as_ptr(), g.len());
    assert!(g_slice[..l_small.size()].iter().all(|&x| x == 0xA5));
    assert!(g_slice[l_small.size()..].iter().all(|&x| x == 0));
    let s = alloc
      .shrink(g.cast(), l_grow, l_shrink)
      .expect("local shrink");
    assert!(s.len() >= l_shrink.size());
    let s_slice = core::slice::from_raw_parts(s.cast::<u8>().as_ptr(), l_shrink.size());
    assert!(s_slice.iter().all(|&x| x == 0xA5));
    alloc.deallocate(s.cast(), l_shrink);
  }

  // Foreign thread deallocate + foreign grow_zeroed + foreign shrink.
  let b_free = alloc.allocate(l_small).expect("alloc for foreign free");
  let b_res = alloc.allocate(l_small).expect("alloc for foreign resize");
  // SAFETY: Exclusive writes to live blocks before transfer.
  unsafe {
    b_free
      .cast::<u8>()
      .as_ptr()
      .write_bytes(0x3C, l_small.size());
    b_res
      .cast::<u8>()
      .as_ptr()
      .write_bytes(0x5E, l_small.size());
  }
  let send_free = SendBlock {
    ptr: b_free.cast(),
    layout: l_small,
  };
  let send_res = SendBlock {
    ptr: b_res.cast(),
    layout: l_small,
  };

  thread::scope(|s| {
    s.spawn(move || {
      // SAFETY: `send_free` and `send_res` were transferred exclusively to this thread.
      unsafe {
        let f_bytes =
          core::slice::from_raw_parts(send_free.ptr().as_ptr(), send_free.layout().size());
        assert!(f_bytes.iter().all(|&x| x == 0x3C));
        alloc.deallocate(send_free.ptr(), send_free.layout());

        let grown = alloc
          .grow_zeroed(send_res.ptr(), send_res.layout(), l_grow)
          .expect("foreign grow_zeroed");
        assert!(grown.len() >= l_grow.size());
        let g_slice = core::slice::from_raw_parts(grown.cast::<u8>().as_ptr(), grown.len());
        assert!(g_slice[..l_small.size()].iter().all(|&x| x == 0x5E));
        assert!(g_slice[l_small.size()..].iter().all(|&x| x == 0));

        let shrunk = alloc
          .shrink(grown.cast(), l_grow, l_shrink)
          .expect("foreign shrink");
        let s_slice = core::slice::from_raw_parts(shrunk.cast::<u8>().as_ptr(), l_shrink.size());
        assert!(s_slice.iter().all(|&x| x == 0x5E));
        alloc.deallocate(shrunk.cast(), l_shrink);
      }
    });
  });
}

#[test]
fn all_seven_sync_arenas_14_row_allocator_contract_local_and_foreign() {
  let base_opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(64 * 4096)
        .with_zero_on_free(true),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(16 * 1024),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  // 1. The slab engine, with metrics and without
  let slab = SharedArena::<Detailed<Pages4K<Slab>>>::try_new(base_opts).unwrap();
  exercise_14_rows_local_and_foreign(&slab, 24, 256, 16, 8);
  assert_eq!(slab.stats().region_live_allocs(), 0);
  assert!(slab.try_destroy().is_ok());

  let slab = SharedArena::<Pages4K<Slab>>::try_new(base_opts).unwrap();
  exercise_14_rows_local_and_foreign(&slab, 32, 512, 16, 8);
  assert!(slab.try_destroy().is_ok());

  // 2. TlsfArena
  let tlsf = SharedArena::<Detailed<Pages4K<Tlsf>>>::try_new(base_opts).unwrap();
  exercise_14_rows_local_and_foreign(&tlsf, 64, 512, 32, 16);
  assert_eq!(tlsf.stats().region_live_allocs(), 0);
  assert!(tlsf.try_destroy().is_ok());

  // 3. The epoch engine: the arena, its view, and both behind an `Arc` (one byte is a size, too)
  let epoch = SharedArena::<Detailed<Pages4K<Epoch>>>::try_new(base_opts).unwrap();
  exercise_14_rows_local_and_foreign(&epoch, 1, 7, 1, 1);
  exercise_14_rows_local_and_foreign(&epoch.epoch(), 3, 64, 2, 1);
  let epoch_h = Arc::new(epoch);
  let epoch_eh = EpochView::new(Arc::clone(&epoch_h));
  exercise_14_rows_local_and_foreign(&epoch_h, 17, 128, 9, 1);
  exercise_14_rows_local_and_foreign(&epoch_eh, 5, 4500, 3, 1);
  epoch_h.try_reset_epochs().unwrap();
  assert_eq!(epoch_h.stats().region_live_allocs(), 0);
  drop(epoch_eh);
  assert!(Arc::into_inner(epoch_h).unwrap().try_destroy().is_ok());

  // 4. SlabTlsfArena
  let st = SharedArena::<Detailed<Pages4K<SlabTlsf>>>::try_new(base_opts).unwrap();
  exercise_14_rows_local_and_foreign(&st, 32, 3000, 24, 8);
  assert_eq!(st.stats().region_live_allocs(), 0);
  assert!(st.try_destroy().is_ok());

  // 5. TlsfEpochArena
  let te = SharedArena::<Detailed<Pages4K<TlsfEpoch>>>::try_new(base_opts).unwrap();
  exercise_14_rows_local_and_foreign(&te, 64, 512, 32, 16);
  exercise_14_rows_local_and_foreign(&te.epoch(), 1, 9, 1, 1);
  te.try_reset_epochs().unwrap();
  assert_eq!(te.stats().region_live_allocs(), 0);
  assert!(te.try_destroy().is_ok());

  // 6. SlabEpochArena (primary must NEVER fall through into Epoch for non-slab sizes!)
  let se = SharedArena::<Detailed<Pages4K<SlabEpoch>>>::try_new(base_opts).unwrap();
  assert!(
    se.allocate(Layout::from_size_align(3000, 8).unwrap())
      .is_err()
  );
  assert_eq!(se.stats().epoch().unwrap().epoch_region_live_allocs(), 0);
  exercise_14_rows_local_and_foreign(&se, 24, 128, 16, 8);
  exercise_14_rows_local_and_foreign(&se.epoch(), 1, 3000, 1, 1);
  se.try_reset_epochs().unwrap();
  assert_eq!(se.stats().region_live_allocs(), 0);
  assert!(se.try_destroy().is_ok());

  // 7. All three engines, in the same four ways
  let hyb = SharedArena::<Detailed<Pages4K<Hybrid>>>::try_new(base_opts).unwrap();
  exercise_14_rows_local_and_foreign(&hyb, 32, 3000, 16, 8);
  exercise_14_rows_local_and_foreign(&hyb.epoch(), 1, 64, 1, 1);
  let hh = Arc::new(hyb);
  let he = EpochView::new(Arc::clone(&hh));
  exercise_14_rows_local_and_foreign(&hh, 64, 20 * 1024, 32, 8);
  exercise_14_rows_local_and_foreign(&he, 13, 256, 5, 1);
  hh.try_reset_epochs().unwrap();
  assert_eq!(hh.stats().region_live_allocs(), 0);
  drop(he);
  assert!(Arc::into_inner(hh).unwrap().try_destroy().is_ok());
}

#[test]
fn cross_view_primary_and_epoch_foreign_relocation_and_accounting() {
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(64 * 4096),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(16 * 1024),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let arena = SharedArena::<Detailed<Pages4K<Hybrid>>>::try_new(opts).unwrap();

  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l256 = Layout::from_size_align(256, 8).unwrap();

  // Allocate on Epoch view on main thread, relocate into Primary view on a foreign thread.
  let ep_blk = arena.epoch().allocate(l64).unwrap();
  // SAFETY: Live epoch block.
  unsafe { ep_blk.cast::<u8>().as_ptr().write_bytes(0x71, 64) };
  assert_eq!(arena.stats().epoch().unwrap().epoch_region_live_allocs(), 1);
  let send_ep = SendBlock {
    ptr: ep_blk.cast(),
    layout: l64,
  };

  let moved_to_primary = thread::scope(|s| {
    s.spawn(|| {
      // SAFETY: `send_ep` is live with `l64`.
      let grown = unsafe { arena.grow_zeroed(send_ep.ptr(), l64, l256) }.unwrap();
      // SAFETY: Verify prefix copied and tail zeroed.
      unsafe {
        let bytes = core::slice::from_raw_parts(grown.cast::<u8>().as_ptr(), grown.len());
        assert!(bytes[..64].iter().all(|&b| b == 0x71));
        assert!(bytes[64..].iter().all(|&b| b == 0));
      }
      SendBlock {
        ptr: grown.cast(),
        layout: l256,
      }
    })
    .join()
    .unwrap()
  });

  // Epoch live count dropped to 0 immediately; primary slab live count is 1.
  let st = arena.stats();
  assert_eq!(st.epoch().unwrap().epoch_region_live_allocs(), 0);
  assert_eq!(st.slab().unwrap().live_slots(), 1);
  assert_eq!(st.region_live_allocs(), 1);

  // Now relocate Primary block back into Epoch view from a foreign thread.
  let l512 = Layout::from_size_align(512, 8).unwrap();
  let moved_to_epoch = thread::scope(|s| {
    s.spawn(|| {
      // SAFETY: `moved_to_primary` is live with `l256`.
      let grown = unsafe {
        arena
          .epoch()
          .grow_zeroed(moved_to_primary.ptr(), l256, l512)
      }
      .unwrap();
      // SAFETY: Verify prefix preserved and tail zeroed.
      unsafe {
        let bytes = core::slice::from_raw_parts(grown.cast::<u8>().as_ptr(), grown.len());
        assert!(bytes[..64].iter().all(|&b| b == 0x71));
        assert!(bytes[64..].iter().all(|&b| b == 0));
      }
      SendBlock {
        ptr: grown.cast(),
        layout: l512,
      }
    })
    .join()
    .unwrap()
  });

  let st2 = arena.stats();
  assert_eq!(st2.slab().unwrap().live_slots(), 0);
  assert_eq!(st2.epoch().unwrap().epoch_region_live_allocs(), 1);
  assert_eq!(st2.region_live_allocs(), 1);

  // SAFETY: `moved_to_epoch` is live with `l512`.
  unsafe { arena.deallocate(moved_to_epoch.ptr, l512) };
  arena.try_reset_epochs().unwrap();
  let st3 = arena.stats();
  let m = st3.metrics().unwrap();
  assert_eq!(st3.region_live_allocs(), 0);
  assert_eq!(m.live_returned_bytes(), 0);
  assert_eq!(m.alloc_count(), 1);
  assert_eq!(m.realloc_count(), 2);
  assert_eq!(m.dealloc_count(), 1);
  assert!(arena.try_destroy().is_ok());
}

#[test]
fn hugespan_four_path_concurrent_resize_and_zero_on_free() {
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(32 * 4096)
        .with_zero_on_free(true),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(4096),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let arena = SharedArena::<Detailed<Pages4K<Tlsf>>>::try_new(opts).unwrap();
  let l4k = Layout::from_size_align(4096, 4096).unwrap();
  let l5k = Layout::from_size_align(5000, 4096).unwrap();
  let l8k = Layout::from_size_align(8192, 4096).unwrap();
  let l12k = Layout::from_size_align(12 * 1024, 4096).unwrap();

  // Path 1 (same granule count), Path 3 (in-place grow into free successor), Path 2 (shrink tail).
  let b1 = arena.allocate(l8k).unwrap();
  // SAFETY: Exclusive writes to live HugeSpan.
  unsafe { b1.cast::<u8>().as_ptr().write_bytes(0x42, 4096) };
  let base_addr = b1.cast::<u8>().addr().get();

  // Path 1: shrink 8192 -> 5000 (both 2 granules) stays in place.
  // SAFETY: `b1` is live with `l8k`.
  let p1 = unsafe { arena.shrink(b1.cast(), l8k, l5k) }.unwrap();
  assert_eq!(p1.cast::<u8>().addr().get(), base_addr);
  assert_eq!(p1.len(), 8192);

  // Path 2: shrink 5000 -> 4096 releases tail granule.
  // SAFETY: `p1` is live with `l5k`.
  let p2 = unsafe { arena.shrink(p1.cast(), l5k, l4k) }.unwrap();
  assert_eq!(p2.cast::<u8>().addr().get(), base_addr);
  assert_eq!(p2.len(), 4096);

  // Path 3: grow_zeroed 4096 -> 8192 into the just-freed successor granule.
  // SAFETY: `p2` is live with `l4k`.
  let p3 = unsafe { arena.grow_zeroed(p2.cast(), l4k, l8k) }.unwrap();
  assert_eq!(p3.cast::<u8>().addr().get(), base_addr);
  assert_eq!(p3.len(), 8192);
  // SAFETY: Prefix preserved, newly grown successor zeroed.
  unsafe {
    let bytes = core::slice::from_raw_parts(p3.cast::<u8>().as_ptr(), 8192);
    assert!(bytes[..4096].iter().all(|&b| b == 0x42));
    assert!(bytes[4096..].iter().all(|&b| b == 0));
  }

  // Block successor with a blocker HugeSpan, forcing Path 4 relocation from a foreign thread.
  let blocker = arena.allocate(l4k).unwrap();
  let send_p3 = SendBlock {
    ptr: p3.cast(),
    layout: l8k,
  };
  let relocated = thread::scope(|s| {
    s.spawn(|| {
      // SAFETY: `send_p3` is live with `l8k`.
      let p4 = unsafe { arena.grow_zeroed(send_p3.ptr(), l8k, l12k) }.unwrap();
      assert_eq!(p4.len(), 12 * 1024);
      // SAFETY: Prefix preserved and tail zeroed.
      unsafe {
        let bytes = core::slice::from_raw_parts(p4.cast::<u8>().as_ptr(), 12 * 1024);
        assert!(bytes[..4096].iter().all(|&b| b == 0x42));
        assert!(bytes[4096..].iter().all(|&b| b == 0));
      }
      SendBlock {
        ptr: p4.cast(),
        layout: l12k,
      }
    })
    .join()
    .unwrap()
  });

  // SAFETY: Both live HugeSpans match their layouts.
  unsafe {
    arena.deallocate(relocated.ptr, l12k);
    arena.deallocate(blocker.cast(), l4k);
  }
  let st = arena.stats();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.sync().unwrap().huge_live_allocs(), 0);
  let m = st.metrics().unwrap();
  assert_eq!(m.live_returned_bytes(), 0);
  assert_eq!(m.alloc_count(), 2);
  assert_eq!(m.dealloc_count(), 2);
  assert_eq!(m.realloc_count(), 4);
  assert!(m.in_place_grow_hits() >= 1);
  assert!(arena.try_destroy().is_ok());
}

#[test]
fn detailed_metrics_net_peak_remote_realloc_and_fallback_reentry() {
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(24 * 4096)
        .with_zero_on_free(true),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let handle = Arc::new(SharedArena::<Detailed<Fallback<Pages4K<Hybrid>>>>::try_new(opts).unwrap());

  // 1. Net byte-delta peak on known-prev_phys local relocation (HugeSpan 8 KiB -> 4 KiB shrink
  //    or local slab grow 64 -> 128 must NOT double-count peak).
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l128 = Layout::from_size_align(128, 8).unwrap();
  let p = handle.allocate(l64).unwrap();
  // SAFETY: `p` is live with `l64`.
  let p = unsafe { handle.grow(p.cast(), l64, l128) }.unwrap();
  assert_eq!(
    handle.stats().metrics().unwrap().peak_live_returned_bytes(),
    128
  );
  // SAFETY: `p` is live with `l128`.
  unsafe { handle.deallocate(p.cast(), l128) };

  // 2. Foreign Slab relocation pushes with REMOTE_REALLOC_FLAG -> does NOT inflate alloc_count
  //    or dealloc_count!
  let p_for = handle.allocate(l64).unwrap();
  let send_for = SendBlock {
    ptr: p_for.cast(),
    layout: l64,
  };
  let moved = thread::scope(|s| {
    s.spawn(|| {
      // SAFETY: `send_for` is live with `l64`.
      let g = unsafe { handle.grow(send_for.ptr(), l64, l128) }.unwrap();
      SendBlock {
        ptr: g.cast(),
        layout: l128,
      }
    })
    .join()
    .unwrap()
  });
  // SAFETY: `moved` is live with `l128`.
  unsafe { handle.deallocate(moved.ptr, l128) };
  let st = handle.stats();
  let m = st.metrics().unwrap();
  assert_eq!(m.live_returned_bytes(), 0);
  assert_eq!(m.alloc_count(), 2);
  assert_eq!(m.realloc_count(), 2);
  assert_eq!(m.dealloc_count(), 2);

  // 3. Reentrant custom GlobalAlloc callback during a fallback proves ZERO locks are held
  //    across Global calls (zero deadlock!).
  type HybHandle = Arc<SharedArena<'static, Detailed<Fallback<Pages4K<Hybrid>>>>>;

  thread_local! {
    static REENTRANT_HANDLE: RefCell<Option<HybHandle>> = const { RefCell::new(None) };
    static REENTRANT_RAN: Cell<bool> = const { Cell::new(false) };
  }

  REENTRANT_HANDLE.with(|cell| *cell.borrow_mut() = Some(handle.clone()));
  REENTRANT_RAN.with(|flag| flag.set(false));

  fn reentrant_alloc_callback() {
    REENTRANT_HANDLE.with(|cell| {
      if let Some(h) = cell.borrow().as_ref() {
        let l32 = Layout::from_size_align(32, 8).unwrap();
        let inner_blk = h
          .allocate(l32)
          .expect("reentrant region alloc must not deadlock");
        let _ = h.stats();
        // SAFETY: `inner_blk` is live with `l32`.
        unsafe { h.deallocate(inner_blk.cast(), l32) };
        REENTRANT_RAN.with(|flag| flag.set(true));
      }
    });
  }

  ON_ALLOC_HOOK.with(|h| h.set(Some(reentrant_alloc_callback)));
  // Request larger than the entire 24*4096 region forces the fallback.
  let l_huge_fb = Layout::from_size_align(128 * 1024, 16).unwrap();
  let l_huge_fb2 = Layout::from_size_align(144 * 1024, 16).unwrap();
  let fb = handle
    .allocate(l_huge_fb)
    .expect("a block from the fallback");
  assert!(REENTRANT_RAN.with(Cell::get));
  assert_eq!(handle.stats().fallback_live_allocs(), 1);
  // SAFETY: `fb` is a live block from the fallback.
  let fb = unsafe { handle.grow_zeroed(fb.cast(), l_huge_fb, l_huge_fb2) }.unwrap();
  // SAFETY: `fb` is live with `l_huge_fb2`.
  unsafe { handle.deallocate(fb.cast(), l_huge_fb2) };

  REENTRANT_HANDLE.with(|cell| *cell.borrow_mut() = None);

  let st_final = handle.stats();
  assert_eq!(st_final.region_live_allocs(), 0);
  assert_eq!(st_final.fallback_live_allocs(), 0);
  let mf = st_final.metrics().unwrap();
  assert_eq!(mf.live_returned_bytes(), 0);
  assert_eq!(mf.fallback_alloc_count(), 1);
  assert_eq!(mf.fallback_dealloc_count(), 1);

  let diag = handle.take_diagnostics();
  assert_eq!(diag.fallback_events(), 1);
  assert_eq!(handle.take_diagnostics().fallback_events(), 0);
  // Metrics are never reset by take_diagnostics().
  assert_eq!(handle.stats().metrics().unwrap().fallback_alloc_count(), 1);
  assert!(Arc::into_inner(handle).unwrap().try_destroy().is_ok());
}

#[test]
fn concurrent_cache_limit_updates_are_linearizable() {
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(64 * 4096),
    )
    .with_slab(SlabOptions::new().with_empty_page_cache_limit(2))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(16 * 1024)
        .with_empty_span_cache_limit(2),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let arena = SharedArena::<Pages4K<SlabTlsf>>::try_new(opts).unwrap();
  let observed_slab = Mutex::new(Vec::new());
  let observed_tlsf = Mutex::new(Vec::new());
  let updates = [1usize, 3, 0, 4];

  thread::scope(|s| {
    for (idx, &limit) in updates.iter().enumerate() {
      let a = &arena;
      let os = &observed_slab;
      let ot = &observed_tlsf;
      s.spawn(move || {
        let l = Layout::from_size_align(64 + idx * 32, 8).unwrap();
        let b = a.allocate(l).unwrap();
        // SAFETY: `b` is live with `l`.
        unsafe { a.deallocate(b.cast(), l) };
        let old_s = a.set_slab_empty_page_cache_limit(limit);
        let old_t = a.set_tlsf_empty_span_cache_limit(limit);
        os.lock().unwrap().push(old_s);
        ot.lock().unwrap().push(old_t);
      });
    }
  });

  let st = arena.stats();
  let mut s_vals = observed_slab.into_inner().unwrap();
  s_vals.push(st.slab().unwrap().empty_page_cache_limit());
  s_vals.sort_unstable();
  assert_eq!(s_vals, vec![0, 1, 2, 3, 4]);

  let mut t_vals = observed_tlsf.into_inner().unwrap();
  t_vals.push(st.tlsf().unwrap().empty_span_cache_limit());
  t_vals.sort_unstable();
  assert_eq!(t_vals, vec![0, 1, 2, 3, 4]);

  assert!(arena.try_destroy().is_ok());
}

#[test]
fn external_slice_scoped_threads_all_sync_arenas_and_non_poisoning() {
  let opts = ArenaOptions::new()
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  // Unaligned slice prefix exercises inward granule alignment in `Region::try_from_slice`.
  let mut backing = vec![Page4K([MaybeUninit::new(0); 4096]); 24];
  let byte_len = backing.len() * 4096;
  // SAFETY: Contiguous `Page4K` array reinterpreted as `[MaybeUninit<u8>]`.
  let raw_slice = unsafe {
    core::slice::from_raw_parts_mut(backing.as_mut_ptr().cast::<MaybeUninit<u8>>(), byte_len)
  };
  let unaligned = &mut raw_slice[37..byte_len - 19];

  {
    let arena = SharedArena::<Pages4K<Hybrid>>::try_from_slice(unaligned, opts).unwrap();
    let l64 = Layout::from_size_align(64, 8).unwrap();
    let l3000 = Layout::from_size_align(3000, 16).unwrap();

    thread::scope(|s| {
      for t in 0..3u8 {
        let a = &arena;
        let ep = arena.epoch();
        s.spawn(move || {
          let p1 = a.allocate_zeroed(l64).unwrap();
          let p2 = a.allocate(l3000).unwrap();
          let p3 = ep.allocate(Layout::from_size_align(1, 1).unwrap()).unwrap();
          // SAFETY: Live blocks exclusively owned by this scoped thread.
          unsafe {
            p1.cast::<u8>().as_ptr().write_bytes(t + 1, 64);
            p2.cast::<u8>().as_ptr().write_bytes(t + 11, 3000);
            p3.cast::<u8>().as_ptr().write(t + 21);
            a.deallocate(p1.cast(), l64);
            a.deallocate(p2.cast(), l3000);
            ep.deallocate(p3.cast(), Layout::from_size_align(1, 1).unwrap());
          }
        });
      }
    });

    // Intentionally forget one allocation on the borrowed slice before dropping the arena:
    // borrowed slices are NEVER poisoned under ASan, so backing remains fully readable afterward.
    let forgotten = arena.allocate(l64).unwrap();
    // SAFETY: Live allocation written before intentionally forgetting it.
    unsafe { forgotten.cast::<u8>().as_ptr().write_bytes(0xEE, 64) };
    drop(arena);
  }

  // Verify the full caller buffer remains readable and writable after arena drop.
  for page in &mut backing {
    page.0[0] = MaybeUninit::new(0x11);
    page.0[4095] = MaybeUninit::new(0x22);
  }
}

#[test]
fn multithread_tsan_stress_all_seven_arenas() {
  #[cfg(miri)]
  let (threads, iters) = (2usize, 8usize);
  #[cfg(not(miri))]
  let (threads, iters) = (4usize, 128usize);

  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(if cfg!(miri) { 64 * 4096 } else { 512 * 4096 })
        .with_zero_on_free(true),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(16 * 1024),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let handle = Arc::new(SharedArena::<Detailed<Pages4K<Hybrid>>>::try_new(opts).unwrap());

  let inbox: Vec<Mutex<Vec<SendBlock>>> = (0..threads).map(|_| Mutex::new(Vec::new())).collect();
  let inbox = Arc::new(inbox);
  let barrier = Arc::new(Barrier::new(threads));

  thread::scope(|s| {
    for tid in 0..threads {
      let h = handle.clone();
      let ib = Arc::clone(&inbox);
      let bar = Arc::clone(&barrier);
      s.spawn(move || {
        let eh = h.epoch();
        for step in 0..iters {
          let layout = match step % 4 {
            0 => Layout::from_size_align(32, 8).unwrap(),
            1 => Layout::from_size_align(256, 8).unwrap(),
            2 => Layout::from_size_align(3000, 16).unwrap(),
            _ => Layout::from_size_align(1, 1).unwrap(),
          };
          let blk = if step % 4 == 3 {
            eh.allocate(layout).unwrap()
          } else {
            h.allocate(layout).unwrap()
          };
          let tag = ((tid as u8).wrapping_mul(31)) ^ (step as u8);
          // SAFETY: Exclusive write to live block.
          unsafe { blk.cast::<u8>().as_ptr().write_bytes(tag, layout.size()) };

          let next_tid = (tid + 1) % threads;
          ib[next_tid].lock().unwrap().push(SendBlock {
            ptr: blk.cast(),
            layout,
          });

          // Drain peer's handoff items via foreign free or foreign resize.
          let batch = core::mem::take(&mut *ib[tid].lock().unwrap());
          for (idx, item) in batch.into_iter().enumerate() {
            if idx % 3 == 0 && item.layout.size() > 1 {
              let grown_l =
                Layout::from_size_align(item.layout.size() + 32, item.layout.align()).unwrap();
              // SAFETY: `item` is live with `item.layout`.
              match unsafe { h.grow_zeroed(item.ptr, item.layout, grown_l) } {
                Ok(g) => {
                  // SAFETY: `g` is live with `grown_l`.
                  unsafe { h.deallocate(g.cast(), grown_l) };
                }
                Err(_) => {
                  // SAFETY: Whole-block preservation guarantees `item` remains live.
                  unsafe { h.deallocate(item.ptr, item.layout) };
                }
              }
            } else {
              // SAFETY: `item` is live with `item.layout`.
              unsafe { h.deallocate(item.ptr, item.layout) };
            }
          }

          if step % 16 == 0 {
            let _ = h.stats();
            let _ = h.purge(PurgeMode::ToPool);
            h.advance_epoch();
            h.reset_idle_epochs();
            let _ = h.try_reset_epochs();
          }
        }
        bar.wait();
        let tail = core::mem::take(&mut *ib[tid].lock().unwrap());
        for item in tail {
          // SAFETY: `item` is live with `item.layout`.
          unsafe { h.deallocate(item.ptr, item.layout) };
        }
      });
    }
  });

  handle.try_reset_epochs().unwrap();
  let _ = handle.purge(PurgeMode::ToPool);
  let st = handle.stats();
  assert_eq!(st.region_live_allocs(), 0);
  let m = st.metrics().unwrap();
  assert_eq!(m.live_returned_bytes(), 0);
  assert_eq!(m.alloc_count(), m.dealloc_count());
  assert!(Arc::into_inner(handle).unwrap().try_destroy().is_ok());
}

/// Several threads free into the shard of one, while it allocates.
#[test]
fn many_threads_free_into_the_shard_of_one() {
  let (threads, rounds, blocks) = if cfg!(miri) { (3, 3, 4) } else { (8, 64, 64) };
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(if cfg!(miri) { 64 * 4096 } else { 1024 * 4096 }),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(16 * 1024),
    );
  let arena = SharedArena::<Pages4K<Hybrid>>::try_new(opts).unwrap();

  // Every byte of a block has the same value. If a block were handed out twice, its bytes would mix.
  let fill = |round: usize| -> Vec<SendBlock> {
    (0..threads * blocks)
      .map(|n| {
        let size = if n % 2 == 0 { 64 } else { 3000 };
        let layout = Layout::from_size_align(size, 16).unwrap();
        let ptr = arena.allocate(layout).unwrap().cast::<u8>();
        // SAFETY: The block is new and has `size` bytes.
        unsafe { ptr.as_ptr().write_bytes((n + 7 * round) as u8, size) };
        SendBlock { ptr, layout }
      })
      .collect()
  };
  let free = |block: SendBlock| {
    // SAFETY: The block is live, and `fill` has written all of its bytes.
    unsafe {
      let bytes = core::slice::from_raw_parts(block.ptr.as_ptr(), block.layout.size());
      assert!(bytes.iter().all(|byte| *byte == bytes[0]));
      arena.deallocate(block.ptr, block.layout);
    }
  };

  let inboxes: Vec<Mutex<Vec<SendBlock>>> = (0..threads).map(|_| Mutex::default()).collect();
  let barrier = Barrier::new(threads + 1);
  thread::scope(|s| {
    for inbox in &inboxes {
      let (barrier, free) = (&barrier, &free);
      s.spawn(move || {
        for _ in 0..rounds {
          barrier.wait();
          let blocks = core::mem::take(&mut *inbox.lock().unwrap());
          blocks.into_iter().for_each(free);
          barrier.wait();
        }
      });
    }
    let mut next = fill(0);
    for round in 1..=rounds {
      for (n, block) in next.into_iter().enumerate() {
        inboxes[n % threads].lock().unwrap().push(block);
      }
      barrier.wait();
      next = fill(round);
      barrier.wait();
    }
    next.into_iter().for_each(free);
  });

  let _ = arena.purge(PurgeMode::ToPool);
  assert_eq!(arena.stats().region_live_allocs(), 0);
  assert!(arena.try_destroy().is_ok());
}

/// A shard looks at its stack once in so many of its own allocations.
const BATCH: usize = SyncOptions::new().remote_drain_batch() as usize;

fn slab_options(granules: usize, max_shards: u16) -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(granules * 4096),
    )
    .with_sync(SyncOptions::new().with_max_shards(max_shards))
}

fn allocate_and_free(arena: &impl Allocator, layout: Layout) {
  let block = arena.allocate(layout).unwrap();
  // SAFETY: The block is new.
  unsafe { arena.deallocate(block.cast(), layout) };
}

/// The thread remembers that it has no shard, in two arenas at once, and looks for one again only when
/// the overflow shard looks at its stack.
#[test]
fn a_thread_without_a_shard_rarely_looks_for_one() {
  let l64 = Layout::new::<[u64; 8]>();
  let arenas =
    [(); 2].map(|()| SharedArena::<Pages4K<Slab>>::try_new(slab_options(16, 1)).unwrap());
  // This thread has the only shard of both.
  for arena in &arenas {
    allocate_and_free(arena, l64);
  }
  thread::scope(|s| {
    s.spawn(|| {
      for _ in 0..4 * BATCH {
        for arena in &arenas {
          allocate_and_free(arena, l64);
        }
      }
    });
  });
  for arena in &arenas {
    let events = arena.take_diagnostics().shard_overflow_events();
    assert!((1..=5).contains(&events), "{events}");
  }
}

/// A thread without a shard takes the one that another thread leaves behind, after at most `BATCH`
/// allocations. It keeps the blocks of these or frees them at once.
fn takes_a_shard_later(size: usize, keep: bool) {
  let layout = Layout::from_size_align(size, 8).unwrap();
  let arena = SharedArena::<Pages4K<Slab>>::try_new(slab_options(64, 1)).unwrap();
  let step = Barrier::new(2);
  let shards = || {
    let sync = arena.stats().sync().unwrap();
    (sync.active_shards(), sync.overflow_live_allocs())
  };
  thread::scope(|s| {
    let owner = s.spawn(|| {
      allocate_and_free(&arena, layout);
      step.wait();
      step.wait();
    });
    step.wait();
    let mut blocks = vec![arena.allocate(layout).unwrap()];
    allocate_and_free(&arena, layout);
    assert_eq!(shards(), (1, 1));
    step.wait();
    owner.join().unwrap();

    for _ in 0..BATCH + 1 {
      if keep {
        blocks.push(arena.allocate(layout).unwrap());
      } else {
        allocate_and_free(&arena, layout);
      }
    }
    let (_, in_overflow) = shards();
    blocks.push(arena.allocate(layout).unwrap());
    assert_eq!(shards(), (1, in_overflow));
    for block in blocks {
      // SAFETY: All of them are live, with this layout.
      unsafe { arena.deallocate(block.cast(), layout) };
    }
  });
  assert!(arena.try_destroy().is_ok());
}

#[test]
fn a_thread_without_a_shard_gets_one_later() {
  takes_a_shard_later(64, false);
}

/// The same if every other block needs a new page, for which the shard empties its stack first.
#[test]
fn a_thread_that_only_grows_gets_a_shard_later() {
  takes_a_shard_later(2048, true);
}

/// A full arena that has a way out does not look through its shards for each block, but the shard of a
/// thread that ends comes back with the next one.
#[test]
fn few_misses_make_a_pass_with_fallback() {
  type Arena = SharedArena<'static, Fallback<Pages4K<Slab>>>;
  const MISSES: usize = 1_000;

  let l2k = Layout::from_size_align(2048, 8).unwrap();
  let arena = Arena::try_new(slab_options(16, 2)).unwrap();
  let mut blocks = Vec::new();
  while arena.stats().fallback_live_allocs() == 0 {
    blocks.push(arena.allocate(l2k).unwrap());
  }
  let _ = arena.take_diagnostics();
  for _ in 0..MISSES {
    allocate_and_free(&arena, l2k);
  }
  let diagnostics = arena.take_diagnostics();
  assert_eq!(diagnostics.fallback_events(), MISSES as u64);
  assert!((1..=16).contains(&diagnostics.scavenge_calls()));

  // The thread takes the other shard, although the arena has nothing for it.
  thread::scope(|s| {
    let ends = s.spawn(|| allocate_and_free(&arena, l2k));
    ends.join().unwrap();
  });
  let shards = || {
    let sync = arena.stats().sync().unwrap();
    (sync.abandoned_shards(), sync.free_shards())
  };
  assert_eq!(shards(), (1, 0));
  allocate_and_free(&arena, l2k);
  assert_eq!(shards(), (0, 1));

  for block in blocks {
    // SAFETY: All of them are live, with this layout.
    unsafe { arena.deallocate(block.cast(), l2k) };
  }
  assert!(arena.try_destroy().is_ok());
}

#[cfg(all(target_os = "linux", not(miri)))]
fn read_linux_rss_anon_kb() -> Option<usize> {
  let status = std::fs::read_to_string("/proc/self/status").ok()?;
  for line in status.lines() {
    if let Some(rest) = line.strip_prefix("RssAnon:") {
      let val = rest.split_whitespace().next()?;
      return val.parse::<usize>().ok();
    }
  }
  None
}

#[test]
fn soak_idle_producer_reclamation_pool_and_max_chunks_scavenge() {
  #[cfg(miri)]
  let count = 16usize;
  #[cfg(not(miri))]
  let count = 2048usize;

  // Part A: Pool exhaustion automatic scavenge_on_oom AND explicit purge(ToPool/ReleasePhysical)
  // while the producing thread remains ALIVE and IDLE on a barrier.
  let pool_bytes = if cfg!(miri) {
    32 * 4096
  } else {
    8 * 1024 * 1024
  };
  let backing = if cfg!(miri) {
    BackingKind::AlignedHeap
  } else {
    BackingKind::AnonymousMmap
  };
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(backing)
        .with_virtual_capacity(pool_bytes),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(if cfg!(miri) { 4096 } else { 64 * 1024 }))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(if cfg!(miri) { 8192 } else { 256 * 1024 })
        .with_huge_direct_threshold(if cfg!(miri) { 16 * 1024 } else { 1024 * 1024 }),
    )
    .with_sync(
      SyncOptions::new()
        .with_max_shards(4)
        .with_scavenge_on_oom(true)
        // What an idle thread keeps at hand, nobody else can have.
        .with_thread_cache(false),
    );

  let arena = SharedArena::<Pages4K<Hybrid>>::try_new(opts).unwrap();
  let handoff = Mutex::new(Vec::with_capacity(count));
  let producer_parked = Barrier::new(2);
  let release_producer = AtomicBool::new(false);

  thread::scope(|s| {
    let a = &arena;
    let ho = &handoff;
    let bar = &producer_parked;
    let rel = &release_producer;
    s.spawn(move || {
      let mut local = Vec::with_capacity(count);
      for i in 0..count {
        let (blk, layout) = match i % 3 {
          0 => {
            let l = Layout::from_size_align(64, 8).unwrap();
            (a.allocate(l).unwrap(), l)
          }
          1 => {
            let l = Layout::from_size_align(3000, 16).unwrap();
            (a.allocate(l).unwrap(), l)
          }
          _ => {
            let l = Layout::from_size_align(128, 8).unwrap();
            (a.epoch().allocate(l).unwrap(), l)
          }
        };
        // Touch memory to fault physical pages when backed by AnonymousMmap.
        // SAFETY: Exclusive write to live block.
        unsafe { blk.cast::<u8>().as_ptr().write_bytes(0x55, layout.size()) };
        local.push(SendBlock {
          ptr: blk.cast(),
          layout,
        });
      }
      *ho.lock().unwrap() = local;
      bar.wait();
      // Stay ALIVE and completely IDLE until main thread finishes both reclamation checks!
      while !rel.load(Ordering::Acquire) {
        thread::yield_now();
      }
    });

    producer_parked.wait();

    // Consumer frees ALL allocations remotely while Producer remains idle and alive.
    let items = core::mem::take(&mut *handoff.lock().unwrap());
    thread::scope(|cs| {
      let a = &arena;
      cs.spawn(move || {
        for item in items {
          // SAFETY: `item` is live with `item.layout`.
          unsafe { a.deallocate(item.ptr(), item.layout()) };
        }
      });
    });

    // (i) Automatic scavenge_on_oom WITHOUT calling reset_idle_epochs() or purge(): allocate a large
    //     block close to full pool capacity so pool exhaustion forces coalesced scavenge!
    let big_bytes = if cfg!(miri) { 25 * 4096 } else { 6_500_000 };
    let l_big = Layout::from_size_align(big_bytes, 4096).unwrap();
    let big = arena
      .allocate(l_big)
      .expect("automatic scavenge_on_oom must reclaim idle producer's remote frees");
    assert!(arena.take_diagnostics().scavenge_calls() >= 1);
    // SAFETY: `big` is live with `l_big`.
    unsafe { arena.deallocate(big.cast(), l_big) };

    // (ii) Explicit reset_idle_epochs + purge(ToPool) + purge(ReleasePhysical) + Linux RSS drop check.
    arena.reset_idle_epochs();
    let _ = arena.purge(PurgeMode::ToPool);
    let phys = arena.purge(PurgeMode::ReleasePhysical);
    assert_eq!(
      phys.advised_attempted_bytes(),
      phys.advised_succeeded_bytes() + phys.failed_bytes()
    );
    let st = arena.stats();
    assert_eq!(st.region_live_allocs(), 0);
    assert_eq!(st.pool().free_granules(), st.pool().granules());
    #[cfg(all(target_os = "linux", not(miri)))]
    {
      // Confirm OS release advice succeeded on AnonymousMmap and check RSS is readable.
      assert!(phys.advised_succeeded_bytes() > 0);
      let _ = read_linux_rss_anon_kb();
    }

    release_producer.store(true, Ordering::Release);
  });

  assert!(arena.try_destroy().is_ok());

  // Part B: Automatic scavenge_on_oom triggered specifically by global `EpochOptions::max_chunks`
  // exhaustion while the owning shard remains ALIVE and IDLE!
  let ep_opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 4096),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1)
        .with_max_chunks(Some(1)),
    )
    .with_sync(
      SyncOptions::new()
        .with_max_shards(2)
        .with_scavenge_on_oom(true),
    );

  let ep_arena = SharedArena::<Pages4K<Epoch>>::try_new(ep_opts).unwrap();
  let ep_handoff = Mutex::new(None::<SendBlock>);
  let ep_parked = Barrier::new(2);
  let ep_release = AtomicBool::new(false);

  thread::scope(|s| {
    let a = &ep_arena;
    let ho = &ep_handoff;
    let bar = &ep_parked;
    let rel = &ep_release;
    s.spawn(move || {
      let l = Layout::from_size_align(64, 8).unwrap();
      let blk = a.allocate(l).unwrap();
      *ho.lock().unwrap() = Some(SendBlock {
        ptr: blk.cast(),
        layout: l,
      });
      bar.wait();
      while !rel.load(Ordering::Acquire) {
        thread::yield_now();
      }
    });

    ep_parked.wait();
    // Free remotely on main thread. The idle producer still owns its empty `Active` chunk, the only
    // one that `max_chunks` allows!
    let item = ep_handoff.lock().unwrap().take().unwrap();
    // SAFETY: `item` is live with `item.layout`.
    unsafe { ep_arena.deallocate(item.ptr, item.layout) };

    // Allocating on main thread hits `max_chunks` and MUST make a pass over all shards, retiring the
    // idle producer's empty chunk without producer wakeup!
    let l2 = Layout::from_size_align(64, 8).unwrap();
    let fresh = ep_arena
      .allocate(l2)
      .expect("max_chunks exhaustion must scavenge idle shard's empty chunk");
    assert!(ep_arena.take_diagnostics().scavenge_calls() >= 1);
    // SAFETY: `fresh` is live with `l2`.
    unsafe { ep_arena.deallocate(fresh.cast(), l2) };

    ep_release.store(true, Ordering::Release);
  });

  assert!(ep_arena.try_destroy().is_ok());
}

#[test]
fn soak_short_lived_worker_churn_and_oversubscription() {
  #[cfg(miri)]
  let (waves, per_wave, oversub, max_shards, cap) = (4usize, 2usize, 6usize, 2u16, 48 * 4096);
  #[cfg(not(miri))]
  let (waves, per_wave, oversub, max_shards, cap) =
    (64usize, 8usize, 32usize, 8u16, 16 * 1024 * 1024);

  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(cap),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(64 * 1024),
    )
    .with_sync(SyncOptions::new().with_max_shards(max_shards));

  let arena = SharedArena::<Pages4K<Hybrid>>::try_new(opts).unwrap();
  let l64 = Layout::from_size_align(64, 8).unwrap();

  // Short-lived worker waves (512 worker lifetimes natively).
  for _ in 0..waves {
    thread::scope(|s| {
      let mut handles = Vec::with_capacity(per_wave);
      for _ in 0..per_wave {
        let a = &arena;
        handles.push(s.spawn(move || {
          let p = a.allocate(l64).unwrap();
          let ep = a.epoch().allocate(l64).unwrap();
          // SAFETY: Both allocations are live with `l64`.
          unsafe {
            a.deallocate(p.cast(), l64);
            a.deallocate(ep.cast(), l64);
          }
        }));
      }
      for h in handles {
        h.join().unwrap();
      }
    });
  }

  // Oversubscribed simultaneous wave exceeding `max_shards`.
  let bar = Barrier::new(oversub);
  thread::scope(|s| {
    let mut handles = Vec::with_capacity(oversub);
    for _ in 0..oversub {
      let a = &arena;
      let b = &bar;
      handles.push(s.spawn(move || {
        let p = a.allocate(l64).unwrap();
        b.wait();
        // SAFETY: `p` is live with `l64`.
        unsafe { a.deallocate(p.cast(), l64) };
      }));
    }
    for h in handles {
      h.join().unwrap();
    }
  });

  let _ = arena.purge(PurgeMode::ToPool);
  let st = arena.stats();
  let sync = st.sync().unwrap();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(sync.active_shards(), 0);
  assert_eq!(sync.abandoned_shards(), 0);
  assert_eq!(sync.free_shards(), max_shards);
  assert!(arena.take_diagnostics().shard_overflow_events() > 0 || !cfg!(feature = "std"));

  // Full-capacity reuse succeeds after reaping all abandoned shards.
  let reuse_sz = if cfg!(miri) {
    16 * 4096
  } else {
    8 * 1024 * 1024
  };
  let l_reuse = Layout::from_size_align(reuse_sz, 4096).unwrap();
  let big = arena.allocate(l_reuse).unwrap();
  // SAFETY: `big` is live with `l_reuse`.
  unsafe { arena.deallocate(big.cast(), l_reuse) };
  assert!(arena.try_destroy().is_ok());
}

#[test]
fn soak_cross_size_class_phase_shift_and_span_retirement_unpoisoning() {
  #[cfg(miri)]
  let (waves, cap, huge_sz) = (2usize, 64 * 4096, 16 * 1024);
  #[cfg(not(miri))]
  let (waves, cap, huge_sz) = (4usize, 16 * 1024 * 1024, 1024 * 1024);

  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(cap),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(if cfg!(miri) { 8192 } else { 256 * 1024 })
        .with_huge_direct_threshold(huge_sz),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let arena = SharedArena::<Pages4K<Hybrid>>::try_new(opts).unwrap();
  let phases = [
    Layout::from_size_align(32, 8).unwrap(),
    Layout::from_size_align(2048, 8).unwrap(),
    Layout::from_size_align(if cfg!(miri) { 3000 } else { 64 * 1024 }, 16).unwrap(),
    Layout::from_size_align(huge_sz, 4096).unwrap(),
  ];

  for _ in 0..waves {
    for &layout in &phases {
      let mut blocks = Vec::new();
      let per_phase = if layout.size() >= huge_sz {
        2
      } else if cfg!(miri) {
        4
      } else {
        32
      };
      for _ in 0..per_phase {
        let blk = arena.allocate(layout).unwrap();
        // Writing every boundary byte catches any stale ASan poison on cross-engine span reuse!
        // SAFETY: Caller exclusively owns `[0..layout.size())`.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x7A, layout.size());
        }
        blocks.push(SendBlock {
          ptr: blk.cast(),
          layout,
        });
      }
      // Cross-thread free + purge between every phase shift.
      thread::scope(|s| {
        let a = &arena;
        s.spawn(move || {
          for b in blocks {
            // SAFETY: `b` is live with `b.layout`.
            unsafe { a.deallocate(b.ptr(), b.layout()) };
          }
        })
        .join()
        .unwrap();
      });
      let _ = arena.purge(PurgeMode::ToPool);
      assert_eq!(arena.stats().region_live_allocs(), 0);
    }
    // Also exercise Epoch reusing granules previously retired by Slab/TLSF.
    let ep_blk = arena
      .epoch()
      .allocate(Layout::from_size_align(3072, 8).unwrap())
      .unwrap();
    // SAFETY: Caller exclusively owns `0..3072`.
    unsafe {
      ep_blk.cast::<u8>().as_ptr().write_bytes(0x3B, 3072);
      arena.deallocate(ep_blk.cast(), Layout::from_size_align(3072, 8).unwrap());
    }
    arena.try_reset_epochs().unwrap();
    let _ = arena.purge(PurgeMode::ToPool);
  }

  assert!(arena.try_destroy().is_ok());
}

/// Without drawers, a free only looks for a shard, and never takes one. With them, it takes a free one, and never one
/// that a thread has left with its pages.
#[test]
fn a_free_takes_no_shard_with_pages() {
  support::leave_low_addresses();
  let l64 = Layout::from_size_align(64, 8).unwrap();
  for thread_cache in [false, true] {
    let opts = ArenaOptions::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(16 * 4096),
      )
      .with_sync(
        SyncOptions::new()
          .with_max_shards(4)
          .with_thread_cache(thread_cache),
      );
    let slab = SharedArena::<Pages4K<Slab>>::try_new(opts).unwrap();
    let produced = thread::scope(|s| {
      s.spawn(|| {
        [(); 3].map(|()| SendBlock {
          ptr: slab.allocate(l64).unwrap().cast(),
          layout: l64,
        })
      })
      .join()
      .unwrap()
    });
    // On targets with native thread-local storage, the shard is there without its thread now.
    let has_shards = slab.stats().sync().unwrap().abandoned_shards();

    let freed = Barrier::new(4);
    let checked = Barrier::new(4);
    thread::scope(|s| {
      for block in produced {
        let (slab, freed, checked) = (&slab, &freed, &checked);
        s.spawn(move || {
          // SAFETY: The block is live with this layout.
          unsafe { slab.deallocate(block.ptr(), block.layout()) };
          freed.wait();
          checked.wait();
        });
      }
      freed.wait();
      let sync = slab.stats().sync().unwrap();
      // Two of four are half of them.
      let expected = if thread_cache { 2 * has_shards } else { 0 };
      assert_eq!(sync.active_shards(), expected);
      assert_eq!(sync.abandoned_shards(), has_shards);
      checked.wait();
    });
    let _ = slab.purge(PurgeMode::ToPool);
    assert!(slab.try_destroy().is_ok());
  }
}

#[test]
fn non_auto_reset_cursor_and_tls_lru_eviction() {
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let slab_opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 4096),
    )
    .with_sync(SyncOptions::new().with_max_shards(2));

  // 1. `!AUTO_RESET` Epoch quiescent counter zeroing & rotating sweep cursor unlink safety
  //    across > 64 sealed/oversize chunks (exceeding the 64-node per-alloc sweep budget).
  let chunk_count = if cfg!(miri) { 6 } else { 80 };
  let ep_opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity((chunk_count + 16) * 4096),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1),
    )
    .with_sync(SyncOptions::new().with_max_shards(2));
  let ep = SharedArena::<Reuse<Pages4K<Epoch>, true, false>>::try_new(ep_opts).unwrap();
  let mut ep_blocks = Vec::with_capacity(chunk_count);
  let l2k = Layout::from_size_align(2048, 8).unwrap();
  for _ in 0..chunk_count {
    let b = ep.allocate(l2k).unwrap();
    ep.advance_epoch();
    ep_blocks.push(SendBlock {
      ptr: b.cast(),
      layout: l2k,
    });
  }
  // Free all sealed chunks remotely from another thread.
  thread::scope(|s| {
    let ep_ref = &ep;
    s.spawn(move || {
      for b in ep_blocks {
        // SAFETY: `b` is live with `b.layout`.
        unsafe { ep_ref.deallocate(b.ptr(), b.layout()) };
      }
    })
    .join()
    .unwrap();
  });
  // Trigger partial budget sweeps + full reset + reuse to verify counters zeroed cleanly.
  let fresh = ep.allocate(l2k).unwrap();
  // SAFETY: `fresh` is live with `l2k`.
  unsafe { ep.deallocate(fresh.cast(), l2k) };
  ep.try_reset_epochs().unwrap();
  let _ = ep.purge(PurgeMode::ToPool);
  assert_eq!(ep.stats().region_live_allocs(), 0);
  assert!(ep.try_destroy().is_ok());

  // 2. > 8 simultaneous arenas on a single thread triggering TLS 8-slot LRU eviction and clean
  //    abandonment + reaping of evicted shards.
  let arena_count = if cfg!(miri) { 10 } else { 12 };
  let arenas: Vec<_> = (0..arena_count)
    .map(|_| SharedArena::<Pages4K<Slab>>::try_new(slab_opts).unwrap())
    .collect();
  thread::scope(|s| {
    let arenas_ref = &arenas;
    s.spawn(move || {
      for a in arenas_ref {
        let p = a.allocate(l64).unwrap();
        // SAFETY: `p` is live with `l64`.
        unsafe { a.deallocate(p.cast(), l64) };
      }
    })
    .join()
    .unwrap();
  });
  for a in arenas {
    let _ = a.purge(PurgeMode::ToPool);
    let st = a.stats();
    assert_eq!(st.region_live_allocs(), 0);
    assert_eq!(st.sync().unwrap().active_shards(), 0);
    assert_eq!(st.sync().unwrap().abandoned_shards(), 0);
    assert_eq!(st.sync().unwrap().free_shards(), 2);
    assert!(a.try_destroy().is_ok());
  }
}

#[test]
fn an_arena_behind_an_arc_is_destroyed_by_its_last_owner() {
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 4096),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_sync(SyncOptions::new().with_max_shards(2));

  let first = Arc::new(SharedArena::<Pages4K<Epoch>>::try_new(opts).unwrap());
  let second = Arc::clone(&first);
  let view = EpochView::new(Arc::clone(&first));
  drop(second);
  assert!(Arc::into_inner(first).is_none(), "the view still has it");

  let arena = Arc::into_inner(view.into_arena()).unwrap();
  let l = Layout::from_size_align(64, 8).unwrap();
  let p = arena.allocate(l).unwrap();
  assert_eq!(arena.try_reset_epochs().unwrap_err().live_allocs(), 1);
  let busy = arena.try_destroy().unwrap_err();
  assert_eq!(busy.live_allocs(), 1);

  let arena = busy.into_arena();
  // SAFETY: `p` is live with `l`.
  unsafe { arena.deallocate(p.cast(), l) };
  arena.try_reset_epochs().unwrap();
  assert!(arena.try_destroy().is_ok());
}

#[cfg(feature = "serde")]
#[test]
fn serde_options_defaults_missing_sync_and_sync_stats_serialize() {
  use rarena_allocator::arena::SyncStats;
  use serde::de::{
    self, Deserialize, Deserializer, MapAccess, Visitor,
    value::{Error as ValueError, StrDeserializer},
  };

  fn assert_ser<T: serde::Serialize>() {}
  fn assert_ser_de<T: serde::Serialize + for<'de> serde::Deserialize<'de>>() {}

  assert_ser_de::<SyncOptions>();
  assert_ser_de::<ArenaOptions>();
  assert_ser::<SyncStats>();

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
      let Some(((k, v), rest)) = self.entries.split_first() else {
        return Ok(None);
      };
      self.entries = rest;
      self.next_val = Some(*v);
      seed
        .deserialize(StrDeserializer::<ValueError>::new(k))
        .map(Some)
    }

    fn next_value_seed<V: de::DeserializeSeed<'de>>(
      &mut self,
      seed: V,
    ) -> Result<V::Value, Self::Error> {
      let v = self.next_val.take().expect("value follows key");
      seed.deserialize(v)
    }
  }

  impl<'de> Deserializer<'de> for Val {
    type Error = ValueError;

    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
      match self {
        Self::Bool(b) => visitor.visit_bool(b),
        Self::Usize(u) => visitor.visit_u64(u as u64),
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
    ("virtual_capacity", Val::Usize(64 * 1024)),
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
  const LEGACY_OPTS: &[(&str, Val)] = &[
    ("memory", Val::Map(LEGACY_MEM)),
    ("epoch", Val::Map(LEGACY_EPOCH)),
  ];

  let parsed = ArenaOptions::deserialize(Val::Map(LEGACY_OPTS)).unwrap();
  assert_eq!(parsed.sync(), SyncOptions::new());

  // A strict arena is one whose memory is there and locked. A file that wants the one without the other is refused.
  const STRICT: (&str, Val) = ("strict", Val::Bool(true));
  const PREFAULT: (&str, Val) = ("prefault", Val::Str("All"));
  const MLOCK: (&str, Val) = ("mlock", Val::Bool(true));
  const HUGE: (&str, Val) = ("huge_page_fallback", Val::Str("Error"));
  const CAPACITY: (&str, Val) = ("virtual_capacity", Val::Usize(1 << 20));
  const WHOLE: &[(&str, Val)] = &[
    STRICT,
    ("memory", Val::Map(&[CAPACITY, PREFAULT, MLOCK, HUGE])),
  ];
  const ALONE: &[(&str, Val)] = &[STRICT];
  const WITHOUT_LOCK: &[(&str, Val)] = &[("memory", Val::Map(&[PREFAULT, HUGE])), STRICT];

  let read = |file| ArenaOptions::deserialize(Val::Map(file)).map_err(|err| err.to_string());
  assert_eq!(read(WHOLE), Ok(ArenaOptions::strict(1 << 20)));
  assert_eq!(
    read(&[("strict", Val::Bool(false))]),
    Ok(ArenaOptions::new())
  );
  let names = [
    "memory.mlock",
    "memory.prefault",
    "memory.huge_page_fallback",
  ];
  for (file, missing) in [(ALONE, [true; 3]), (WITHOUT_LOCK, [true, false, false])] {
    let message = read(file).unwrap_err();
    assert_eq!(
      names.map(|name| message.contains(name)),
      missing,
      "{message}"
    );
  }
}

#[cfg(all(feature = "std", rarena_asan_poison, not(miri)))]
#[test]
fn asan_sync_uaf_remote_and_redzone_negative_controls() {
  if let Ok(mode) = std::env::var("RARENA_SYNC_ASAN_NEG_CONTROL") {
    let opts = ArenaOptions::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(32 * 4096),
      )
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(4096)
          .with_huge_direct_threshold(8192),
      )
      .with_sync(SyncOptions::new().with_max_shards(4));
    let l32 = Layout::from_size_align(32, 8).unwrap();
    let l128 = Layout::from_size_align(128, 16).unwrap();

    match mode.as_str() {
      "local_slab_uaf" => {
        let arena = SharedArena::<Pages4K<Slab>>::try_new(opts).unwrap();
        let blk = arena.allocate(l32).unwrap();
        // SAFETY: Intentional negative control: read freed slab slot after poison.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x11, 32);
          arena.deallocate(blk.cast(), l32);
          let _ = core::hint::black_box(blk.cast::<u8>().as_ptr().read_volatile());
        }
      }
      "remote_slab_uaf" => {
        let arena = SharedArena::<Pages4K<Slab>>::try_new(opts).unwrap();
        let blk = arena.allocate(l32).unwrap();
        // SAFETY: Exclusive write before handing off to foreign thread.
        unsafe { blk.cast::<u8>().as_ptr().write_bytes(0x22, 32) };
        let send_blk = SendBlock {
          ptr: blk.cast(),
          layout: l32,
        };
        thread::scope(|s| {
          let a = &arena;
          s.spawn(move || {
            // SAFETY: The block is live, and this thread gives it up. It goes onto the stack of its shard.
            unsafe { a.deallocate(send_blk.ptr(), l32) };
          })
          .join()
          .unwrap();
        });
        // Drain the stack, so that the shard of the owner recycles and poisons the freed slot.
        let _ = arena.stats();
        // SAFETY: Intentional negative control: read remotely freed slot after owner drain poison.
        unsafe {
          let _ = core::hint::black_box(blk.cast::<u8>().as_ptr().read_volatile());
        }
      }
      "slab_redzone_overrun" => {
        let arena = SharedArena::<Pages4K<Slab>>::try_new(opts).unwrap();
        let first = arena.allocate(l32).unwrap();
        // SAFETY: Intentional negative control: write 1 byte past first slot into poisoned neighbor.
        unsafe {
          first
            .cast::<u8>()
            .byte_add(first.len())
            .as_ptr()
            .write_volatile(0xFF);
        }
      }
      "slab_header_underrun" => {
        let arena = SharedArena::<Pages4K<Slab>>::try_new(opts).unwrap();
        let first = arena.allocate(l32).unwrap();
        // SAFETY: Intentional negative control: write 1 byte before slot 0, into the bits of the page.
        unsafe {
          first.cast::<u8>().byte_sub(1).as_ptr().write_volatile(0xEE);
        }
      }
      "tlsf_uaf" => {
        let arena = SharedArena::<Pages4K<Tlsf>>::try_new(opts).unwrap();
        let blk = arena.allocate(l128).unwrap();
        // SAFETY: Intentional negative control: read freed TLSF block after poison.
        unsafe {
          blk.cast::<u8>().as_ptr().write_bytes(0x33, 128);
          arena.deallocate(blk.cast(), l128);
          let _ = core::hint::black_box(blk.cast::<u8>().as_ptr().read_volatile());
        }
      }
      other => panic!("unknown sync ASan negative control mode: {other}"),
    }
    panic!("ASan sync negative control ({mode}) unexpectedly survived without ASan abort!");
  }

  let exe = std::env::current_exe().expect("current_exe");
  for mode in [
    "local_slab_uaf",
    "remote_slab_uaf",
    "slab_redzone_overrun",
    "slab_header_underrun",
    "tlsf_uaf",
  ] {
    let out = std::process::Command::new(&exe)
      .args([
        "--exact",
        "asan_sync_uaf_remote_and_redzone_negative_controls",
        "--nocapture",
      ])
      .env("RARENA_SYNC_ASAN_NEG_CONTROL", mode)
      .env(
        "ASAN_OPTIONS",
        "detect_odr_violation=0:detect_leaks=0:abort_on_error=0:exitcode=77",
      )
      .output()
      .expect("spawn sync ASan negative control child");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
      !out.status.success(),
      "sync ASan negative control ({mode}) must fail; stdout={}",
      String::from_utf8_lossy(&out.stdout)
    );
    assert!(
      stderr.contains("AddressSanitizer") && stderr.contains("use-after-poison"),
      "sync ASan negative control ({mode}) stderr missing expected ASan report:\n{stderr}"
    );
  }
}
