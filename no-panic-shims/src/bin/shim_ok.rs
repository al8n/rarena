use core::{
  alloc::{Allocator, Layout},
  hint::black_box,
  mem::MaybeUninit,
};

#[cfg(not(debug_assertions))]
use no_panic::no_panic;

use rarena_allocator::mem::{
  BackingKind, BitmapTracker, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics,
  EpochOptions, FallbackGlobal, IntrusiveFreelist, LocalEpochArena, LocalHybridArena,
  LocalSlabArena, LocalSlabEpochArena, LocalSlabTlsfArena, LocalTlsfArena, LocalTlsfEpochArena,
  MemoryOptions, NoMetrics, Options, PurgeMode, ReturnError, SizeClassTable, SlabOptions,
  SyncEpochArena, SyncHybridArena, SyncOptions, SyncSlabArena, SyncTlsfArena, TlsfOptions,
};

struct Small4KClasses;
impl SizeClassTable for Small4KClasses {
  const SLOTS: &'static [usize] = &[8, 16, 32, 64, 128, 256, 512, 1024, 2048];
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_local_external_no_metrics(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
  let Ok(arena) =
    LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_from_slice(buf, opts)
  else {
    return 0;
  };

  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    let p = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1, and l2.size() >= l1.size().
      unsafe { arena.grow(p.cast(), l1, l2) }.unwrap_or(p)
    } else {
      // SAFETY: p is live and fits l1, and l2.size() <= l1.size().
      unsafe { arena.shrink(p.cast(), l1, l2) }.unwrap_or(p)
    };
    let cur = if p.len() == l2.size() { l2 } else { l1 };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }

  let view = arena.epoch();
  if let Ok(p) = view.allocate_zeroed(l1) {
    acc = acc.wrapping_add(p.len());
    // SAFETY: p is live and fits l1.
    unsafe { view.deallocate(p.cast(), l1) };
  }

  let _ = arena.advance_epoch();
  let _ = arena.reset_idle();
  let _ = arena.try_reset_all();
  if let Ok(s) = arena.stats() {
    acc = acc.wrapping_add(s.pool().usable_window_bytes());
  }
  if let Ok(d) = arena.take_diagnostics() {
    acc = acc.wrapping_add(d.oom_events() as usize);
  }
  if let Ok(r) = arena.purge(PurgeMode::ToPool) {
    acc = acc.wrapping_add(r.returned_to_pool_bytes());
  }
  if let Ok(r) = arena.purge(PurgeMode::ReleasePhysical) {
    acc = acc.wrapping_add(r.scanned_free_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_local_external_detailed(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(true))
    .with_epoch(EpochOptions::new().with_chunk_size(4096));
  let Ok(arena) =
    LocalEpochArena::<12, true, false, ReturnError, DetailedMetrics>::try_from_slice(buf, opts)
  else {
    return 0;
  };

  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    let p = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1, and l2.size() >= l1.size().
      unsafe { arena.grow_zeroed(p.cast(), l1, l2) }.unwrap_or(p)
    } else {
      // SAFETY: p is live and fits l1, and l2.size() <= l1.size().
      unsafe { arena.shrink(p.cast(), l1, l2) }.unwrap_or(p)
    };
    let cur = if p.len() == l2.size() { l2 } else { l1 };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  let _ = arena.advance_epoch();
  let _ = arena.reset_idle();
  let _ = arena.try_reset_all();
  if let Ok(s) = arena.stats() {
    acc = acc.wrapping_add(s.total_live_allocs());
    if let Some(m) = s.metrics() {
      acc = acc.wrapping_add(m.alloc_count() as usize);
    }
  }
  let _ = arena.take_diagnostics();
  let _ = arena.purge(PurgeMode::ToPool);
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_local_owned_fallback(sz1: usize, sz2: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
  let Ok(arena) = LocalEpochArena::<16, true, true, FallbackGlobal, DetailedMetrics>::try_new(opts)
  else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    let p = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1.
      unsafe { arena.grow_zeroed(p.cast(), l1, l2) }.unwrap_or(p)
    } else {
      // SAFETY: p is live and fits l1.
      unsafe { arena.shrink(p.cast(), l1, l2) }.unwrap_or(p)
    };
    let cur = if p.len() == l2.size() { l2 } else { l1 };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  let _ = arena.purge(PurgeMode::ReleasePhysical);
  if let Ok(s) = arena.stats() {
    acc = acc.wrapping_add(s.pool().free_granules() as usize);
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_local_mmap(sz1: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(256 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
  let Ok(arena) = LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_new(opts) else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    // SAFETY: p is live and fits l1.
    unsafe { arena.deallocate(p.cast(), l1) };
  }
  let _ = arena.advance_epoch();
  let _ = arena.reset_idle();
  if let Ok(r) = arena.purge(PurgeMode::ReleasePhysical) {
    acc = acc.wrapping_add(r.advised_attempted_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_tlsf_external_no_metrics(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let Ok(arena) = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
    buf,
    Options::new(),
  ) else {
    return 0;
  };

  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    let (p, cur) = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1, and l2.size() >= l1.size().
      match unsafe { arena.grow(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    } else {
      // SAFETY: p is live and fits l1, and l2.size() <= l1.size().
      match unsafe { arena.shrink(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  if let Ok(p) = arena.allocate_zeroed(l1) {
    acc = acc.wrapping_add(p.len());
    // SAFETY: p is live and fits l1.
    unsafe { arena.deallocate(p.cast(), l1) };
  }
  if let Ok(s) = arena.stats() {
    acc = acc.wrapping_add(s.pool().usable_window_bytes());
  }
  if let Ok(d) = arena.take_diagnostics() {
    acc = acc.wrapping_add(d.oom_events() as usize);
  }
  if let Ok(r) = arena.purge(PurgeMode::ToPool) {
    acc = acc.wrapping_add(r.returned_to_pool_bytes());
  }
  if let Ok(r) = arena.purge(PurgeMode::ReleasePhysical) {
    acc = acc.wrapping_add(r.scanned_free_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_tlsf_external_detailed(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(true))
    .with_tlsf(TlsfOptions::new().with_in_place_grow(true));
  let Ok(arena) =
    LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_from_slice(buf, opts)
  else {
    return 0;
  };

  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    let (p, cur) = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1, and l2.size() >= l1.size().
      match unsafe { arena.grow_zeroed(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    } else {
      // SAFETY: p is live and fits l1, and l2.size() <= l1.size().
      match unsafe { arena.shrink(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  if let Ok(s) = arena.stats() {
    acc = acc.wrapping_add(s.total_live_allocs());
    if let Some(m) = s.metrics() {
      acc = acc.wrapping_add(m.alloc_count() as usize);
    }
  }
  let _ = arena.take_diagnostics();
  let _ = arena.purge(PurgeMode::ToPool);
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_tlsf_owned_fallback(sz1: usize, sz2: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(256 * 1024),
  );
  let Ok(arena) =
    LocalTlsfArena::<DefaultTlsfProfile, FallbackGlobal, DetailedMetrics>::try_new(opts)
  else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    let (p, cur) = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.grow_zeroed(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    } else {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.shrink(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  let _ = arena.purge(PurgeMode::ReleasePhysical);
  if let Ok(s) = arena.stats()
    && let Some(t) = s.tlsf()
  {
    acc = acc.wrapping_add(t.free_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_tlsf_mmap(sz1: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(256 * 1024),
  );
  let Ok(arena) = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(opts)
  else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    // SAFETY: p is live and fits l1.
    unsafe { arena.deallocate(p.cast(), l1) };
  }
  if let Ok(r) = arena.purge(PurgeMode::ReleasePhysical) {
    acc = acc.wrapping_add(r.advised_attempted_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_slab_external_freelist_no_metrics(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let Ok(arena) = LocalSlabArena::<
    Small4KClasses,
    IntrusiveFreelist,
    12,
    11,
    ReturnError,
    NoMetrics,
  >::try_from_slice(buf, Options::new()) else {
    return 0;
  };

  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    let (p, cur) = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.grow(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    } else {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.shrink(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  if let Ok(p) = arena.allocate_zeroed(l1) {
    acc = acc.wrapping_add(p.len());
    // SAFETY: p is live and fits l1.
    unsafe { arena.deallocate(p.cast(), l1) };
  }
  let _ = arena.set_slab_empty_page_cache_limit(1);
  if let Ok(s) = arena.stats()
    && let Some(sl) = s.slab()
  {
    acc = acc.wrapping_add(sl.empty_cached_pages());
  }
  if let Ok(d) = arena.take_diagnostics() {
    acc = acc.wrapping_add(d.oom_events() as usize);
  }
  if let Ok(r) = arena.purge(PurgeMode::ToPool) {
    acc = acc.wrapping_add(r.returned_to_pool_bytes());
  }
  if let Ok(r) = arena.purge(PurgeMode::ReleasePhysical) {
    acc = acc.wrapping_add(r.scanned_free_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_slab_external_bitmap_detailed(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(true))
    .with_slab(SlabOptions::new().with_empty_page_cache_limit(2));
  let Ok(arena) = LocalSlabArena::<
    Small4KClasses,
    BitmapTracker,
    12,
    11,
    ReturnError,
    DetailedMetrics,
  >::try_from_slice(buf, opts) else {
    return 0;
  };

  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    let (p, cur) = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.grow_zeroed(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    } else {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.shrink(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  let _ = arena.set_slab_empty_page_cache_limit(0);
  if let Ok(s) = arena.stats() {
    acc = acc.wrapping_add(s.total_live_allocs());
    if let Some(m) = s.metrics() {
      acc = acc.wrapping_add(m.alloc_count() as usize);
    }
  }
  let _ = arena.take_diagnostics();
  let _ = arena.purge(PurgeMode::ToPool);
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_slab_owned_fallback(sz1: usize, sz2: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(256 * 1024),
  );
  let Ok(arena) = LocalSlabArena::<
    DefaultSlabClasses,
    BitmapTracker,
    16,
    13,
    FallbackGlobal,
    DetailedMetrics,
  >::try_new(opts) else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    let (p, cur) = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.grow_zeroed(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    } else {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.shrink(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    };
    // SAFETY: p is live and fits cur.
    unsafe { arena.deallocate(p.cast(), cur) };
  }
  let _ = arena.purge(PurgeMode::ReleasePhysical);
  if let Ok(s) = arena.stats()
    && let Some(sl) = s.slab()
  {
    acc = acc.wrapping_add(sl.live_slot_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_slab_mmap(sz1: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let opts = Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(256 * 1024),
  );
  let Ok(arena) = LocalSlabArena::<
    DefaultSlabClasses,
    IntrusiveFreelist,
    16,
    13,
    ReturnError,
    NoMetrics,
  >::try_new(opts) else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    // SAFETY: p is live and fits l1.
    unsafe { arena.deallocate(p.cast(), l1) };
  }
  if let Ok(r) = arena.purge(PurgeMode::ReleasePhysical) {
    acc = acc.wrapping_add(r.advised_attempted_bytes());
  }
  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_composite_external(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(MemoryOptions::new().with_zero_on_free(true))
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    );
  let mut acc = 0usize;

  if let Ok(arena) = LocalSlabTlsfArena::<
    Small4KClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    ReturnError,
    NoMetrics,
  >::try_from_slice(buf, opts)
  {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      let (p, cur) = if l2.size() >= l1.size() {
        // SAFETY: p is live and fits l1.
        match unsafe { arena.grow_zeroed(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      } else {
        // SAFETY: p is live and fits l1.
        match unsafe { arena.shrink(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      };
      // SAFETY: p is live and fits cur.
      unsafe { arena.deallocate(p.cast(), cur) };
    }
    let _ = arena.set_slab_empty_page_cache_limit(1);
    let _ = arena.set_tlsf_empty_span_cache_limit(1);
    let _ = arena.purge(PurgeMode::ToPool);
  }

  if let Ok(arena) = LocalTlsfEpochArena::<
    DefaultTlsfProfile,
    12,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >::try_from_slice(buf, opts)
  {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: p is live with l1.
      unsafe { arena.epoch().deallocate(p.cast(), l1) };
    }
    if let Ok(p) = arena.epoch().allocate_zeroed(l2) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: p is live with l2.
      unsafe { arena.deallocate(p.cast(), l2) };
    }
    let _ = arena.set_tlsf_empty_span_cache_limit(0);
    let _ = arena.advance_epoch();
    let _ = arena.try_reset_all();
    let _ = arena.purge(PurgeMode::ToPool);
  }

  if let Ok(arena) = LocalSlabEpochArena::<
    Small4KClasses,
    BitmapTracker,
    12,
    11,
    true,
    true,
    ReturnError,
    NoMetrics,
  >::try_from_slice(buf, opts)
  {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: p is live with l1.
      unsafe { arena.epoch().deallocate(p.cast(), l1) };
    }
    if let Ok(p) = arena.epoch().allocate(l2) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: p is live with l2.
      unsafe { arena.deallocate(p.cast(), l2) };
    }
    let _ = arena.purge(PurgeMode::ToPool);
  }

  if let Ok(arena) = LocalHybridArena::<
    Small4KClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >::try_from_slice(buf, opts)
  {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      let (p, cur) = if l2.size() >= l1.size() {
        // SAFETY: p is live and fits l1.
        match unsafe { arena.epoch().grow_zeroed(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      } else {
        // SAFETY: p is live and fits l1.
        match unsafe { arena.epoch().shrink(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      };
      // SAFETY: p is live and fits cur.
      unsafe { arena.deallocate(p.cast(), cur) };
    }
    let _ = arena.set_slab_empty_page_cache_limit(1);
    let _ = arena.set_tlsf_empty_span_cache_limit(1);
    let _ = arena.advance_epoch();
    let _ = arena.reset_idle();
    let _ = arena.try_reset_all();
    let _ = arena.stats();
    let _ = arena.take_diagnostics();
    let _ = arena.purge(PurgeMode::ReleasePhysical);
  }

  acc
}

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_hybrid_owned_fallback(sz1: usize, sz2: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(64 * 1024)
        .with_huge_direct_threshold(64 * 1024),
    );
  let Ok(arena) = LocalHybridArena::<
    DefaultSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    FallbackGlobal,
    DetailedMetrics,
  >::try_new(opts) else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(p) = arena.allocate(l1) {
    acc = acc.wrapping_add(p.len());
    let (p, cur) = if l2.size() >= l1.size() {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.grow_zeroed(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    } else {
      // SAFETY: p is live and fits l1.
      match unsafe { arena.shrink(p.cast(), l1, l2) } {
        Ok(next) => (next, l2),
        Err(_) => (p, l1),
      }
    };
    // SAFETY: p is live and fits cur.
    unsafe { arena.epoch().deallocate(p.cast(), cur) };
  }
  let _ = arena.purge(PurgeMode::ReleasePhysical);
  if let Ok(s) = arena.stats() {
    acc = acc.wrapping_add(s.pool().free_granules() as usize);
  }
  acc
}

#[cfg(all(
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
mod tls_shims {
  use super::*;
  use rarena_allocator::mem::{
    LocalEpochInner, LocalHybridInner, LocalSlabInner, LocalTlsfInner, tls::define_tls_arena,
  };

  define_tls_arena!(struct TlsNoMetrics: LocalEpochInner<'static, 16, true, true, ReturnError, NoMetrics>;);
  define_tls_arena!(struct TlsDetailed: LocalEpochInner<'static, 16, true, true, FallbackGlobal, DetailedMetrics>;);
  define_tls_arena!(struct TlsTlsfNoMetrics: LocalTlsfInner<'static, DefaultTlsfProfile, ReturnError, NoMetrics>;);
  define_tls_arena!(struct TlsTlsfDetailed: LocalTlsfInner<'static, DefaultTlsfProfile, FallbackGlobal, DetailedMetrics>;);
  define_tls_arena!(struct TlsSlabNoMetrics: LocalSlabInner<'static, DefaultSlabClasses, IntrusiveFreelist, 16, 13, ReturnError, NoMetrics>;);
  define_tls_arena!(struct TlsSlabDetailed: LocalSlabInner<'static, DefaultSlabClasses, BitmapTracker, 16, 13, FallbackGlobal, DetailedMetrics>;);
  define_tls_arena!(struct TlsHybridNoMetrics: LocalHybridInner<'static, DefaultSlabClasses, IntrusiveFreelist, DefaultTlsfProfile, 16, 13, true, true, ReturnError, NoMetrics>;);
  define_tls_arena!(struct TlsHybridDetailed: LocalHybridInner<'static, DefaultSlabClasses, BitmapTracker, DefaultTlsfProfile, 16, 13, true, true, FallbackGlobal, DetailedMetrics>;);

  #[cfg_attr(not(debug_assertions), no_panic)]
  #[inline(never)]
  pub(super) fn exercise_tls_no_metrics(sz1: usize, sz2: usize, align: usize) -> usize {
    let Ok(l1) = Layout::from_size_align(sz1, align) else {
      return 0;
    };
    let Ok(l2) = Layout::from_size_align(sz2, align) else {
      return 0;
    };
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(256 * 1024),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
    let mut acc = 0usize;
    if TlsNoMetrics::init(opts).is_ok() {
      let handle = TlsNoMetrics::new();
      if let Ok(p) = handle.allocate(l1) {
        acc = acc.wrapping_add(p.len());
        let p = if l2.size() >= l1.size() {
          // SAFETY: p is live and fits l1.
          unsafe { handle.grow(p.cast(), l1, l2) }.unwrap_or(p)
        } else {
          // SAFETY: p is live and fits l1.
          unsafe { handle.shrink(p.cast(), l1, l2) }.unwrap_or(p)
        };
        let cur = if p.len() == l2.size() { l2 } else { l1 };
        // SAFETY: p is live and fits cur.
        unsafe { handle.deallocate(p.cast(), cur) };
      }
      let _ = TlsNoMetrics::advance_epoch();
      let _ = TlsNoMetrics::reset_idle();
      let _ = TlsNoMetrics::try_reset_all();
      let _ = TlsNoMetrics::stats();
      let _ = TlsNoMetrics::take_diagnostics();
      let _ = TlsNoMetrics::purge(PurgeMode::ToPool);
      let _ = TlsNoMetrics::try_destroy();
    }
    acc
  }

  #[cfg_attr(not(debug_assertions), no_panic)]
  #[inline(never)]
  pub(super) fn exercise_tls_detailed(sz1: usize, sz2: usize, align: usize) -> usize {
    let Ok(l1) = Layout::from_size_align(sz1, align) else {
      return 0;
    };
    let Ok(l2) = Layout::from_size_align(sz2, align) else {
      return 0;
    };
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(256 * 1024),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024));
    let mut acc = 0usize;
    if TlsDetailed::init(opts).is_ok() {
      let handle = TlsDetailed::new();
      if let Ok(p) = handle.allocate_zeroed(l1) {
        acc = acc.wrapping_add(p.len());
        let p = if l2.size() >= l1.size() {
          // SAFETY: p is live and fits l1.
          unsafe { handle.grow_zeroed(p.cast(), l1, l2) }.unwrap_or(p)
        } else {
          // SAFETY: p is live and fits l1.
          unsafe { handle.shrink(p.cast(), l1, l2) }.unwrap_or(p)
        };
        let cur = if p.len() == l2.size() { l2 } else { l1 };
        // SAFETY: p is live and fits cur.
        unsafe { handle.deallocate(p.cast(), cur) };
      }
      let _ = TlsDetailed::stats();
      let _ = TlsDetailed::take_diagnostics();
      let _ = TlsDetailed::purge(PurgeMode::ReleasePhysical);
      let _ = TlsDetailed::try_destroy();
    }
    acc
  }

  #[cfg_attr(not(debug_assertions), no_panic)]
  #[inline(never)]
  pub(super) fn exercise_tls_tlsf_no_metrics(sz1: usize, sz2: usize, align: usize) -> usize {
    let Ok(l1) = Layout::from_size_align(sz1, align) else {
      return 0;
    };
    let Ok(l2) = Layout::from_size_align(sz2, align) else {
      return 0;
    };
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    );
    let mut acc = 0usize;
    if TlsTlsfNoMetrics::init(opts).is_ok() {
      let handle = TlsTlsfNoMetrics::new();
      if let Ok(p) = handle.allocate(l1) {
        acc = acc.wrapping_add(p.len());
        let (p, cur) = if l2.size() >= l1.size() {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.grow(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        } else {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.shrink(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        };
        // SAFETY: p is live and fits cur.
        unsafe { handle.deallocate(p.cast(), cur) };
      }
      let _ = TlsTlsfNoMetrics::stats();
      let _ = TlsTlsfNoMetrics::take_diagnostics();
      let _ = TlsTlsfNoMetrics::purge(PurgeMode::ToPool);
      let _ = TlsTlsfNoMetrics::try_destroy();
    }
    acc
  }

  #[cfg_attr(not(debug_assertions), no_panic)]
  #[inline(never)]
  pub(super) fn exercise_tls_tlsf_detailed(sz1: usize, sz2: usize, align: usize) -> usize {
    let Ok(l1) = Layout::from_size_align(sz1, align) else {
      return 0;
    };
    let Ok(l2) = Layout::from_size_align(sz2, align) else {
      return 0;
    };
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    );
    let mut acc = 0usize;
    if TlsTlsfDetailed::init(opts).is_ok() {
      let handle = TlsTlsfDetailed::new();
      if let Ok(p) = handle.allocate_zeroed(l1) {
        acc = acc.wrapping_add(p.len());
        let (p, cur) = if l2.size() >= l1.size() {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.grow_zeroed(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        } else {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.shrink(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        };
        // SAFETY: p is live and fits cur.
        unsafe { handle.deallocate(p.cast(), cur) };
      }
      let _ = TlsTlsfDetailed::stats();
      let _ = TlsTlsfDetailed::take_diagnostics();
      let _ = TlsTlsfDetailed::purge(PurgeMode::ReleasePhysical);
      let _ = TlsTlsfDetailed::try_destroy();
    }
    acc
  }

  #[cfg_attr(not(debug_assertions), no_panic)]
  #[inline(never)]
  pub(super) fn exercise_tls_slab_no_metrics(sz1: usize, sz2: usize, align: usize) -> usize {
    let Ok(l1) = Layout::from_size_align(sz1, align) else {
      return 0;
    };
    let Ok(l2) = Layout::from_size_align(sz2, align) else {
      return 0;
    };
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    );
    let mut acc = 0usize;
    if TlsSlabNoMetrics::init(opts).is_ok() {
      let handle = TlsSlabNoMetrics::new();
      if let Ok(p) = handle.allocate(l1) {
        acc = acc.wrapping_add(p.len());
        let (p, cur) = if l2.size() >= l1.size() {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.grow(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        } else {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.shrink(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        };
        // SAFETY: p is live and fits cur.
        unsafe { handle.deallocate(p.cast(), cur) };
      }
      let _ = TlsSlabNoMetrics::set_slab_empty_page_cache_limit(1);
      let _ = TlsSlabNoMetrics::stats();
      let _ = TlsSlabNoMetrics::take_diagnostics();
      let _ = TlsSlabNoMetrics::purge(PurgeMode::ToPool);
      let _ = TlsSlabNoMetrics::try_destroy();
    }
    acc
  }

  #[cfg_attr(not(debug_assertions), no_panic)]
  #[inline(never)]
  pub(super) fn exercise_tls_slab_detailed(sz1: usize, sz2: usize, align: usize) -> usize {
    let Ok(l1) = Layout::from_size_align(sz1, align) else {
      return 0;
    };
    let Ok(l2) = Layout::from_size_align(sz2, align) else {
      return 0;
    };
    let opts = Options::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024),
    );
    let mut acc = 0usize;
    if TlsSlabDetailed::init(opts).is_ok() {
      let handle = TlsSlabDetailed::new();
      if let Ok(p) = handle.allocate_zeroed(l1) {
        acc = acc.wrapping_add(p.len());
        let (p, cur) = if l2.size() >= l1.size() {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.grow_zeroed(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        } else {
          // SAFETY: p is live and fits l1.
          match unsafe { handle.shrink(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        };
        // SAFETY: p is live and fits cur.
        unsafe { handle.deallocate(p.cast(), cur) };
      }
      let _ = TlsSlabDetailed::set_slab_empty_page_cache_limit(0);
      let _ = TlsSlabDetailed::stats();
      let _ = TlsSlabDetailed::take_diagnostics();
      let _ = TlsSlabDetailed::purge(PurgeMode::ReleasePhysical);
      let _ = TlsSlabDetailed::try_destroy();
    }
    acc
  }

  #[cfg_attr(not(debug_assertions), no_panic)]
  #[inline(never)]
  pub(super) fn exercise_tls_hybrid_dual_view(sz1: usize, sz2: usize, align: usize) -> usize {
    let Ok(l1) = Layout::from_size_align(sz1, align) else {
      return 0;
    };
    let Ok(l2) = Layout::from_size_align(sz2, align) else {
      return 0;
    };
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(512 * 1024),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(64 * 1024)
          .with_huge_direct_threshold(64 * 1024),
      );
    let mut acc = 0usize;
    if TlsHybridNoMetrics::init(opts).is_ok() {
      let handle = TlsHybridNoMetrics::new();
      let epoch = handle.epoch();
      if let Ok(p) = handle.allocate(l1) {
        acc = acc.wrapping_add(p.len());
        // SAFETY: p is live with l1.
        unsafe { epoch.deallocate(p.cast(), l1) };
      }
      if let Ok(p) = epoch.allocate_zeroed(l2) {
        acc = acc.wrapping_add(p.len());
        // SAFETY: p is live with l2.
        unsafe { handle.deallocate(p.cast(), l2) };
      }
      let _ = TlsHybridNoMetrics::set_slab_empty_page_cache_limit(1);
      let _ = TlsHybridNoMetrics::set_tlsf_empty_span_cache_limit(1);
      let _ = epoch.advance_epoch();
      let _ = epoch.reset_idle();
      let _ = epoch.try_reset_all();
      let _ = epoch.stats();
      let _ = epoch.take_diagnostics();
      let _ = epoch.purge(PurgeMode::ToPool);
      let _ = TlsHybridNoMetrics::try_destroy();
    }
    if TlsHybridDetailed::init(opts).is_ok() {
      let handle = TlsHybridDetailed::new();
      let epoch = handle.epoch();
      if let Ok(p) = handle.allocate_zeroed(l1) {
        acc = acc.wrapping_add(p.len());
        let (p, cur) = if l2.size() >= l1.size() {
          // SAFETY: p is live and fits l1.
          match unsafe { epoch.grow_zeroed(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        } else {
          // SAFETY: p is live and fits l1.
          match unsafe { epoch.shrink(p.cast(), l1, l2) } {
            Ok(next) => (next, l2),
            Err(_) => (p, l1),
          }
        };
        // SAFETY: p is live and fits cur.
        unsafe { handle.deallocate(p.cast(), cur) };
      }
      let _ = TlsHybridDetailed::purge(PurgeMode::ReleasePhysical);
      let _ = TlsHybridDetailed::try_destroy();
    }
    acc
  }
}

fn main() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 64 * 1024];
  let _ = black_box(exercise_local_external_no_metrics(
    black_box(&mut storage),
    black_box(64),
    black_box(256),
    black_box(16),
  ));
  let _ = black_box(exercise_local_external_detailed(
    black_box(&mut storage),
    black_box(128),
    black_box(64),
    black_box(8),
  ));
  let _ = black_box(exercise_local_owned_fallback(
    black_box(64),
    black_box(512),
    black_box(16),
  ));
  let _ = black_box(exercise_local_mmap(black_box(128), black_box(8)));
  let _ = black_box(exercise_tlsf_external_no_metrics(
    black_box(&mut storage),
    black_box(64),
    black_box(256),
    black_box(64),
  ));
  let _ = black_box(exercise_tlsf_external_detailed(
    black_box(&mut storage),
    black_box(128),
    black_box(64),
    black_box(16),
  ));
  let _ = black_box(exercise_tlsf_owned_fallback(
    black_box(64),
    black_box(512),
    black_box(64),
  ));
  let _ = black_box(exercise_tlsf_mmap(black_box(128), black_box(64)));
  let _ = black_box(exercise_slab_external_freelist_no_metrics(
    black_box(&mut storage),
    black_box(64),
    black_box(256),
    black_box(16),
  ));
  let _ = black_box(exercise_slab_external_bitmap_detailed(
    black_box(&mut storage),
    black_box(128),
    black_box(64),
    black_box(16),
  ));
  let _ = black_box(exercise_slab_owned_fallback(
    black_box(64),
    black_box(512),
    black_box(16),
  ));
  let _ = black_box(exercise_slab_mmap(black_box(128), black_box(16)));
  let _ = black_box(exercise_composite_external(
    black_box(&mut storage),
    black_box(64),
    black_box(8192),
    black_box(16),
  ));
  let _ = black_box(exercise_hybrid_owned_fallback(
    black_box(64),
    black_box(65_536),
    black_box(64),
  ));

  #[cfg(all(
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
  {
    let _ = black_box(tls_shims::exercise_tls_no_metrics(
      black_box(64),
      black_box(256),
      black_box(16),
    ));
    let _ = black_box(tls_shims::exercise_tls_detailed(
      black_box(64),
      black_box(256),
      black_box(16),
    ));
    let _ = black_box(tls_shims::exercise_tls_tlsf_no_metrics(
      black_box(64),
      black_box(256),
      black_box(64),
    ));
    let _ = black_box(tls_shims::exercise_tls_tlsf_detailed(
      black_box(64),
      black_box(256),
      black_box(64),
    ));
    let _ = black_box(tls_shims::exercise_tls_slab_no_metrics(
      black_box(64),
      black_box(256),
      black_box(16),
    ));
    let _ = black_box(tls_shims::exercise_tls_slab_detailed(
      black_box(64),
      black_box(256),
      black_box(16),
    ));
    let _ = black_box(tls_shims::exercise_tls_hybrid_dual_view(
      black_box(64),
      black_box(65_536),
      black_box(64),
    ));
  }

  #[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
  {
    let _ = black_box(exercise_sync_external_init_destroy(black_box(&mut storage)));
    let _ = black_box(exercise_sync_external_alloc_dealloc(
      black_box(&mut storage),
      black_box(64),
      black_box(16),
    ));
    let _ = black_box(exercise_sync_external_resize(
      black_box(&mut storage),
      black_box(64),
      black_box(256),
      black_box(16),
    ));
    let _ = black_box(exercise_sync_external_epoch(
      black_box(&mut storage),
      black_box(64),
      black_box(16),
    ));
    let _ = black_box(exercise_sync_external_control_stats_purge(black_box(
      &mut storage,
    )));
    let _ = black_box(exercise_sync_hybrid_owned_fallback_detailed(
      black_box(64),
      black_box(8192),
      black_box(16),
    ));
  }
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
type SyncHybridShim<'a> = SyncHybridArena<
  'a,
  12,
  11,
  Small4KClasses,
  IntrusiveFreelist,
  DefaultTlsfProfile,
  true,
  true,
  ReturnError,
  NoMetrics,
>;

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[inline]
fn sync_external_opts() -> Options {
  Options::new()
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
    .with_sync(SyncOptions::new().with_max_shards(2))
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_sync_external_init_destroy(buf: &mut [MaybeUninit<u8>]) -> usize {
  if let Ok(arena) = SyncHybridShim::try_from_slice(buf, sync_external_opts()) {
    let _ = arena.try_destroy();
    1
  } else {
    0
  }
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_sync_external_alloc_dealloc(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(arena) = SyncHybridShim::try_from_slice(buf, sync_external_opts()) {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: `p` is live and fits `l1`.
      unsafe { arena.deallocate(p.cast(), l1) };
    }
    let _ = arena.try_destroy();
  }
  acc
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_sync_external_resize(
  buf: &mut [MaybeUninit<u8>],
  sz1: usize,
  sz2: usize,
  align: usize,
) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(arena) = SyncHybridShim::try_from_slice(buf, sync_external_opts()) {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      let (p, cur) = if l2.size() >= l1.size() {
        // SAFETY: `p` is live and fits `l1`.
        match unsafe { arena.grow(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      } else {
        // SAFETY: `p` is live and fits `l1`.
        match unsafe { arena.shrink(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      };
      // SAFETY: `p` is live and fits `cur`.
      unsafe { arena.deallocate(p.cast(), cur) };
    }
    let _ = arena.try_destroy();
  }
  acc
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_sync_external_epoch(buf: &mut [MaybeUninit<u8>], sz1: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let mut acc = 0usize;
  if let Ok(arena) = SyncHybridShim::try_from_slice(buf, sync_external_opts()) {
    let view = arena.epoch();
    if let Ok(p) = view.allocate_zeroed(l1) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: `p` is live and fits `l1`.
      unsafe { view.deallocate(p.cast(), l1) };
    }
    arena.advance_epoch();
    arena.reset_idle();
    let _ = arena.try_reset_all();
    let _ = arena.try_destroy();
  }
  acc
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_sync_external_control_stats_purge(buf: &mut [MaybeUninit<u8>]) -> usize {
  let mut acc = 0usize;
  if let Ok(arena) = SyncHybridShim::try_from_slice(buf, sync_external_opts()) {
    acc = acc.wrapping_add(arena.set_slab_empty_page_cache_limit(1));
    acc = acc.wrapping_add(arena.set_tlsf_empty_span_cache_limit(1));
    acc = acc.wrapping_add(arena.stats().pool().usable_window_bytes());
    acc = acc.wrapping_add(arena.take_diagnostics().scavenge_calls() as usize);
    acc = acc.wrapping_add(arena.purge(PurgeMode::ToPool).returned_to_pool_bytes());
    let _ = arena.try_destroy();
  }
  acc
}

#[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn exercise_sync_hybrid_owned_fallback_detailed(sz1: usize, sz2: usize, align: usize) -> usize {
  let Ok(l1) = Layout::from_size_align(sz1, align) else {
    return 0;
  };
  let Ok(l2) = Layout::from_size_align(sz2, align) else {
    return 0;
  };
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(256 * 1024)
        .with_zero_on_free(true),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(8192)
        .with_huge_direct_threshold(16 * 1024),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  let mut acc = 0usize;
  if let Ok(arena) = SyncSlabArena::<
    12,
    11,
    Small4KClasses,
    BitmapTracker,
    FallbackGlobal,
    DetailedMetrics,
  >::try_new(opts)
  {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: `p` is live with `l1`.
      unsafe { arena.deallocate(p.cast(), l1) };
    }
    acc = acc.wrapping_add(arena.stats().total_live_allocs());
    let _ = arena.try_destroy();
  }

  if let Ok(arena) =
    SyncTlsfArena::<12, DefaultTlsfProfile, FallbackGlobal, DetailedMetrics>::try_new(opts)
  {
    if let Ok(p) = arena.allocate_zeroed(l1) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: `p` is live with `l1`.
      unsafe { arena.deallocate(p.cast(), l1) };
    }
    acc = acc.wrapping_add(arena.purge(PurgeMode::ReleasePhysical).scanned_free_bytes());
    let _ = arena.try_destroy();
  }

  if let Ok(arena) =
    SyncEpochArena::<12, true, true, FallbackGlobal, DetailedMetrics>::try_new(opts)
  {
    if let Ok(p) = arena.allocate(l1) {
      acc = acc.wrapping_add(p.len());
      // SAFETY: `p` is live with `l1`.
      unsafe { arena.deallocate(p.cast(), l1) };
    }
    arena.advance_epoch();
    arena.reset_idle();
    let _ = arena.try_reset_all();
    let _ = arena.try_destroy();
  }

  if let Ok(arena) = SyncHybridArena::<
    12,
    11,
    Small4KClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    true,
    true,
    FallbackGlobal,
    DetailedMetrics,
  >::try_new(opts)
  {
    if let Ok(p) = arena.allocate(l1) {
      let (p, cur) = if l2.size() >= l1.size() {
        // SAFETY: `p` is live with `l1`.
        match unsafe { arena.grow_zeroed(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      } else {
        // SAFETY: `p` is live with `l1`.
        match unsafe { arena.shrink(p.cast(), l1, l2) } {
          Ok(next) => (next, l2),
          Err(_) => (p, l1),
        }
      };
      acc = acc.wrapping_add(p.len());
      // SAFETY: `p` is live with `cur`.
      unsafe { arena.deallocate(p.cast(), cur) };
    }
    let st = arena.stats();
    acc = acc.wrapping_add(st.total_live_allocs());
    if let Some(m) = st.metrics() {
      acc = acc.wrapping_add(m.alloc_count() as usize);
    }
    let _ = arena.purge(PurgeMode::ReleasePhysical);
    let _ = arena.try_destroy();
  }
  acc
}
