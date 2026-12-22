#![no_std]
#![no_main]

use core::{
  alloc::{Allocator, Layout},
  hint::black_box,
  mem::MaybeUninit,
  panic::PanicInfo,
};

use rarena_allocator::mem::{
  BitmapTracker, DefaultTlsfProfile, EpochOptions, IntrusiveFreelist, LocalEpochArena,
  LocalHybridArena, LocalSlabArena, LocalTlsfArena, NoMetrics, Options, PurgeMode, ReturnError,
  SizeClassTable, TlsfOptions,
};

struct BareMetalSlabClasses;
impl SizeClassTable for BareMetalSlabClasses {
  const SLOTS: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
}

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
  loop {
    core::hint::spin_loop();
  }
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
  let mut backing = [MaybeUninit::<u8>::uninit(); 36 * 1024];
  let opts = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
  if let Ok(arena) = LocalEpochArena::<12, true, true, ReturnError, NoMetrics>::try_from_slice(
    black_box(&mut backing),
    opts,
  ) {
    if let Ok(layout) = Layout::from_size_align(64, 8)
      && let Ok(block) = arena.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { arena.deallocate(block.cast(), layout) };
    }
    let _ = black_box(arena.advance_epoch());
    let _ = black_box(arena.reset_idle());
    let _ = black_box(arena.try_reset_all());
    let _ = black_box(arena.stats());
    let _ = black_box(arena.purge(PurgeMode::ToPool));
  }
  if let Ok(tlsf) = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
    black_box(&mut backing),
    Options::new(),
  ) {
    if let Ok(layout) = Layout::from_size_align(64, 16)
      && let Ok(block) = tlsf.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { tlsf.deallocate(block.cast(), layout) };
    }
    let _ = black_box(tlsf.stats());
    let _ = black_box(tlsf.purge(PurgeMode::ToPool));
  }
  if let Ok(slab_fl) =
    LocalSlabArena::<BareMetalSlabClasses, IntrusiveFreelist, 12, 11, ReturnError, NoMetrics>::try_from_slice(
      black_box(&mut backing),
      Options::new(),
    )
  {
    if let Ok(layout) = Layout::from_size_align(64, 8)
      && let Ok(block) = slab_fl.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { slab_fl.deallocate(block.cast(), layout) };
    }
    let _ = black_box(slab_fl.set_slab_empty_page_cache_limit(1));
    let _ = black_box(slab_fl.stats());
    let _ = black_box(slab_fl.purge(PurgeMode::ToPool));
  }
  if let Ok(slab_bm) =
    LocalSlabArena::<BareMetalSlabClasses, BitmapTracker, 12, 11, ReturnError, NoMetrics>::try_from_slice(
      black_box(&mut backing),
      Options::new(),
    )
  {
    if let Ok(layout) = Layout::from_size_align(64, 8)
      && let Ok(block) = slab_bm.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { slab_bm.deallocate(block.cast(), layout) };
    }
    let _ = black_box(slab_bm.stats());
    let _ = black_box(slab_bm.purge(PurgeMode::ToPool));
  }
  let hyb_opts = Options::new()
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    );
  if let Ok(hybrid) = LocalHybridArena::<
    BareMetalSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    12,
    11,
    true,
    true,
    ReturnError,
    NoMetrics,
  >::try_from_slice(black_box(&mut backing), hyb_opts)
  {
    if let Ok(layout) = Layout::from_size_align(64, 8)
      && let Ok(block) = hybrid.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { hybrid.epoch().deallocate(block.cast(), layout) };
    }
    if let Ok(layout) = Layout::from_size_align(8192, 4096)
      && let Ok(block) = hybrid.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { hybrid.deallocate(block.cast(), layout) };
    }
    let _ = black_box(hybrid.set_slab_empty_page_cache_limit(1));
    let _ = black_box(hybrid.set_tlsf_empty_span_cache_limit(1));
    let _ = black_box(hybrid.advance_epoch());
    let _ = black_box(hybrid.stats());
    let _ = black_box(hybrid.purge(PurgeMode::ToPool));
  }
  loop {
    core::hint::spin_loop();
  }
}
