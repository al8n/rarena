#![no_std]
#![no_main]

use core::{
  alloc::{Allocator, Layout},
  hint::black_box,
  mem::MaybeUninit,
  panic::PanicInfo,
};

use rarena_allocator::arena::{
  Config, Epoch, EpochOptions, Hybrid, LocalArena, LocalTlsfArena, NoMetrics, ArenaOptions, PurgeMode,
  Slab, TlsfOptions,
};

/// Granules of 4 KiB, and size classes that fit into them.
const CLASSES: &[usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];

macro_rules! bare_metal {
  ($($name:ident: $engines:ty;)*) => {$(
    struct $name;
    impl Config for $name {
      type Engines = $engines;
      type Metrics = NoMetrics;
      const GRANULE_SHIFT: u32 = 12;
      const SIZE_CLASSES: &'static [usize] = CLASSES;
    }
  )*};
}

bare_metal! {
  SmallEpoch: Epoch;
  SmallSlab: Slab;
  SmallHybrid: Hybrid;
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
  let opts = ArenaOptions::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
  if let Ok(arena) = LocalArena::<SmallEpoch>::try_from_slice(black_box(&mut backing), opts) {
    if let Ok(layout) = Layout::from_size_align(64, 8)
      && let Ok(block) = arena.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { arena.deallocate(block.cast(), layout) };
    }
    arena.advance_epoch();
    arena.reset_idle_epochs();
    let _ = black_box(arena.try_reset_epochs());
    let _ = black_box(arena.stats());
    let _ = black_box(arena.purge(PurgeMode::ToPool));
  }
  if let Ok(tlsf) = LocalTlsfArena::try_from_slice(black_box(&mut backing), ArenaOptions::new()) {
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
  if let Ok(slab) =
    LocalArena::<SmallSlab>::try_from_slice(black_box(&mut backing), ArenaOptions::new())
  {
    if let Ok(layout) = Layout::from_size_align(64, 8)
      && let Ok(block) = slab.allocate(layout)
    {
      let _ = black_box(block.len());
      // SAFETY: block is live and matches layout.
      unsafe { slab.deallocate(block.cast(), layout) };
    }
    let _ = black_box(slab.set_slab_empty_page_cache_limit(1));
    let _ = black_box(slab.stats());
    let _ = black_box(slab.purge(PurgeMode::ToPool));
  }
  let hyb_opts = ArenaOptions::new()
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    );
  if let Ok(hybrid) = LocalArena::<SmallHybrid>::try_from_slice(black_box(&mut backing), hyb_opts) {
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
    hybrid.advance_epoch();
    let _ = black_box(hybrid.stats());
    let _ = black_box(hybrid.purge(PurgeMode::ToPool));
  }
  loop {
    core::hint::spin_loop();
  }
}
