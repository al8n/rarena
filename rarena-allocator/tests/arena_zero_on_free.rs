#![cfg(all(feature = "arena", feature = "std"))]

//! With `zero_on_free`, the global allocator finds nothing in the blocks that it gets back.
//!
//! With link-time optimization, the compiler can leave out writes to a block that is freed next. So the
//! job `no-panic` in CI, which has that, runs this test too.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  cell::Cell,
  hint::black_box,
  ptr::NonNull,
};
use std::alloc::System;

use rarena_allocator::arena::{
  Arena, ArenaOptions, BackingKind, EpochOptions, Hybrid, LocalArena, MemoryOptions, Tlsf,
  TlsfOptions,
};

mod support;

use support::config::{Fallback, Pages4K};

/// Looks at the blocks of this file when they come back.
struct Inspector;

/// No other block of the process has this alignment.
const ALIGN: usize = 512;

thread_local! {
  /// How many blocks have come back, and how many of their words were not zero.
  static FOUND: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

// SAFETY: `System` does the work. A block that is resized moves, because the trait's own `realloc` calls
// the two methods here.
unsafe impl GlobalAlloc for Inspector {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    // SAFETY: The caller promises the same.
    unsafe { System.alloc(layout) }
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    if layout.align() == ALIGN {
      let words = ptr.cast::<usize>();
      let written = (0..layout.size() / size_of::<usize>())
        // SAFETY: The block is still there, and the test has written all of it.
        .filter(|&at| unsafe { words.add(at).read_volatile() } != 0)
        .count();
      let (blocks, before) = FOUND.get();
      FOUND.set((blocks + 1, before + written));
    }
    // SAFETY: The caller promises the same.
    unsafe { System.dealloc(ptr, layout) }
  }
}

#[global_allocator]
static GLOBAL: Inspector = Inspector;

/// The region holds none of the blocks.
fn options() -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(64 << 10)
        .with_zero_on_free(true),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4 << 10))
    .with_tlsf(TlsfOptions::new().with_span_size(16 << 10))
}

fn check(arena: impl Allocator) {
  const BYTE: u8 = 0xA5;
  let [short, middle, long] =
    [64 << 10, 96 << 10, 128 << 10].map(|size| Layout::from_size_align(size, ALIGN).unwrap());
  let fill = |block: NonNull<[u8]>| {
    // SAFETY: The block is live.
    unsafe { block.cast::<u8>().write_bytes(BYTE, block.len()) };
    // Zeros follow, so the compiler could leave these bytes out, and then nothing would be left to find.
    black_box(block.cast::<u8>())
  };
  let all = |block: NonNull<[u8]>, from: usize, to: usize, byte: u8| {
    // SAFETY: The block is live, and these bytes have been written.
    let bytes = unsafe { &block.as_ref()[from..to] };
    bytes
      .chunks(64)
      .all(|chunk| chunk == &[byte; 64][..chunk.len()])
  };

  FOUND.set((0, 0));
  // SAFETY: Each block is live with the layout that stands beside it, and the sizes are in order.
  unsafe {
    let block = fill(arena.allocate(middle).unwrap());
    let block = arena.grow(block, middle, long).unwrap();
    assert!(all(block, 0, middle.size(), BYTE));
    let block = arena.shrink(fill(block), long, short).unwrap();
    assert!(all(block, 0, short.size(), BYTE));
    let block = arena.grow_zeroed(fill(block), short, middle).unwrap();
    assert!(all(block, 0, short.size(), BYTE));
    assert!(all(block, short.size(), middle.size(), 0));
    arena.deallocate(fill(block), middle);
  }
  assert_eq!(FOUND.get(), (4, 0));
}

#[test]
fn the_global_allocator_gets_zeros_back() {
  check(LocalArena::<Fallback<Pages4K<Hybrid>>>::try_new(options()).unwrap());
  check(LocalArena::<Fallback<Pages4K<Tlsf>>>::try_new(options()).unwrap());
  check(Arena::<Fallback<Pages4K<Hybrid>>>::try_new(options()).unwrap());
}
