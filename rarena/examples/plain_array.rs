//! An arena backed by a plain stack array, using no heap allocation.
//!
//! `LocalTlsfArena::try_from_slice` borrows any `&mut [MaybeUninit<u8>]` without
//! requiring `std` or `alloc`, aligning the usable window inside the slice.
//!
//! Run with:
//! `cargo run -p rarena --no-default-features --features arena --example plain_array`

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
};

use rarena::{ArenaOptions, LocalTlsfArena};

fn main() {
  // Plain array on the stack — no heap, no mmap, no custom alignment wrapper.
  let mut backing = [MaybeUninit::<u8>::uninit(); 4096];

  let arena = LocalTlsfArena::try_from_slice(&mut backing, ArenaOptions::new())
    .expect("create arena over array");

  let small_layout = Layout::from_size_align(64, 8).expect("valid layout");
  let block = arena
    .allocate_zeroed(small_layout)
    .expect("allocate 64 bytes");
  assert!(arena.contains(block.cast::<u8>().as_ptr()));
  assert_eq!(arena.stats().region_live_allocs(), 1);

  // Grow the block in place inside the stack array and write a message into it.
  let grown_layout = Layout::from_size_align(256, 8).expect("valid layout");
  // SAFETY: `block` came from `arena` with `small_layout` and `grown_layout >= small_layout`.
  let grown = unsafe { arena.grow(block.cast(), small_layout, grown_layout) }
    .expect("grow block to 256 bytes");

  let msg = b"allocated from a plain stack array";
  // SAFETY: `grown` has at least `grown_layout.size() >= msg.len()` exclusively owned bytes.
  unsafe {
    let dst = grown.cast::<u8>().as_ptr();
    dst.copy_from_nonoverlapping(msg.as_ptr(), msg.len());
    let stored = core::slice::from_raw_parts(dst, msg.len());
    assert_eq!(stored, msg);
  }

  // SAFETY: `grown` is live in `arena` with `grown_layout`.
  unsafe {
    arena.deallocate(grown.cast(), grown_layout);
  }

  assert_eq!(arena.stats().region_live_allocs(), 0);
  arena
    .try_destroy()
    .expect("all allocations returned before array drops");

  println!("plain_array: allocated, grew, verified, and freed inside 4096-byte stack array");
}
