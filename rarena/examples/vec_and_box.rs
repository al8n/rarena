//! Using standard `Vec` and `Box` inside `rarena::mem` arenas.
//!
//! Run with:
//! `cargo run -p rarena --example vec_and_box`

use std::{sync::Arc, thread};

use rarena::mem::{LocalHybridArena, Options, SyncHybridArena};

fn main() {
  // Single-threaded arena: reserves 64 MiB of virtual address space by default;
  // the OS commits physical pages only as blocks are used.
  let arena = LocalHybridArena::try_new(Options::new()).expect("create local arena");

  let mut items = Vec::new_in(&arena);
  for i in 0..128u32 {
    items.push(i * i);
  }
  let boxed = Box::new_in([42u64; 16], &arena);

  assert!(arena.contains(items.as_ptr().cast()));
  assert!(arena.contains(Box::as_ptr(&boxed).cast()));
  assert_eq!(arena.stats().region_live_allocs(), 2);

  println!(
    "local arena: {} items in Vec, boxed[0]={}, live allocs={}",
    items.len(),
    boxed[0],
    arena.stats().region_live_allocs(),
  );

  drop(boxed);
  drop(items);
  assert_eq!(arena.stats().region_live_allocs(), 0);
  arena.try_destroy().expect("no live allocations remain");

  // Shared arena: wrapping in `Arc` lets `Box` and `Vec` move across threads.
  let shared = Arc::new(SyncHybridArena::try_new(Options::new()).expect("create sync arena"));

  let payload = Box::new_in([7u8; 4096], Arc::clone(&shared));
  let mut log = Vec::new_in(Arc::clone(&shared));
  log.push("allocated on main thread");

  let worker = thread::spawn(move || {
    assert_eq!(payload[0], 7);
    assert_eq!(payload[4095], 7);
    log.push("extended on worker thread");
    log.len()
  });

  let len = worker.join().expect("worker finished");
  assert_eq!(len, 2);
  assert_eq!(shared.stats().region_live_allocs(), 0);
  println!("shared arena: worker finished ({len} log entries), live allocs=0");
}
