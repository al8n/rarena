//! A thread that nobody waits for cannot use an arena in a borrowed slice.

use core::mem::MaybeUninit;
use rarena_allocator::mem::{Options, SyncHybridArena};
use std::sync::Arc;

fn main() {
  let mut buf = vec![MaybeUninit::uninit(); 8 << 20];
  let arena = Arc::new(SyncHybridArena::try_from_slice(&mut buf, Options::new()).unwrap());
  std::thread::spawn(move || arena.stats());
}
