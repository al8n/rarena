//! A thread that nobody waits for cannot use an arena in a borrowed slice.

use core::mem::MaybeUninit;
use rarena_allocator::arena::{ArenaOptions, HybridArena};
use std::sync::Arc;

fn main() {
  let mut buf = vec![MaybeUninit::uninit(); 8 << 20];
  let arena = Arc::new(HybridArena::try_from_slice(&mut buf, ArenaOptions::new()).unwrap());
  std::thread::spawn(move || arena.stats());
}
