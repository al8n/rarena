//! An `Rc` or an `Arc` of an arena does not outlive the slice that the arena has borrowed.

use core::mem::MaybeUninit;
use rarena_allocator::arena::{EpochView, LocalHybridArena, ArenaOptions, HybridArena};
use std::{rc::Rc, sync::Arc};

fn main() {
  let local = {
    let mut buf = vec![MaybeUninit::uninit(); 8 << 20];
    let arena = LocalHybridArena::try_from_slice(&mut buf, ArenaOptions::new()).unwrap();
    EpochView::new(Rc::new(arena))
  };
  let shared = {
    let mut buf = vec![MaybeUninit::uninit(); 8 << 20];
    Arc::new(HybridArena::try_from_slice(&mut buf, ArenaOptions::new()).unwrap())
  };
  drop((local, shared));
}
