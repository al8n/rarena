//! An `Rc` or an `Arc` of an arena does not outlive the slice that the arena has borrowed.

use core::mem::MaybeUninit;
use rarena_allocator::mem::{EpochView, LocalHybridArena, Options, SyncHybridArena};
use std::{rc::Rc, sync::Arc};

fn main() {
  let local = {
    let mut buf = vec![MaybeUninit::uninit(); 8 << 20];
    let arena = LocalHybridArena::try_from_slice(&mut buf, Options::new()).unwrap();
    EpochView::new(Rc::new(arena))
  };
  let shared = {
    let mut buf = vec![MaybeUninit::uninit(); 8 << 20];
    Arc::new(SyncHybridArena::try_from_slice(&mut buf, Options::new()).unwrap())
  };
  drop((local, shared));
}
