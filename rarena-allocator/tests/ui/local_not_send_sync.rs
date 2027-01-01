//! A local arena stays on its thread, with everything that leads to it.

use rarena_allocator::{
  arena::{Behind, EpochView, Hybrid, LocalHybridArena},
  thread_local_arena,
};

thread_local_arena! { struct Scratch: Hybrid; }

fn send<T: Send>() {}
fn sync<T: Sync>() {}

fn main() {
  send::<LocalHybridArena<'static>>();
  sync::<LocalHybridArena<'static>>();
  send::<EpochView<&LocalHybridArena<'static>>>();
  send::<Scratch>();
  sync::<Scratch>();
  send::<EpochView<Behind<Scratch>>>();
}
