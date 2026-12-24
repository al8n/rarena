//! The epoch view borrows the arena.

use rarena_allocator::mem::{EpochView, LocalHybridArena, Options};

fn view<'a>() -> EpochView<&'a LocalHybridArena<'static>> {
  let arena = LocalHybridArena::try_new(Options::new()).unwrap();
  arena.epoch()
}

fn main() {
  view();
}
