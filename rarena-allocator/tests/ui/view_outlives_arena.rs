//! The epoch view borrows the arena.

use rarena_allocator::arena::{EpochView, LocalHybridArena, ArenaOptions};

fn view<'a>() -> EpochView<&'a LocalHybridArena<'static>> {
  let arena = LocalHybridArena::try_new(ArenaOptions::new()).unwrap();
  arena.epoch()
}

fn main() {
  view();
}
