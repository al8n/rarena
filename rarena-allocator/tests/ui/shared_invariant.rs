//! The lifetime of a shared arena can be neither longer nor shorter than that of its slice.

use rarena_allocator::mem::{EpochView, SyncHybridArena};

fn shorter<'a, 'b: 'a>(arena: SyncHybridArena<'b>) -> SyncHybridArena<'a> {
  arena
}

fn shorter_view<'r, 'a, 'b: 'a>(
  view: EpochView<&'r SyncHybridArena<'b>>,
) -> EpochView<&'r SyncHybridArena<'a>> {
  view
}

fn main() {}
