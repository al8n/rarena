//! The lifetime of a shared arena can be neither longer nor shorter than that of its slice.

use rarena_allocator::arena::{EpochView, HybridArena};

fn shorter<'a, 'b: 'a>(arena: HybridArena<'b>) -> HybridArena<'a> {
  arena
}

fn shorter_view<'r, 'a, 'b: 'a>(
  view: EpochView<&'r HybridArena<'b>>,
) -> EpochView<&'r HybridArena<'a>> {
  view
}

fn main() {}
