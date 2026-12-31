//! Only an arena with an epoch engine has an epoch view.

use rarena_allocator::{
  arena::{EpochView, LocalSlabArena, ArenaOptions, SlabTlsf, TlsfArena},
  static_arena, thread_local_arena,
};
use std::rc::Rc;

thread_local_arena! { struct Scratch: SlabTlsf; }
static_arena! { struct Shared: SlabTlsf; }

fn main() {
  let local = LocalSlabArena::try_new(ArenaOptions::new()).unwrap();
  local.epoch();
  local.try_reset_epochs().unwrap();
  EpochView::new(Rc::new(local));
  TlsfArena::try_new(ArenaOptions::new()).unwrap().epoch();
  Scratch.epoch();
  Shared.epoch();
}
