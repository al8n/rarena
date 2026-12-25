//! Only an arena with an epoch engine has an epoch view.

use rarena_allocator::{
  mem::{EpochView, LocalSlabArena, Options, SlabTlsf, SyncTlsfArena},
  static_arena, thread_local_arena,
};
use std::rc::Rc;

thread_local_arena! { struct Scratch: SlabTlsf; }
static_arena! { struct Shared: SlabTlsf; }

fn main() {
  let local = LocalSlabArena::try_new(Options::new()).unwrap();
  local.epoch();
  local.try_reset_epochs().unwrap();
  EpochView::new(Rc::new(local));
  SyncTlsfArena::try_new(Options::new()).unwrap().epoch();
  Scratch.epoch();
  Shared.epoch();
}
