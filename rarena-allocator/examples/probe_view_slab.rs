use rarena_allocator::mem::{
  Options,
  spike::{EpochView, LocalSlabArena},
};
use std::rc::Rc;
fn main() {
  let arena = Rc::new(LocalSlabArena::try_new(Options::new()).unwrap());
  let _v: Vec<u8, _> = Vec::new_in(EpochView::new(arena));
}
