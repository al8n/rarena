use rarena_allocator::mem::{Options, spike::LocalSlabArena};
fn main() {
  let arena = LocalSlabArena::try_new(Options::new()).unwrap();
  let _v: Vec<u8, _> = Vec::new_in(arena.epoch());
}
