use rarena_allocator::mem::{Options, spike::LocalArena};
fn main() {
  let arena = LocalArena::try_new(Options::new()).unwrap();
  let _v: Vec<u8, _> = Vec::new_in(&arena);
}
