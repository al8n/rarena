use rarena_allocator::mem::{Options, spike::LocalHybridArena};
fn main() {
  let v = {
    let arena = LocalHybridArena::try_new(Options::new()).unwrap();
    let mut v = Vec::new_in(&arena);
    v.push(1u8);
    v
  };
  drop(v);
}
