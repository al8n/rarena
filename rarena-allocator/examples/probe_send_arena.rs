use rarena_allocator::mem::{Options, spike::LocalHybridArena};
fn main() {
  let arena = LocalHybridArena::try_new(Options::new()).unwrap();
  std::thread::spawn(move || drop(arena));
}
