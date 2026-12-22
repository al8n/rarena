use rarena_allocator::mem::{Options, spike::LocalArena};
struct Mine;
fn main() {
  let _ = LocalArena::<Mine>::try_new(Options::new());
}
