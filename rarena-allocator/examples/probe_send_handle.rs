use rarena_allocator::mem::{
  Options,
  spike::{ArenaHandle, Hybrid, thread_local_arena},
};
thread_local_arena!(struct Scratch: Hybrid;);
fn main() {
  Scratch.init(Options::new()).unwrap();
  let v: Vec<u8, Scratch> = Vec::new_in(Scratch);
  std::thread::spawn(move || drop(v));
}
