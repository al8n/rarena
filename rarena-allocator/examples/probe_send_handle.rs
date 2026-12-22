use rarena_allocator::mem::{
  Options,
  spike::{Hybrid, ThreadArena, thread_arena},
};
thread_arena!(struct Scratch: Hybrid;);
fn main() {
  Scratch.init(Options::new()).unwrap();
  let v: Vec<u8, Scratch> = Vec::new_in(Scratch);
  std::thread::spawn(move || drop(v));
}
