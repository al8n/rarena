//! The macros for handles know what to do with a few attributes, and refuse the others.

use rarena_allocator::{arena::Hybrid, thread_local_arena};

thread_local_arena! {
  #[derive(Default)]
  struct Derived: Hybrid;
}

fn main() {}
