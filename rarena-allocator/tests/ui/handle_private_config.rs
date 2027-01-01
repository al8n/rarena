//! A public handle needs a public configuration, because its arena names it.

use rarena_allocator::{
  arena::{Config, Hybrid, NoMetrics},
  static_arena,
};

mod handles {
  use super::*;

  struct Private;
  impl Config for Private {
    type Engines = Hybrid;
    type Metrics = NoMetrics;
  }

  static_arena! { pub struct Public: Private; }
}

fn main() {
  handles::Public.get();
}
