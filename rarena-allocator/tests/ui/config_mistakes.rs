//! What can go wrong in a configuration, apart from its values.

use rarena_allocator::arena::{
  Config, DetailedMetrics, Epoch, Hybrid, LocalArena, NoMetrics, ArenaOptions, Slab,
};

struct NoMetricsNamed;
impl Config for NoMetricsNamed {
  type Engines = Hybrid;
}

struct TwoEngines;
impl Config for TwoEngines {
  type Engines = (Slab, Epoch);
  type Metrics = NoMetrics;
}

struct Misspelled;
impl Config for Misspelled {
  type Engines = Slab;
  type Metrics = DetailedMetrics;
  const SIZE_CLASS: &'static [usize] = &[64];
}

struct NoConfig;

fn main() {
  LocalArena::<NoConfig>::try_new(ArenaOptions::new());
}
