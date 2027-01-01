//! A wrong value in a configuration appears beside it.

use rarena_allocator::arena::{Config, NoMetrics, Slab, assert_config};

struct Unsorted;
impl Config for Unsorted {
  type Engines = Slab;
  type Metrics = NoMetrics;
  const SIZE_CLASSES: &'static [usize] = &[64, 32, 128];
}

const _: () = assert_config::<Unsorted>();

struct TooLarge;
impl Config for TooLarge {
  type Engines = Slab;
  type Metrics = NoMetrics;
  const GRANULE_SHIFT: u32 = 12;
}

const _: () = assert_config::<TooLarge>();

fn main() {}
