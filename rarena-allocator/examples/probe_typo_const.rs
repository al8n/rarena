use rarena_allocator::mem::{
  NoMetrics,
  spike::{Config, Slab},
};
struct Mine;
impl Config for Mine {
  type Engines = Slab;
  type Metrics = NoMetrics;
  const SIZE_CLASS: &'static [usize] = &[64, 8192];
}
fn main() {}
