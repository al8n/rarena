use rarena_allocator::mem::{
  NoMetrics,
  spike::{Config, Epoch, Slab},
};
struct Mine;
impl Config for Mine {
  type Engines = (Slab, Epoch);
  type Metrics = NoMetrics;
}
fn main() {}
