use rarena_allocator::mem::{
  NoMetrics, Options,
  spike::{Config, LocalArena, Slab},
};
struct Mine;
impl Config for Mine {
  type Engines = Slab;
  type Metrics = NoMetrics;
  const SIZE_CLASSES: &'static [usize] = &[64, 48, 8192];
}
fn main() {
  let _ = LocalArena::<Mine>::try_new(Options::new());
}
