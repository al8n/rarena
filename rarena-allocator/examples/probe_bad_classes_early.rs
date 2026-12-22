use rarena_allocator::mem::{
  NoMetrics,
  spike::{Config, Slab, assert_config},
};
struct Mine;
impl Config for Mine {
  type Engines = Slab;
  type Metrics = NoMetrics;
  const SIZE_CLASSES: &'static [usize] = &[64, 48, 8192];
}
const _: () = assert_config::<Mine>();
fn main() {}
