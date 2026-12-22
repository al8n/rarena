use rarena_allocator::mem::spike::{Config, Hybrid};
struct Mine;
impl Config for Mine {
  type Engines = Hybrid;
}
fn main() {}
