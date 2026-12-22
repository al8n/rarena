use rarena_allocator::mem::{
  NoMetrics,
  spike::{Config, Hybrid, thread_local_arena},
};
struct Mine;
impl Config for Mine {
  type Engines = Hybrid;
  type Metrics = NoMetrics;
}
thread_local_arena!(pub struct Scratch: Mine;);
fn main() {}
