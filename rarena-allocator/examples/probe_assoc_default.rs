trait Config {
  type Metrics = u32;
}
struct Mine;
impl Config for Mine {}
fn main() {}
