use core::hint::black_box;

#[cfg(not(debug_assertions))]
use no_panic::no_panic;

#[cfg_attr(not(debug_assertions), no_panic)]
#[inline(never)]
fn intentional_panic_shim(flag: bool) -> usize {
  #[cfg(rarena_no_panic_lie)]
  if flag {
    panic!("intentional no-panic negative control");
  }
  usize::from(flag)
}

fn main() {
  let _ = black_box(intentional_panic_shim(black_box(true)));
}
