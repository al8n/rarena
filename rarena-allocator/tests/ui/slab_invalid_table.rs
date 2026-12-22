use core::mem::MaybeUninit;
use rarena_allocator::mem::{IntrusiveFreelist, LocalSlabArena, Options, SizeClassTable};

struct BadClasses;
impl SizeClassTable for BadClasses {
  const SLOTS: &'static [usize] = &[64, 1024];
}

fn main() {
  let mut buf = [MaybeUninit::<u8>::uninit(); 16 * 1024];
  let _ = LocalSlabArena::<BadClasses, IntrusiveFreelist, 12, 11>::try_from_slice(
    &mut buf,
    Options::new(),
  );
}
