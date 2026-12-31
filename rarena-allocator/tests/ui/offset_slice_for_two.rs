//! A slice has room for one arena at a time.

use core::mem::MaybeUninit;
use rarena_allocator::offset::{Options, sync, unsync};

fn main() {
  let mut memory = [MaybeUninit::uninit(); 4096];
  let one = Options::new().in_slice::<sync::Arena<'_>>(&mut memory).unwrap();
  let two = Options::new().in_slice::<unsync::Arena<'_>>(&mut memory).unwrap();
  drop((one, two));
}
