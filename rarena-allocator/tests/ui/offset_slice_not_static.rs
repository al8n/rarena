//! An arena cannot say that it lives longer than its slice.

use core::mem::MaybeUninit;
use rarena_allocator::offset::{Error, Options, sync, unsync};

fn lent(memory: &mut [MaybeUninit<u8>]) -> Result<unsync::Arena<'static>, Error> {
  Options::new().in_slice(memory)
}

fn main() {
  let mut memory = [MaybeUninit::uninit(); 4096];
  let arena = Options::new().in_slice::<sync::Arena<'static>>(&mut memory);
  drop(arena);
  drop(lent(&mut memory));
}
