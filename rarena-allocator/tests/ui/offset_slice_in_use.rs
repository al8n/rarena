//! Nobody reads the slice while a handle of its arena is there.

use core::mem::MaybeUninit;
use rarena_allocator::offset::{Options, sync, unsync};

fn main() {
  let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
  let arena = Options::new().in_slice::<sync::Arena<'_>>(&mut memory).unwrap();
  let handle = arena.clone();
  drop(arena);
  let first = memory.first();
  drop((first, handle));

  // An arena that is not used any more still ends at the end of its scope.
  let _arena = Options::new().in_slice::<unsync::Arena<'_>>(&mut memory).unwrap();
  let first = memory.first();
  drop(first);
}
