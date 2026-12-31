//! Nobody reads the slice while a handle of its arena is there.

use core::arena::MaybeUninit;
use rarena_allocator::segment::{SegmentOptions, Segment, LocalSegment};

fn main() {
  let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
  let arena = SegmentOptions::new().in_slice::<Segment<'_>>(&mut memory).unwrap();
  let handle = arena.clone();
  drop(arena);
  let first = memory.first();
  drop((first, handle));

  // An arena that is not used any more still ends at the end of its scope.
  let _arena = SegmentOptions::new().in_slice::<LocalSegment<'_>>(&mut memory).unwrap();
  let first = memory.first();
  drop(first);
}
