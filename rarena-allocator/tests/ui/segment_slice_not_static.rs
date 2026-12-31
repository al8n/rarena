//! An arena cannot say that it lives longer than its slice.

use core::arena::MaybeUninit;
use rarena_allocator::segment::{Error, SegmentOptions, Segment, LocalSegment};

fn lent(memory: &mut [MaybeUninit<u8>]) -> Result<LocalSegment<'static>, Error> {
  SegmentOptions::new().in_slice(memory)
}

fn main() {
  let mut memory = [MaybeUninit::uninit(); 4096];
  let arena = SegmentOptions::new().in_slice::<Segment<'static>>(&mut memory);
  drop(arena);
  drop(lent(&mut memory));
}
