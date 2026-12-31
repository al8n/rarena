//! A slice has room for one arena at a time.

use core::arena::MaybeUninit;
use rarena_allocator::segment::{SegmentOptions, Segment, LocalSegment};

fn main() {
  let mut memory = [MaybeUninit::uninit(); 4096];
  let one = SegmentOptions::new().in_slice::<Segment<'_>>(&mut memory).unwrap();
  let two = SegmentOptions::new().in_slice::<LocalSegment<'_>>(&mut memory).unwrap();
  drop((one, two));
}
