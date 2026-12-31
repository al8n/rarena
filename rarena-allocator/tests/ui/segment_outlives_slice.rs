//! Nothing with a handle of an arena outlives the slice that the arena has borrowed.

use core::{arena::MaybeUninit, num::NonZeroU32};
use rarena_allocator::segment::{AnySegment, SegmentOptions, Segment, LocalSegment};

fn main() {
  let arena = {
    let mut memory = [MaybeUninit::uninit(); 4096];
    SegmentOptions::new().in_slice::<Segment<'_>>(&mut memory).unwrap()
  };
  let bytes = {
    let mut memory = [MaybeUninit::uninit(); 4096];
    let arena = SegmentOptions::new().in_slice::<Segment<'_>>(&mut memory).unwrap();
    arena.alloc_bytes_owned(8).unwrap()
  };
  let value = {
    let mut memory = [MaybeUninit::uninit(); 4096];
    let arena = SegmentOptions::new().in_slice::<LocalSegment<'_>>(&mut memory).unwrap();
    unsafe { arena.alloc_owned::<u64>() }.unwrap()
  };
  let sub_bump = {
    let mut memory = [MaybeUninit::uninit(); 4096];
    let arena = SegmentOptions::new().in_slice::<LocalSegment<'_>>(&mut memory).unwrap();
    arena.sub_bump_owned(NonZeroU32::new(64).unwrap()).unwrap()
  };
  drop((arena, bytes, value, sub_bump));
}
