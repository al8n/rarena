use super::*;

#[test]
fn a_unit_reaches_the_end_of_the_region() {
  assert_eq!(unit_shift(1), 3);
  #[cfg(target_pointer_width = "64")]
  for (len, shift) in [
    (32 << 30, 3),
    ((32 << 30) + 1, 4),
    (64 << 30, 4),
    ((64 << 30) + 1, 5),
    (16 << 40, 12),
  ] {
    assert_eq!(unit_shift(len), shift, "{len}");
    let last = (len - 1) >> shift;
    assert!(u32::try_from(last).is_ok(), "{len}");
  }
}

#[test]
fn a_slot_has_room_for_as_many_names_as_fit() {
  let head = size_of::<Head>();
  for size in (0..=8192).step_by(8) {
    let names = room(size, 3);
    if size < LEAST {
      assert_eq!(names, 0);
      continue;
    }
    assert!(names == MOST || names == (size - head) / 4, "{size}");
    assert!((1..=MOST).contains(&names) && len(names) <= size, "{size}");
  }
  // The slots of 56 bytes do not all begin at a multiple of 16.
  assert_eq!((room(56, 4), room(56, 3)), (0, (56 - head) / 4));
  assert_eq!((room(64, 6), room(96, 6)), ((64 - head) / 4, 0));
  #[cfg(all(target_pointer_width = "64", not(loom)))]
  assert_eq!(
    [48, 64, 128, 160].map(|size| room(size, 3)),
    [8, 12, 28, 31]
  );
}

/// The longer the region, the longer the units, and the fewer slots begin at one. The others go home one behind the
/// other, as those do that are too short for a list.
#[cfg(all(feature = "std", not(loom)))]
#[test]
fn blocks_come_home_in_every_unit() {
  use core::alloc::{Allocator, Layout};
  use std::{thread, vec::Vec};

  use crate::arena::{
    Arena, ArenaOptions, BackingKind, Config, MemoryOptions, PurgeMode, Slab, SyncOptions,
  };

  struct Block(NonNull<u8>);

  // SAFETY: Whoever has the block owns its memory.
  unsafe impl Send for Block {}

  let memory = MemoryOptions::new()
    .with_backing(BackingKind::AlignedHeap)
    .with_virtual_capacity(4 << 20);
  let opts = ArenaOptions::new()
    .with_memory(memory)
    .with_sync(SyncOptions::new().with_max_shards(2));
  for unit_shift in [3, 4, 5, 8, 12] {
    let mut arena = Arena::<Slab>::try_new(opts).unwrap();
    // As if the region had `1 << (32 + unit_shift)` bytes.
    arena.cell.unit_shift = unit_shift;
    let fresh = arena.stats().pool().free_granules();
    let (step, count) = if cfg!(miri) { (5, 5) } else { (1, 70) };
    for &size in <Slab as Config>::SIZE_CLASSES.iter().step_by(step) {
      let layout = Layout::from_size_align(size, 8).unwrap();
      let taken = || Block(arena.allocate(layout).unwrap().cast());
      // SAFETY: Each block goes once.
      let free = |block: Block| unsafe { arena.deallocate(block.0, layout) };
      let blocks: Vec<_> = (0..count).map(|_| taken()).collect();
      thread::scope(|scope| {
        let other = scope.spawn(|| {
          // With a shard, the thread has drawers.
          free(taken());
          blocks.into_iter().for_each(free);
        });
        // The end of the scope does not wait until the thread has given its shard up.
        other.join().unwrap();
      });
    }
    let _ = arena.purge(PurgeMode::ToPool);
    assert_eq!(arena.cell.verify_invariants(), 0, "{unit_shift}");
    assert_eq!(arena.stats().region_live_allocs(), 0, "{unit_shift}");
    assert_eq!(arena.stats().pool().free_granules(), fresh, "{unit_shift}");
  }
}
