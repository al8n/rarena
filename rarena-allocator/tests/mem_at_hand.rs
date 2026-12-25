#![cfg(all(
  feature = "mem",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]

//! A local arena keeps the blocks of small sizes that were freed last at hand. Nobody sees it but in the
//! statistics: it refuses nothing for them, and nothing of a block reaches the next owner.

use core::{
  alloc::{Allocator, Layout},
  ptr::NonNull,
};

use rarena_allocator::mem::{
  BackingKind, Config, EpochOptions, HasEpoch, HasSlab, Hybrid, LocalArena, MemoryOptions, Options,
  PurgeMode, Slab, SlabEpoch, SlabStats, SlabTlsf, TlsfOptions, losses,
};

mod support;

use support::config::{Bits, ClassList, Classes, Detailed, Pages4K};

fn memory(capacity: usize) -> MemoryOptions {
  MemoryOptions::new()
    .with_backing(BackingKind::AlignedHeap)
    .with_virtual_capacity(capacity)
}

/// No engine takes memory of the pool before it needs some.
fn options(capacity: usize) -> Options {
  Options::new()
    .with_memory(memory(capacity))
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(0),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
}

fn layout(size: usize) -> Layout {
  Layout::from_size_align(size, 8).unwrap()
}

fn slab<C: Config>(arena: &LocalArena<'_, C>) -> SlabStats {
  arena.stats().slab().unwrap()
}

/// So many blocks, each filled with a byte of its own.
fn blocks(arena: &impl Allocator, size: usize, count: usize) -> Vec<NonNull<u8>> {
  (0..count)
    .map(|at| {
      let block = arena.allocate(layout(size)).unwrap().cast::<u8>();
      // SAFETY: The block is new and has this size.
      unsafe { block.write_bytes(at as u8, size) };
      block
    })
    .collect()
}

/// Whether each block has still its own bytes at both ends.
fn are_whole(blocks: &[NonNull<u8>], size: usize) -> bool {
  blocks.iter().enumerate().all(|(at, block)| {
    // SAFETY: The blocks are live, and `blocks` has written all of their bytes.
    unsafe { block.read() == at as u8 && block.add(size - 1).read() == at as u8 }
  })
}

fn free(arena: &impl Allocator, block: NonNull<u8>, layout: Layout) {
  // SAFETY: Each caller frees a live block once, with a layout that fits it.
  unsafe { arena.deallocate(block, layout) };
}

#[test]
fn the_last_block_comes_back_first() {
  struct UpTo16K;
  impl ClassList for UpTo16K {
    const SIZES: &'static [usize] = &[48, 64, 1024, 16_384];
  }

  fn check<C: Config>() {
    let arena = LocalArena::<C>::try_new(options(512 << 10)).unwrap();
    // One that needs no search for its class, one with a larger alignment, and one that is long.
    for (freed, asked) in [
      (layout(40), layout(48)),
      (Layout::from_size_align(60, 64).unwrap(), layout(50)),
      (layout(50), Layout::from_size_align(10, 64).unwrap()),
      (layout(16_000), layout(9_000)),
    ] {
      let [first, second] = [(); 2].map(|()| arena.allocate(freed).unwrap());
      let before = slab(&arena);
      assert_eq!((before.live_slots(), before.cached_slots()), (2, 0));
      free(&arena, first.cast(), freed);
      free(&arena, second.cast(), freed);
      let after = slab(&arena);
      assert_eq!((after.live_slots(), after.live_slot_bytes()), (0, 0));
      assert_eq!(after.cached_slots(), 2);
      assert_eq!(after.cached_slot_bytes(), 2 * first.len());
      assert_eq!(arena.stats().region_live_allocs(), 0);

      let again = [(); 2].map(|()| arena.allocate(asked).unwrap());
      assert_eq!(again, [second, first]);
      for block in again {
        free(&arena, block.cast(), asked);
      }
      arena.purge(PurgeMode::ToPool);
      assert_eq!(slab(&arena).cached_slots(), 0);
    }
  }
  check::<Classes<Slab, UpTo16K>>();
  check::<Bits<Classes<Hybrid, UpTo16K>>>();
}

#[test]
fn a_purge_gives_back_what_lies_at_hand() {
  fn check<C: Config<Engines: HasSlab>>() {
    let arena = LocalArena::<C>::try_new(options(256 << 10)).unwrap();
    let fresh = arena.stats().pool().free_granules();
    // Of each size fewer than stay at hand. So every page has blocks at hand and no others.
    let sizes = [8, 16, 32, 64, 128, 256];
    for size in sizes {
      for block in blocks(&arena, size, 5) {
        free(&arena, block, layout(size));
      }
    }
    let stats = arena.stats();
    assert_eq!(stats.region_live_allocs(), 0);
    let slab = stats.slab().unwrap();
    assert_eq!(slab.cached_slots(), 5 * sizes.len());
    assert_eq!(slab.cached_slot_bytes(), 5 * sizes.iter().sum::<usize>());
    assert_eq!((slab.partial_pages(), slab.empty_cached_pages()), (6, 0));

    // The engine may keep no empty page here. So the drawers are what gives the pages back.
    arena.set_slab_empty_page_cache_limit(0);
    let report = arena.purge(PurgeMode::ToPool);
    assert_eq!(report.returned_to_pool_bytes(), 6 * 4096);
    assert_eq!(arena.stats().pool().free_granules(), fresh);
    assert_eq!(arena.purge(PurgeMode::ToPool).returned_to_pool_bytes(), 0);
  }
  check::<Pages4K<Slab>>();
  check::<Bits<Pages4K<Hybrid>>>();
}

/// The blocks at hand can keep every page of a size class from getting empty. When very many are freed at
/// once, they do not.
#[test]
fn after_many_frees_no_page_is_in_use() {
  let (count, capacity) = if cfg!(miri) {
    (100, 256 << 10)
  } else {
    (10_000, 16 << 20)
  };
  for order in ["the last one first", "the first one first", "random"] {
    let arena = LocalArena::<Pages4K<Slab>>::try_new(options(capacity)).unwrap();
    for size in [64, 256, 1024] {
      let mut blocks = blocks(&arena, size, count);
      assert!(are_whole(&blocks, size));
      match order {
        "random" => {
          let mut random = 1usize;
          for at in (1..count).rev() {
            random = random.wrapping_mul(0x5DEE_CE65).wrapping_add(11);
            blocks.swap(at, (random >> 8) % (at + 1));
          }
        }
        "the last one first" => blocks.reverse(),
        _ => {}
      }
      for block in blocks {
        free(&arena, block, layout(size));
      }
      let slab = slab(&arena);
      let pages = slab.partial_pages() + slab.full_pages();
      assert_eq!((pages, slab.cached_slots()), (0, 0), "{size}, {order}");
    }
  }
}

/// A pointer to a `u8` may be used for one byte. What the arena hands out next is good for the whole slot.
#[test]
fn a_block_comes_back_whole() {
  fn check<C: Config>() {
    let arena = LocalArena::<C>::try_new(options(256 << 10)).unwrap();
    let boxed = Box::new_in(1u8, &arena);
    let addr = NonNull::from(&*boxed).addr();
    drop(boxed);
    // The smallest slot is a word long.
    let word = Layout::new::<usize>();
    let block = arena.allocate(word).unwrap();
    assert_eq!(block.cast::<u8>().addr(), addr);
    // SAFETY: The block is new, and this is its length.
    unsafe { block.cast::<u8>().write_bytes(2, block.len()) };
    free(&arena, block.cast(), word);
  }
  check::<Slab>();
  check::<Bits<Slab>>();
}

#[test]
fn nothing_of_a_block_reaches_the_next_owner() {
  let read = |block: NonNull<[u8]>| {
    // SAFETY: The block is live, and all of its bytes have been written.
    unsafe { block.as_ref() }.to_vec()
  };
  for zero_on_free in [false, true] {
    let memory = memory(512 << 10).with_zero_on_free(zero_on_free);
    let arena = LocalArena::<Slab>::try_new(Options::new().with_memory(memory)).unwrap();
    for size in [8, 100, 5000] {
      // The whole slot belongs to its owner, and not only what the layout says.
      let block = arena.allocate(layout(size)).unwrap();
      // SAFETY: The block is new, and this is its length.
      unsafe { block.cast::<u8>().write_bytes(0xA5, block.len()) };
      free(&arena, block.cast(), layout(size));
      let zeroed = arena.allocate_zeroed(layout(size)).unwrap();
      assert_eq!(zeroed, block);
      assert_eq!(read(zeroed), vec![0; block.len()]);
      if zero_on_free {
        // SAFETY: As above.
        unsafe { zeroed.cast::<u8>().write_bytes(0xA5, zeroed.len()) };
        free(&arena, zeroed.cast(), layout(size));
        let next = arena.allocate(layout(size)).unwrap();
        assert_eq!(next, block);
        assert_eq!(read(next), vec![0; block.len()]);
      }
      free(&arena, block.cast(), layout(size));
    }
  }
}

/// Every granule of the pool is a slab page whose only used slots lie at hand.
fn full_of_blocks_at_hand<C: Config>() -> LocalArena<'static, C> {
  const SIZE: usize = 128;
  let arena = LocalArena::<C>::try_new(options(10 * 4096)).unwrap();
  let mut filled = Vec::new();
  while let Ok(block) = arena.allocate(layout(SIZE)) {
    filled.push(block.cast::<u8>());
  }
  let pages = arena.stats().pool().granules() as usize;
  assert_eq!(slab(&arena).full_pages(), pages);
  // One block of each page stays until the drawer has been given back for the others. A new one opens it.
  let (last, others): (Vec<_>, Vec<_>) = filled
    .into_iter()
    .partition(|block| block.addr().get().is_multiple_of(4096));
  assert_eq!(last.len(), pages);
  for block in others {
    free(&arena, block, layout(SIZE));
  }
  assert_eq!(slab(&arena).cached_slots(), 0);
  let one = arena.allocate(layout(SIZE)).unwrap().cast();
  for block in last.into_iter().chain([one]) {
    free(&arena, block, layout(SIZE));
  }

  let slab = slab(&arena);
  assert_eq!((slab.live_slots(), slab.cached_slots()), (0, pages + 1));
  assert_eq!(
    (slab.partial_pages(), slab.empty_cached_pages()),
    (pages, 0)
  );
  assert_eq!(arena.stats().pool().free_granules(), 0);
  let _ = arena.take_diagnostics();
  arena
}

/// Before an arena refuses anything, the blocks at hand go back to their pages, and the pages to the pool:
/// for every engine that asks, and not only for the one that has them.
#[test]
fn blocks_at_hand_keep_no_page_from_another_request() {
  type Asked = (NonNull<[u8]>, Layout);

  fn check<C: Config>(name: &str, ask: impl Fn(&LocalArena<'static, C>) -> Asked) {
    let arena = full_of_blocks_at_hand::<C>();
    let (block, layout) = ask(&arena);
    assert!(block.len() >= layout.size(), "{name}");
    let diagnostics = arena.take_diagnostics();
    assert_eq!(
      (diagnostics.scavenge_calls(), diagnostics.oom_events()),
      (1, 0),
      "{name}"
    );
    assert_eq!(slab(&arena).cached_slots(), 0, "{name}");
    free(&arena, block.cast(), layout);
    assert_eq!(arena.stats().region_live_allocs(), 0);
  }

  fn block<C: Config>(arena: &LocalArena<'static, C>, size: usize) -> Asked {
    (arena.allocate(layout(size)).unwrap(), layout(size))
  }

  fn epoch_block<C: Config<Engines: HasEpoch>>(arena: &LocalArena<'static, C>) -> Asked {
    (arena.epoch().allocate(layout(64)).unwrap(), layout(64))
  }

  let own = 4 * 4096;
  check::<Pages4K<Slab>>("a slot of another size", |arena| block(arena, 2048));
  check::<Pages4K<SlabTlsf>>("a block of TLSF", |arena| block(arena, 3000));
  check::<Pages4K<SlabTlsf>>("granules of its own", |arena| block(arena, own));
  check::<Pages4K<SlabEpoch>>("the epoch view", epoch_block);
  check::<Pages4K<Hybrid>>("a block of TLSF", |arena| block(arena, 3000));
  check::<Pages4K<Hybrid>>("granules of its own", |arena| block(arena, own));
  check::<Pages4K<Hybrid>>("the epoch view", epoch_block);
}

/// A full arena that takes blocks back from its drawers with every request would do little else. So after it
/// has done that, the drawers stay closed for the next 64 allocations.
#[test]
fn an_arena_that_was_full_keeps_nothing_at_hand_for_a_while() {
  let arena = full_of_blocks_at_hand::<Pages4K<Slab>>();
  let other = arena.allocate(layout(1024)).unwrap();
  assert_eq!(arena.take_diagnostics().scavenge_calls(), 1);
  for size in [128, 256].repeat(32) {
    let block = arena.allocate(layout(size)).unwrap();
    free(&arena, block.cast(), layout(size));
    assert_eq!(slab(&arena).cached_slots(), 0);
  }
  for (size, count) in [(128, 1), (256, 2), (128, 2)] {
    let block = arena.allocate(layout(size)).unwrap();
    free(&arena, block.cast(), layout(size));
    assert_eq!(slab(&arena).cached_slots(), count);
  }
  free(&arena, other.cast(), layout(1024));
  assert_eq!(arena.take_diagnostics().scavenge_calls(), 0);
}

#[test]
fn a_reset_forgets_what_lies_at_hand() {
  fn check<C: Config>() {
    let mut arena = LocalArena::<C>::try_new(options(128 << 10)).unwrap();
    let fresh = arena.stats();
    for size in [8, 64, 500] {
      for block in blocks(&arena, size, 20) {
        free(&arena, block, layout(size));
      }
    }
    assert!(slab(&arena).cached_slots() > 0);
    arena.reset();
    assert_eq!(arena.stats().slab(), fresh.slab());
    assert_eq!(arena.stats().pool(), fresh.pool());

    // A pointer from before would be given out twice: by its drawer, and by the page that is there now.
    for size in [8, 64, 500] {
      let blocks = blocks(&arena, size, 40);
      assert!(are_whole(&blocks, size));
      for block in blocks {
        free(&arena, block, layout(size));
      }
    }
  }
  check::<Pages4K<Slab>>();
  check::<Bits<Pages4K<Hybrid>>>();
}

/// To its page, a block at hand is a used slot. For the arena, it is not live.
#[test]
fn an_arena_with_blocks_at_hand_can_go() {
  fn check<C: Config>() {
    let make = || {
      let arena = LocalArena::<C>::try_new(options(512 << 10)).unwrap();
      for block in blocks(&arena, 64, 10) {
        free(&arena, block, layout(64));
      }
      assert_eq!(slab(&arena).cached_slots(), 10);
      arena
    };
    assert!(make().try_destroy().is_ok());
    let before = losses();
    drop(make());
    assert_eq!(losses(), before);
  }
  check::<Slab>();
  check::<Detailed<Bits<Hybrid>>>();
}
