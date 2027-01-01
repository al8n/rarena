#![cfg(all(feature = "segment", feature = "std"))]

//! What the free list of a v1 arena gives back.

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{AnySegment, Borrows, Freelist, LocalSegment, SegmentOptions};

#[path = "support/place.rs"]
mod place;

use place::{AllocIn, Place, everywhere};

/// The kinds of slices: both layouts.
const SLICES: [SegmentOptions; 2] = [
  SegmentOptions::new(),
  SegmentOptions::new().with_unify(true),
];

const LISTS: [Freelist; 2] = [Freelist::Optimistic, Freelist::Pessimistic];

/// A block that this test owns: where its payload starts, and the bytes that it occupies.
#[derive(Clone, Copy, Debug)]
struct Block {
  offset: u32,
  memory_offset: u32,
  memory_size: u32,
}

fn alloc<A: AnySegment>(arena: &A, size: u32, align: u32) -> Option<Block> {
  let span = arena.alloc_uninit_aligned(size, align).ok()?.commit();
  Some(Block {
    offset: span.offset(),
    memory_offset: span.memory_offset(),
    memory_size: span.memory_size(),
  })
}

fn free<A: AnySegment>(arena: &A, block: Block) {
  // SAFETY: Each block is freed once, by the test that allocated it.
  assert!(unsafe { arena.dealloc(block.memory_offset, block.memory_size) });
}

/// Every byte below the end of the arena is live, free or counted as lost.
fn assert_conserved<A: AnySegment>(arena: &A, live: u32) {
  let stats = arena.stats();
  assert_eq!(
    stats.allocated() - stats.data_offset(),
    live + stats.freelist_bytes() + stats.discarded()
  );
}

fn neighbours_are_joined<'m, A: Borrows<'m>>(place: Place<'m>) {
  let orders = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
  ];
  for freelist in LISTS {
    // The blocks begin at every distance from a multiple of 8.
    for prefix in 1..=8 {
      for order in orders {
        let arena = place
          .options()
          .with_capacity(512)
          .with_freelist(freelist)
          .alloc_in::<A>(place)
          .unwrap();
        let prefix = alloc(&arena, prefix, 1).unwrap();
        let blocks = [51, 40, 77].map(|size| alloc(&arena, size, 1).unwrap());
        let rest = alloc(&arena, arena.remaining() as u32, 1).unwrap();
        for i in order {
          free(&arena, blocks[i]);
        }
        assert_conserved(&arena, prefix.memory_size + rest.memory_size);

        // No single block has room for this, only the three together.
        let sum = 51 + 40 + 77;
        let start = blocks[0].memory_offset;
        let joined = alloc(&arena, sum - 8, 8).unwrap();
        assert_eq!(joined.offset, start.next_multiple_of(8));
        assert_eq!(joined.memory_offset, start, "{freelist:?}, {order:?}");
        assert_eq!(joined.memory_size, sum);
        assert_conserved(
          &arena,
          prefix.memory_size + rest.memory_size + joined.memory_size,
        );
        free(&arena, joined);
        assert_eq!(arena.stats().freelist_nodes(), 1);
        assert_eq!(arena.discarded(), 0);
      }
    }
  }
}

#[test]
fn neighbours_are_joined_before_an_allocation_fails() {
  everywhere(&SLICES, |place| {
    neighbours_are_joined::<LocalSegment<'_>>(place);
    #[cfg(target_has_atomic = "64")]
    neighbours_are_joined::<Segment<'_>>(place);
  });
}

fn spans_apart_stay_apart<'m, A: Borrows<'m>>(place: Place<'m>) {
  for freelist in LISTS {
    let arena = place
      .options()
      .with_capacity(512)
      .with_freelist(freelist)
      .alloc_in::<A>(place)
      .unwrap();
    let below = alloc(&arena, 40, 1).unwrap();
    let live = alloc(&arena, 3, 1).unwrap();
    let above = alloc(&arena, 40, 1).unwrap();
    let rest = alloc(&arena, arena.remaining() as u32, 1).unwrap();
    // SAFETY: The three bytes belong to this test.
    unsafe {
      arena
        .raw_mut_ptr()
        .add(live.offset as usize)
        .write_bytes(0xA5, 3)
    };
    free(&arena, above);
    free(&arena, below);

    assert!(alloc(&arena, 64, 1).is_none());
    assert_eq!(arena.stats().freelist_nodes(), 2);
    assert_conserved(&arena, live.memory_size + rest.memory_size);
    // SAFETY: Written above.
    assert_eq!(
      unsafe { arena.get_bytes(live.offset as usize, 3) },
      [0xA5; 3]
    );
    assert_eq!(alloc(&arena, 32, 1).unwrap().memory_size, 40);
  }
}

#[test]
fn a_live_block_of_a_few_bytes_keeps_its_neighbours_apart() {
  everywhere(&SLICES, |place| {
    spans_apart_stay_apart::<LocalSegment<'_>>(place);
    #[cfg(target_has_atomic = "64")]
    spans_apart_stay_apart::<Segment<'_>>(place);
  });
}

fn last_span_returns<'m, A: Borrows<'m>>(place: Place<'m>) {
  for freelist in LISTS {
    let arena = place
      .options()
      .with_capacity(512)
      .with_freelist(freelist)
      .alloc_in::<A>(place)
      .unwrap();
    let first = alloc(&arena, 100, 1).unwrap();
    let middle = alloc(&arena, 101, 1).unwrap();
    let last = alloc(&arena, arena.remaining() as u32, 1).unwrap();
    free(&arena, middle);
    // There are enough free bytes, but three of them lie in front of the node. The pass that this
    // request starts finds nothing to join, and nothing is freed into the list after it.
    assert!(alloc(&arena, 100, 1).is_none());
    assert_eq!(arena.stats().freelist_nodes(), 1);

    // The arena shrinks down to where the free span ends, without the list hearing of it.
    free(&arena, last);
    assert_eq!(arena.allocated() as u32, last.memory_offset);
    let request = arena.remaining() as u32 + 50;
    let joined = alloc(&arena, request, 1).unwrap();
    assert_eq!(joined.memory_offset, middle.memory_offset);
    assert_eq!(arena.stats().freelist_nodes(), 0);
    assert_conserved(&arena, first.memory_size + request);
  }
}

#[test]
fn a_free_span_at_the_end_goes_back_to_the_bump_region() {
  everywhere(&SLICES, |place| {
    last_span_returns::<LocalSegment<'_>>(place);
    #[cfg(target_has_atomic = "64")]
    last_span_returns::<Segment<'_>>(place);
  });
}

fn next(state: &mut u64) -> u64 {
  *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
  let mut z = *state;
  z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
  z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
  z ^ (z >> 31)
}

/// Fills the arena to 70% with blocks of 40 to 600 bytes and replaces them at random.
fn ages<'m, A: Borrows<'m>>(
  place: Place<'m>,
  freelist: Freelist,
  capacity: u32,
  rounds: usize,
) -> (usize, usize) {
  let mut rng = 0x5241_5245_4E41_0107;
  let mut size = move || 40 + (next(&mut rng) % 561) as u32;
  let mut pick = 7u64;
  let arena = place
    .options()
    .with_capacity(capacity)
    .with_freelist(freelist)
    .alloc_in::<A>(place)
    .unwrap();

  let mut blocks = Vec::new();
  let mut live = 0;
  while live < capacity / 10 * 7 {
    let block = alloc(&arena, size(), 8).unwrap();
    live += block.memory_size;
    blocks.push(block);
  }

  let (mut requests, mut refused) = (0, 0);
  for _ in 0..rounds * blocks.len() {
    let i = next(&mut pick) as usize % blocks.len();
    free(&arena, blocks[i]);
    live -= blocks[i].memory_size;
    blocks[i] = loop {
      requests += 1;
      if let Some(block) = alloc(&arena, size(), 8) {
        break block;
      }
      refused += 1;
    };
    live += blocks[i].memory_size;
  }
  assert_conserved(&arena, live);
  assert_eq!(arena.discarded(), 0);

  // Whatever the order was in which they were allocated, all blocks together are the whole arena.
  let whole = arena.capacity() - arena.data_offset();
  for block in blocks {
    free(&arena, block);
  }
  let block = alloc(&arena, whole as u32, 1).unwrap();
  assert_eq!(block.memory_offset as usize, arena.data_offset());
  (requests, refused)
}

#[test]
fn an_arena_does_not_decay_under_steady_replacement() {
  let (capacity, rounds) = if cfg!(miri) {
    (16 << 10, 2)
  } else {
    (512 << 10, 10)
  };
  everywhere(&SLICES, |place| {
    for freelist in LISTS {
      ages::<LocalSegment<'_>>(place, freelist, capacity, rounds);
      #[cfg(target_has_atomic = "64")]
      ages::<Segment<'_>>(place, freelist, capacity, rounds);
    }
  });

  if !cfg!(miri) {
    let heap = Place::heap(SegmentOptions::new());
    let (requests, refused) = ages::<LocalSegment<'_>>(heap, Freelist::default(), capacity, rounds);
    assert!(
      refused * 1000 <= requests,
      "{refused} of {requests} requests were refused with 30% of the arena free"
    );
  }
}

#[cfg(target_has_atomic = "64")]
#[test]
fn threads_share_what_a_merge_pass_gives_back() {
  let arena = SegmentOptions::new()
    .with_capacity(if cfg!(miri) { 4 << 10 } else { 64 << 10 })
    .alloc::<Segment<'static>>()
    .unwrap();
  let rounds = if cfg!(miri) { 40 } else { 20_000 };
  let live: u32 = std::thread::scope(|scope| {
    let workers: Vec<_> = (0..4u64)
      .map(|id| {
        let arena = arena.clone();
        scope.spawn(move || {
          let mut rng = id;
          let mut blocks: Vec<Block> = Vec::new();
          for _ in 0..rounds {
            let size = 40 + (next(&mut rng) % 400) as u32;
            match alloc(&arena, size, 1) {
              Some(block) => {
                // SAFETY: The block belongs to this thread alone.
                unsafe {
                  arena
                    .raw_mut_ptr()
                    .add(block.offset as usize)
                    .write_bytes(id as u8, size as usize);
                }
                blocks.push(block);
              }
              None => {
                while blocks.len() > 2 {
                  let i = next(&mut rng) as usize % blocks.len();
                  let block = blocks.swap_remove(i);
                  // SAFETY: The first payload byte was written by this thread.
                  assert_eq!(
                    unsafe { arena.get_bytes(block.offset as usize, 1) },
                    [id as u8]
                  );
                  free(&arena, block);
                }
              }
            }
          }
          blocks.iter().map(|block| block.memory_size).sum::<u32>()
        })
      })
      .collect();
    workers.into_iter().map(|w| w.join().unwrap()).sum()
  });
  assert_conserved(&arena, live);
}
