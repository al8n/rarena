#![cfg(all(feature = "segment", any(feature = "std", feature = "alloc")))]

//! Arenas in a slice that the caller lends.

use std::{fmt::Debug, mem::MaybeUninit, ops::Range};

use rarena_allocator::segment::{
  AnySegment, Borrows, Buffer, Error, Freelist, LocalSegment, PreFault, PublishedSpan,
  SegmentOptions, SegmentStats,
};

#[path = "support/place.rs"]
mod place;

use place::{Lender, every_kind};

/// One of the two arenas, for a slice of any life.
trait Kind: 'static {
  type Arena<'a>: Borrows<'a> + Debug;
}

struct Single;

impl Kind for Single {
  type Arena<'a> = LocalSegment<'a>;
}

#[cfg(target_has_atomic = "64")]
struct Shared;

#[cfg(target_has_atomic = "64")]
impl Kind for Shared {
  type Arena<'a> = rarena_allocator::segment::Segment<'a>;
}

/// Runs each function as a test for both arenas.
macro_rules! test_both {
  ($($(#[$attr:meta])* $name:ident),+ $(,)?) => {
    mod unsync_arena {
      $(
        #[test]
        $(#[$attr])*
        fn $name() {
          super::$name::<super::Single>();
        }
      )+
    }

    #[cfg(target_has_atomic = "64")]
    mod sync_arena {
      $(
        #[test]
        $(#[$attr])*
        fn $name() {
          super::$name::<super::Shared>();
        }
      )+
    }
  };
}

test_both!(
  an_array_serves_one_arena_after_the_other,
  #[cfg(feature = "arena")]
  a_block_of_another_arena_is_a_slice,
  a_leaked_box_lives_for_ever,
  an_arena_begins_at_its_alignment_and_ends_with_the_slice,
  a_capacity_leaves_the_rest_of_the_slice_alone,
  the_slice_keeps_its_bytes_unless_the_arena_wants_zeros,
  an_alignment_beyond_every_address_is_an_error,
  #[cfg(all(target_pointer_width = "64", unix, not(miri)))]
  a_slice_can_be_longer_than_an_offset,
  an_arena_in_a_slice_does_what_one_on_the_heap_does,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  a_slice_has_neither_locks_nor_huge_pages_nor_a_file,
);

const PATTERN: u8 = 0xA5;

/// Gives every byte a value.
fn fill(slice: &mut [MaybeUninit<u8>]) {
  // SAFETY: It is the slice itself.
  unsafe { slice.as_mut_ptr().write_bytes(PATTERN, slice.len()) };
}

/// Whether these bytes are as [`fill`] has left them.
fn is_untouched(slice: &[MaybeUninit<u8>]) -> bool {
  // SAFETY: The tests that ask have filled the slice, and no arena takes a value away.
  unsafe { slice.assume_init_ref() == vec![PATTERN; slice.len()] }
}

/// Writes `text` to a new block and returns where it lies.
fn write<A: AnySegment>(arena: &A, text: &[u8]) -> Range<usize> {
  let mut span = arena.alloc_uninit(text.len() as u32).unwrap();
  span.put_slice(text).unwrap();
  let start = span.commit().offset() as usize;
  start..start + text.len()
}

fn read<A: AnySegment>(arena: &A, at: Range<usize>) -> &[u8] {
  // SAFETY: The tests read what they have written, and nobody writes to it.
  unsafe { arena.get_bytes(at.start, at.len()) }
}

fn data_offset<A: AnySegment>(options: SegmentOptions) -> usize {
  if options.unify() {
    options.data_offset_unify::<A>()
  } else {
    options.data_offset::<A>()
  }
}

fn an_array_serves_one_arena_after_the_other<K: Kind>() {
  let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
  let start = memory.as_ptr().addr();
  for options in every_kind(SegmentOptions::new()) {
    for text in [b"first", b"other"] {
      let arena = options.in_slice::<K::Arena<'_>>(&mut memory).unwrap();
      let at = write(&arena, text);
      let handle = arena.clone();
      assert_eq!(read(&handle, at.clone()), text);
      let lead = arena.raw_ptr().addr() - start;
      drop((arena, handle));

      // The array has what the arena has left there.
      let bytes = &memory[lead + at.start..lead + at.end];
      // SAFETY: They were written above.
      assert_eq!(unsafe { bytes.assume_init_ref() }, text);
    }
  }
}

#[cfg(feature = "arena")]
fn a_block_of_another_arena_is_a_slice<K: Kind>() {
  use rarena_allocator::arena;

  let outer = arena::LocalTlsfArena::try_new(arena::ArenaOptions::new()).unwrap();
  let mut block: Vec<u8, _> = Vec::with_capacity_in(4096, &outer);
  let arena = SegmentOptions::new()
    .in_slice::<K::Arena<'_>>(block.spare_capacity_mut())
    .unwrap();
  let at = write(&arena, b"an arena in an arena");
  assert_eq!(read(&arena, at), b"an arena in an arena");
  assert!(outer.contains(arena.raw_ptr()));
}

fn a_leaked_box_lives_for_ever<K: Kind>() {
  fn is_static<T: 'static>(_: &T) {}

  let memory = Box::into_raw(vec![MaybeUninit::<u8>::uninit(); 4096].into_boxed_slice());
  // SAFETY: Nobody uses the block until the arena is gone.
  let slice = unsafe { &mut *memory };
  let arena = SegmentOptions::new()
    .in_slice::<K::Arena<'static>>(slice)
    .unwrap();
  is_static(&arena);
  let at = write(&arena, b"for ever");
  assert_eq!(read(&arena, at), b"for ever");
  drop(arena);
  // Miri and the leak sanitizer do not like it for ever.
  // SAFETY: The pointer comes from `into_raw`, and the arena is gone.
  drop(unsafe { Box::from_raw(memory) });
}

/// A type of an application that has an arena, and with it the life of a slice.
struct Notes<'a> {
  arena: LocalSegment<'a>,
  last: Range<usize>,
}

impl<'a> Notes<'a> {
  fn new(memory: &'a mut [MaybeUninit<u8>]) -> Result<Self, Error> {
    Ok(Self {
      arena: SegmentOptions::new().in_slice(memory)?,
      last: 0..0,
    })
  }

  fn add(&mut self, text: &[u8]) {
    self.last = write(&self.arena, text);
  }

  fn last(&self) -> &[u8] {
    read(&self.arena, self.last.clone())
  }
}

#[test]
fn a_struct_can_have_an_arena_and_the_life_of_its_slice() {
  let mut memory = [MaybeUninit::uninit(); 512];
  let mut notes = Notes::new(&mut memory).unwrap();
  notes.add(b"one");
  notes.add(b"two");
  assert_eq!(notes.last(), b"two");
}

#[cfg(target_has_atomic = "64")]
#[test]
fn clones_go_to_other_threads_while_the_slice_is_lent() {
  let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
  let start = memory.as_ptr().addr();
  let arena = SegmentOptions::new()
    .in_slice::<rarena_allocator::segment::Segment<'_>>(&mut memory)
    .unwrap();
  let lead = arena.raw_ptr().addr() - start;
  let written = std::thread::scope(|scope| {
    let threads = [b"left ", b"right"].map(|text| {
      let arena = arena.clone();
      scope.spawn(move || {
        let blocks: Vec<_> = (0..20).map(|_| write(&arena, text)).collect();
        (text, blocks)
      })
    });
    // So one of the threads has the last handle.
    drop(arena);
    threads.map(|thread| thread.join().unwrap())
  });
  for (text, blocks) in written {
    for at in blocks {
      let bytes = &memory[lead + at.start..lead + at.end];
      // SAFETY: They were written above.
      assert_eq!(unsafe { bytes.assume_init_ref() }, text);
    }
  }
}

fn an_arena_begins_at_its_alignment_and_ends_with_the_slice<K: Kind>() {
  // Every distance from a multiple of 64, and every alignment from 1 to 4,096. Miri takes a few.
  let (begins, shifts) = if cfg!(miri) { (13, 4) } else { (1, 1) };
  for begin in (0..64usize).step_by(begins) {
    for alignment in (0..=12).step_by(shifts).map(|shift| 1usize << shift) {
      for options in every_kind(SegmentOptions::new().with_maximum_alignment(alignment)) {
        let own = data_offset::<K::Arena<'_>>(options);
        // The block begins at a multiple of 4,096.
        let lead = begin.next_multiple_of(alignment.max(8)) - begin;
        let lender = Lender::default();

        for len in [own, own + 1, own + 100] {
          let block = lender.lend(begin + lead + len);
          let start = block.as_ptr().addr() + begin + lead;
          let slice = &mut block[begin..];
          for options in [options, options.with_capacity(len as u32)] {
            let arena = options.in_slice::<K::Arena<'_>>(slice).unwrap();
            assert_eq!(arena.raw_ptr().addr(), start);
            assert_eq!(arena.data_offset(), own);
            assert_eq!(arena.capacity(), len);
            // Every byte of the arena can be written to.
            let text = vec![1; len - own];
            let at = write(&arena, &text);
            assert_eq!(read(&arena, at), text);
            assert_eq!(arena.remaining(), 0);
          }
          let refused = options
            .with_capacity(len as u32 + 1)
            .in_slice::<K::Arena<'_>>(slice);
          assert_eq!(
            refused.unwrap_err(),
            Error::InsufficientSpace {
              requested: len as u32 + 1,
              available: len as u32,
            }
          );
        }

        // One byte less than the arena needs for itself, only the bytes in front of it, not even
        // those, and none.
        for len in [lead + own - 1, lead, lead.saturating_sub(1), 0] {
          let slice = &mut lender.lend(begin + len)[begin..];
          for options in [options, options.with_capacity(own as u32)] {
            assert_eq!(
              options.in_slice::<K::Arena<'_>>(slice).unwrap_err(),
              Error::InsufficientSpace {
                requested: own as u32,
                available: len.saturating_sub(lead) as u32,
              }
            );
          }
        }
        let nothing: &mut [MaybeUninit<u8>] = &mut [];
        let enough = lender.lend(begin + lead + own);
        for (options, slice) in [(options, nothing), (options.with_capacity(0), enough)] {
          assert_eq!(
            options.in_slice::<K::Arena<'_>>(slice).unwrap_err(),
            Error::InsufficientSpace {
              requested: own as u32,
              available: 0,
            }
          );
        }
      }
    }
  }
}

fn a_capacity_leaves_the_rest_of_the_slice_alone<K: Kind>() {
  for begin in [0usize, 3, 64] {
    for options in every_kind(SegmentOptions::new().with_capacity(200).with_reserved(5)) {
      for options in [options, options.with_zeroed(true)] {
        let lender = Lender::default();
        let block = lender.lend(1000);
        fill(block);
        let arena = options
          .in_slice::<K::Arena<'_>>(&mut block[begin..])
          .unwrap();
        assert_eq!(arena.reserved_slice(), [0; 5]);
        write(&arena, &vec![1; arena.remaining()]);
        drop(arena);

        let start = begin.next_multiple_of(8);
        assert!(is_untouched(&block[..start]));
        assert!(is_untouched(&block[start + 200..]));
      }
    }
  }
}

fn the_slice_keeps_its_bytes_unless_the_arena_wants_zeros<K: Kind>() {
  for prefault in [
    PreFault::None,
    PreFault::Bytes(1),
    PreFault::Bytes(5000),
    PreFault::Bytes(usize::MAX),
    PreFault::All,
  ] {
    for options in every_kind(SegmentOptions::new().with_prefault(prefault)) {
      for zeroed in [false, true] {
        let lender = Lender::default();
        let block = lender.lend(10_000);
        fill(block);
        // The arena begins inside a page.
        let arena = options
          .with_zeroed(zeroed)
          .in_slice::<K::Arena<'_>>(&mut block[8..])
          .unwrap();
        let data = read(&arena, arena.data_offset()..arena.capacity());
        let byte = if zeroed { 0 } else { PATTERN };
        assert!(data == vec![byte; 10_000 - 8 - arena.data_offset()]);
      }
    }
  }
}

fn an_alignment_beyond_every_address_is_an_error<K: Kind>() {
  let mut memory = [MaybeUninit::uninit(); 100];
  let options = SegmentOptions::new().with_maximum_alignment(1 << (usize::BITS - 1));
  assert_eq!(
    options.in_slice::<K::Arena<'_>>(&mut memory).unwrap_err(),
    Error::InsufficientSpace {
      requested: 1,
      available: 0,
    }
  );
}

#[cfg(all(target_pointer_width = "64", unix, not(miri)))]
fn a_slice_can_be_longer_than_an_offset<K: Kind>() {
  use std::alloc::{Layout, alloc_zeroed, dealloc};

  // Nobody touches most of it, so it takes hardly any memory.
  let layout = Layout::from_size_align(5 << 30, 8).unwrap();
  // SAFETY: The size is not 0.
  let block = unsafe { alloc_zeroed(layout) };
  assert!(!block.is_null());
  // SAFETY: Nobody else has the block, and it stays until the arena is gone.
  let slice = unsafe { std::slice::from_raw_parts_mut(block.cast(), layout.size()) };

  let arena = SegmentOptions::new()
    .in_slice::<K::Arena<'_>>(slice)
    .unwrap();
  assert_eq!(arena.capacity(), u32::MAX as usize);
  let mut span = arena.alloc_uninit(arena.remaining() as u32 - 4).unwrap();
  span.put_slice(b"first").unwrap();
  let first = span.commit().offset() as usize;
  let last = write(&arena, b"last");
  assert_eq!(last.end, u32::MAX as usize);
  assert_eq!(read(&arena, first..first + 5), b"first");
  assert_eq!(read(&arena, last), b"last");
  assert!(arena.alloc_uninit(1).is_err());
  drop(arena);

  // SAFETY: It was allocated with this layout, and the arena is gone.
  unsafe { dealloc(block, layout) };
}

fn next(state: &mut u64) -> u32 {
  *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
  let mut z = *state;
  z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
  z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
  (z ^ (z >> 31)) as u32
}

/// What an arena answers to a step.
#[derive(Debug, PartialEq)]
enum Answer {
  Block(Result<PublishedSpan, Error>),
  Zeros(Result<Range<usize>, Error>),
  Freed(bool),
  Discarded(Result<u32, Error>),
}

/// Allocates and frees at random. Returns what the arena has answered to each step, and its numbers
/// then.
fn drive<A: AnySegment>(arena: &A, steps: usize) -> Vec<(Answer, SegmentStats)> {
  let mut random = 0x5241_5245_4E41_0107;
  // The blocks, and the byte that each is full of.
  let mut blocks: Vec<(PublishedSpan, u8)> = Vec::new();
  let mut answers = Vec::new();
  for step in 0..steps {
    let answer = match next(&mut random) % 16 {
      0..8 => {
        let size = 1 + next(&mut random) % 90;
        let align = 1 << (next(&mut random) % 7);
        let byte = step as u8;
        let block = arena.alloc_uninit_aligned(size, align).map(|mut span| {
          span.put_slice(&vec![byte; size as usize]).unwrap();
          span.commit()
        });
        if let Ok(span) = block {
          blocks.push((span, byte));
        }
        Answer::Block(block)
      }
      8..14 if !blocks.is_empty() => {
        let i = next(&mut random) as usize % blocks.len();
        let (span, byte) = blocks.swap_remove(i);
        let start = span.offset() as usize;
        let bytes = read(arena, start..start + span.len() as usize);
        assert!(bytes.iter().all(|&found| found == byte));
        // SAFETY: Nobody else has the block.
        Answer::Freed(unsafe { arena.dealloc(span.memory_offset(), span.memory_size()) })
      }
      14 => {
        let bytes = arena.alloc_bytes_zeroed(next(&mut random) % 50);
        Answer::Zeros(bytes.map(|bytes| {
          assert!(bytes.iter().all(|&byte| byte == 0));
          bytes.offset()..bytes.offset() + bytes.capacity()
        }))
      }
      _ => Answer::Discarded(arena.discard_freelist()),
    };
    answers.push((answer, arena.stats()));
  }
  answers
}

fn an_arena_in_a_slice_does_what_one_on_the_heap_does<K: Kind>() {
  let steps = if cfg!(miri) { 60 } else { 2000 };
  // Both begin at a multiple of the largest alignment that is asked for.
  let options = SegmentOptions::new()
    .with_capacity(2000)
    .with_maximum_alignment(64);
  for options in every_kind(options) {
    for freelist in [
      Freelist::None,
      Freelist::Optimistic,
      Freelist::Pessimistic,
      Freelist::Discard,
    ] {
      let options = options.with_freelist(freelist);
      let heap = options.alloc::<K::Arena<'_>>().unwrap();
      let lender = Lender::default();
      let slice = &mut lender.lend(64 + 2000)[1..];
      let slice = options.in_slice::<K::Arena<'_>>(slice).unwrap();
      assert_eq!(drive(&slice, steps), drive(&heap, steps));
    }
  }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
fn a_slice_has_neither_locks_nor_huge_pages_nor_a_file<K: Kind>() {
  use std::io::ErrorKind;

  use rarena_allocator::segment::{HugePageFallback, HugePagePolicy};

  let mut memory = [MaybeUninit::uninit(); 4096];
  let huge = SegmentOptions::new().with_huge_pages(HugePagePolicy::Explicit2MiB);
  for refused in [
    SegmentOptions::new().with_mlock(true),
    huge.with_huge_page_fallback(HugePageFallback::Error),
  ] {
    assert_eq!(
      refused.in_slice::<K::Arena<'_>>(&mut memory).unwrap_err(),
      Error::Io(ErrorKind::Unsupported)
    );
  }

  let arena = huge
    .with_lock_meta(true)
    .in_slice::<K::Arena<'_>>(&mut memory)
    .unwrap();
  assert_eq!(arena.huge_pages(), HugePagePolicy::None);
  // SAFETY: The range lies in the arena.
  let (lock, unlock) = unsafe { (arena.mlock(0, 1), arena.munlock(0, 1)) };
  assert_eq!(lock.unwrap_err().kind(), ErrorKind::Unsupported);
  assert_eq!(unlock.unwrap_err().kind(), ErrorKind::Unsupported);

  assert!(arena.is_inmemory());
  assert!(!arena.is_ondisk());
  assert!(!arena.is_map());
  assert!(!arena.is_map_anon());
  assert!(!arena.is_map_file());
  assert!(arena.path().is_none());

  // There is nothing to write, and nothing to lock.
  arena.flush().unwrap();
  arena.flush_async().unwrap();
  arena.flush_range(0, 10).unwrap();
  arena.flush_header_and_range(0, 10).unwrap();
  arena.lock_exclusive().unwrap();
  arena.unlock().unwrap();
  arena.remove_on_drop(true);
  arena.close().unwrap();
}

/// What another capacity does to an arena in a slice.
mod truncate {
  use super::*;

  fn no_room(requested: usize, available: usize) -> Error {
    Error::InsufficientSpace {
      requested: requested as u32,
      available: available as u32,
    }
  }

  #[test]
  fn it_goes_down_to_the_blocks_and_up_to_the_end_of_the_slice() {
    for options in every_kind(SegmentOptions::new()) {
      for capacity in [None, Some(200)] {
        let lender = Lender::default();
        let slice = &mut lender.lend(8 + 1000)[1..];
        let mut arena = options
          .maybe_capacity(capacity)
          .in_slice::<LocalSegment<'_>>(slice)
          .unwrap();
        let start = arena.raw_ptr();
        let at = write(&arena, b"it stays where it is");
        let used = arena.allocated();

        for (size, capacity) in [
          (500, 500),
          (0, used),
          (1000, 1000),
          (used + 1, used + 1),
          (999, 999),
          (used - 1, used),
          (1000, 1000),
        ] {
          arena.try_truncate(size).unwrap();
          assert_eq!(arena.capacity(), capacity);
          assert_eq!(arena.remaining(), capacity - used);
          assert_eq!(arena.raw_ptr(), start);
          assert_eq!(read(&arena, at.clone()), b"it stays where it is");
          // The capacity is there, and it ends where it says.
          let rest = arena.remaining() as u32;
          assert!(arena.alloc_uninit(rest + 1).is_err());
          let mut span = arena.alloc_uninit(rest).unwrap();
          span.fill_zero(rest as usize).unwrap();
        }
        assert_eq!(read(&arena, at), b"it stays where it is");
      }
    }
  }

  #[test]
  fn beyond_the_slice_is_an_error_and_changes_nothing() {
    for options in every_kind(SegmentOptions::new().with_capacity(300)) {
      let lender = Lender::default();
      let mut arena = options
        .in_slice::<LocalSegment<'_>>(lender.lend(1000))
        .unwrap();
      let at = write(&arena, b"text");
      for size in [1001, 4000, u32::MAX as usize] {
        assert_eq!(arena.try_truncate(size), Err(no_room(size, 1000)));
      }
      #[cfg(target_pointer_width = "64")]
      assert_eq!(
        arena.try_truncate(1 << 32),
        Err(no_room(u32::MAX as usize, 1000))
      );
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      {
        let err = arena.truncate(1001).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidInput);
        assert!(err.to_string().contains("1000 bytes"), "{err}");
      }
      assert_eq!(arena.capacity(), 300);
      assert_eq!(read(&arena, at), b"text");
    }
  }

  #[test]
  fn another_handle_is_in_the_way_and_a_later_one_sees_the_new_capacity() {
    let mut memory = [MaybeUninit::uninit(); 1000];
    let mut arena = SegmentOptions::new()
      .with_capacity(300)
      .in_slice::<LocalSegment<'_>>(&mut memory)
      .unwrap();
    let other = arena.clone();
    assert_eq!(
      arena.try_truncate(400),
      Err(Error::SharedClones { refs: 2 })
    );
    assert_eq!((arena.capacity(), other.capacity()), (300, 300));
    drop(other);

    arena.try_truncate(400).unwrap();
    let other = arena.clone();
    assert_eq!((arena.capacity(), other.capacity()), (400, 400));
    let at = write(&other, &[7; 350]);
    assert_eq!(read(&arena, at), [7; 350]);
    assert_eq!(arena.allocated(), other.allocated());
  }

  #[test]
  fn what_comes_in_is_zeroed_if_the_arena_wants_zeros_and_blocks_stay() {
    // The slice ends with a page, so Miri would see an access to the next one.
    const WHOLE: usize = 5 * 4096;
    for prefault in [
      PreFault::None,
      PreFault::Bytes(1),
      PreFault::Bytes(6000),
      PreFault::All,
    ] {
      let options = SegmentOptions::new()
        .with_capacity(100)
        .with_prefault(prefault);
      for options in every_kind(options) {
        for zeroed in [false, true] {
          let lender = Lender::default();
          let block = lender.lend(WHOLE);
          fill(block);
          let mut arena = options
            .with_zeroed(zeroed)
            .in_slice::<LocalSegment<'_>>(block)
            .unwrap();
          let at = write(&arena, b"in use");
          let byte = if zeroed { 0 } else { PATTERN };
          for size in [5000, 10_000, 300, WHOLE] {
            let held = arena.capacity();
            arena.try_truncate(size).unwrap();
            assert_eq!(read(&arena, at.clone()), b"in use", "{held} to {size}");
            let data = read(&arena, at.end..size);
            assert!(data == vec![byte; data.len()], "{held} to {size}");
          }
        }
      }
    }
  }

  #[test]
  fn the_free_list_goes_on() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      for options in every_kind(
        SegmentOptions::new()
          .with_capacity(400)
          .with_freelist(freelist),
      ) {
        let mut memory = [MaybeUninit::uninit(); 1000];
        let mut arena = options.in_slice::<LocalSegment<'_>>(&mut memory).unwrap();
        let block = arena.alloc_uninit(100).unwrap().commit();
        let last = write(&arena, b"last");
        // SAFETY: Nobody else has the block.
        assert!(unsafe { arena.dealloc(block.memory_offset(), block.memory_size()) });
        let free = arena.stats().freelist_bytes();
        assert!(free > 0);

        arena.try_truncate(0).unwrap();
        assert_eq!(arena.remaining(), 0);
        assert_eq!(arena.stats().freelist_bytes(), free);
        let again = arena.alloc_uninit(80).unwrap().commit();
        assert!(again.memory_offset() < last.start as u32);

        arena.try_truncate(1000 - 8).unwrap();
        let more = arena.alloc_uninit(500).unwrap().commit();
        assert_eq!(more.memory_offset() as usize, last.end);
        assert_eq!(read(&arena, last), b"last");
      }
    }
  }

  #[test]
  #[cfg(all(target_os = "linux", feature = "memmap", feature = "std", not(miri)))]
  fn prefault_fails_before_zeroing_unbacked_pages() {
    let page = rustix::param::page_size();
    let file = tempfile::tempfile().unwrap();
    file.set_len(page as u64).unwrap();
    // SAFETY: The file is private to this test and mapped exclusively here.
    let mut map = unsafe {
      memmap2::MmapOptions::new()
        .len(4 * page)
        .map_mut(&file)
        .unwrap()
    };

    // Probe whether the kernel supports `MADV_POPULATE_WRITE` on the backed page; without it,
    // `touch_and_keep` falls back to volatile writes that would raise `SIGBUS` on unbacked pages.
    // SAFETY: The first page is backed by `file` and exclusively mapped here.
    if unsafe {
      rustix::mm::madvise(
        map.as_mut_ptr().cast(),
        page,
        rustix::mm::Advice::LinuxPopulateWrite,
      )
    }
    .is_err()
    {
      return;
    }

    // SAFETY: `MaybeUninit<u8>` has the same layout as `u8`, and `map` is exclusively borrowed.
    let slice = unsafe {
      std::slice::from_raw_parts_mut(map.as_mut_ptr().cast::<MaybeUninit<u8>>(), map.len())
    };
    let four_pages = (4 * page) as u32;

    for zeroed in [false, true] {
      let err = SegmentOptions::new()
        .with_zeroed(zeroed)
        .with_prefault(PreFault::All)
        .in_slice::<LocalSegment<'_>>(slice)
        .unwrap_err();
      assert_eq!(
        err,
        Error::OutOfMemory {
          requested: four_pages,
        },
        "creation zeroed={zeroed}"
      );
    }

    for zeroed in [false, true] {
      let mut arena = SegmentOptions::new()
        .with_capacity(page as u32)
        .with_zeroed(zeroed)
        .with_prefault(PreFault::All)
        .in_slice::<LocalSegment<'_>>(slice)
        .unwrap();
      let at = write(&arena, b"kept");
      let allocated = arena.allocated();

      assert_eq!(
        arena.try_truncate(4 * page),
        Err(Error::OutOfMemory {
          requested: four_pages,
        }),
        "try_truncate zeroed={zeroed}"
      );
      let io_err = arena.truncate(4 * page).unwrap_err();
      assert_eq!(
        io_err.kind(),
        std::io::ErrorKind::OutOfMemory,
        "truncate zeroed={zeroed}"
      );
      assert_eq!(arena.capacity(), page);
      assert_eq!(arena.allocated(), allocated);
      assert_eq!(read(&arena, at), b"kept");
    }
  }
}
