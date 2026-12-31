#![allow(dead_code)]

use super::*;
use crate::segment::tests::place::AllocIn;

mod optimistic_slow_path;
mod pessimistic_slow_path;

common_unit_tests!("sync": Segment<'_> {
  type Header = crate::segment::sync::sealed::HeaderV0;
  type SegmentNode = super::SegmentNode;
});

#[test]
fn test_meta_eq() {
  let a_ptr = 1u8;
  let b_ptr = 1u8;
  let a = Meta::new(&a_ptr as _, 2, 3);
  let b = Meta::new(&b_ptr as _, 2, 3);
  assert_ne!(a, b);
}

#[test]
#[cfg(all(target_pointer_width = "64", not(all(loom, test))))]
fn oversized_typed_allocation_preserves_arena() {
  for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = SegmentOptions::new()
      .with_capacity(256)
      .with_freelist(freelist)
      .alloc::<Segment<'static>>()
      .unwrap();
    let allocated = arena.allocated();
    // SAFETY: Oversized type fails validation before touching storage.
    assert!(matches!(
      unsafe { arena.alloc::<[u8; u32::MAX as usize + 1]>() },
      Err(Error::InsufficientSpace { .. })
    ));
    assert_eq!(arena.allocated(), allocated);
  }
}

#[test]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri),
  not(all(loom, test))
))]
fn over_page_aligned_typed_allocation_rejected_on_disk() {
  #[repr(C, align(131072))]
  struct OverPageAligned {
    _byte: u8,
  }

  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("sync_over_page_aligned");
  // SAFETY: Fresh exclusive temporary file for this test.
  let arena = unsafe {
    SegmentOptions::new()
      .with_capacity(512 * 1024)
      .with_read(true)
      .with_write(true)
      .with_create_new(true)
      .map_mut::<Segment<'static>, _>(&path)
  }
  .unwrap();
  assert!(arena.is_ondisk());
  assert!(arena.page_size() < arena::align_of::<OverPageAligned>());
  // SAFETY: Over-page-aligned type fails validation before touching storage.
  assert!(matches!(
    unsafe { arena.alloc::<OverPageAligned>() },
    Err(Error::InsufficientSpace {
      requested: 131072,
      available: 0,
    })
  ));
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_type_in_slow_path_optimistic() {
  crate::segment::tests::in_both_places(|place| {
    crate::segment::tests::reuse::typed::<Segment<'_>>(place, Freelist::Optimistic)
  });
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_type_in_slow_path_pessimistic() {
  crate::segment::tests::in_both_places(|place| {
    crate::segment::tests::reuse::typed::<Segment<'_>>(place, Freelist::Pessimistic)
  });
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_aligned_in_slow_path_optimistic() {
  crate::segment::tests::in_both_places(|place| {
    crate::segment::tests::reuse::aligned::<Segment<'_>>(place, Freelist::Optimistic)
  });
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_aligned_in_slow_path_pessimistic() {
  crate::segment::tests::in_both_places(|place| {
    crate::segment::tests::reuse::aligned::<Segment<'_>>(place, Freelist::Pessimistic)
  });
}

#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_concurrent_create_segments(l: Segment<'_>) {
  use std::sync::{Arc, Barrier};

  let b = Arc::new(Barrier::new(5));
  let allocated = Arc::new(crossbeam_queue::ArrayQueue::new(5));

  // make some segments
  std::thread::scope(|scope| {
    for i in 1..=5 {
      let l = l.clone();
      let b = b.clone();
      let allocated = allocated.clone();
      scope.spawn(move || {
        b.wait();
        let bytes = l.alloc_bytes_owned(i * 50).unwrap();
        let _ = allocated.push(bytes);
      });
    }
  });

  let remaining = l.remaining();
  let mut remaining = l.alloc_bytes(remaining as u32).unwrap();
  unsafe {
    remaining.detach();
  }
  drop(allocated);

  // allocate from segments
  for i in (1..=5).rev() {
    let mut b = l.alloc_bytes(i * 50 - MAX_SEGMENT_NODE_SIZE).unwrap();
    unsafe {
      b.detach();
    }
  }
}

#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_concurrent_acquire_from_segment(l: Segment<'_>) {
  use std::sync::{Arc, Barrier};

  let b = Arc::new(Barrier::new(5));
  let mut allocated = std::vec::Vec::new();

  // make some segments
  for _ in 1..=5 {
    let bytes = l.alloc_bytes(50).unwrap();
    allocated.push(bytes);
  }

  let remaining = l.remaining();
  let mut remaining = l.alloc_bytes(remaining as u32).unwrap();
  unsafe {
    remaining.detach();
  }
  drop(allocated);

  // allocate from segments
  std::thread::scope(|scope| {
    for _ in (1..=5).rev() {
      let l = l.clone();
      let b = b.clone();
      scope.spawn(move || {
        b.wait();
        let mut b = l.alloc_bytes(50 - MAX_SEGMENT_NODE_SIZE).unwrap();
        unsafe {
          b.detach();
        }
        std::thread::yield_now();
      });
    }
  });
}

#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_concurrent_create_segment_and_acquire_from_segment(l: Segment<'_>) {
  use std::sync::{Arc, Barrier};

  let b = Arc::new(Barrier::new(5));
  let allocated = Arc::new(crossbeam_queue::ArrayQueue::new(5));

  // make some segments
  std::thread::scope(|scope| {
    for _ in 1..=5 {
      let l = l.clone();
      let b = b.clone();
      let allocated = allocated.clone();
      scope.spawn(move || {
        b.wait();
        let bytes = l.alloc_bytes_owned(50).unwrap();
        let _ = allocated.push(bytes);
      });
    }
  });

  let remaining = l.remaining();
  let mut remaining = l.alloc_bytes(remaining as u32).unwrap();
  unsafe {
    remaining.detach();
  }
  drop(allocated);

  // allocate from segments
  std::thread::scope(|scope| {
    for _ in (1..=5).rev() {
      let l = l.clone();
      let b = b.clone();
      scope.spawn(move || {
        b.wait();
        let mut b = l.alloc_bytes(50 - MAX_SEGMENT_NODE_SIZE).unwrap();
        unsafe {
          b.detach();
        }
      });
    }
  });
}

#[test]
#[cfg(all(feature = "std", not(all(loom, test))))]
fn test_print_segment_list_optimistic() {
  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(4096)
      .with_freelist(crate::segment::Freelist::Optimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    let mut blocks = Vec::new();
    for i in 1..=3 {
      let mut b = arena.alloc_bytes(i * 100).unwrap();
      unsafe { b.detach() };
      blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
    }

    let remaining = arena.remaining();
    if remaining > 0 {
      let mut b = arena.alloc_bytes(remaining as u32).unwrap();
      unsafe { b.detach() };
    }

    for (offset, size) in blocks {
      unsafe { arena.dealloc(offset, size) };
    }

    arena.print_segment_list();
  });
}

#[test]
#[cfg(all(feature = "std", not(all(loom, test))))]
fn test_print_segment_list_pessimistic() {
  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(4096)
      .with_freelist(crate::segment::Freelist::Pessimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    let mut blocks = Vec::new();
    for i in 1..=3 {
      let mut b = arena.alloc_bytes(i * 100).unwrap();
      unsafe { b.detach() };
      blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
    }

    let remaining = arena.remaining();
    if remaining > 0 {
      let mut b = arena.alloc_bytes(remaining as u32).unwrap();
      unsafe { b.detach() };
    }

    for (offset, size) in blocks {
      unsafe { arena.dealloc(offset, size) };
    }

    arena.print_segment_list();
  });
}

#[test]
#[cfg(all(feature = "std", not(all(loom, test))))]
fn test_print_segment_list_empty() {
  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(4096)
      .with_freelist(crate::segment::Freelist::Optimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    arena.print_segment_list();
  });
}

/// Concurrent allocation and deallocation with the optimistic free list.
#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn test_high_contention_alloc_dealloc_optimistic() {
  use std::sync::{Arc, Barrier};

  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(256 << 10)
      .with_freelist(crate::segment::Freelist::Optimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    let barrier = Arc::new(Barrier::new(8));
    let mut handles = Vec::new();

    for _ in 0..8 {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        b.wait();
        for _ in 0..100 {
          let mut bytes = match a.alloc_bytes(64) {
            Ok(b) => b,
            Err(_) => continue,
          };
          unsafe { bytes.detach() };
          let offset = bytes.buffer_offset() as u32;
          let size = bytes.buffer_capacity() as u32;
          drop(bytes);
          // Immediately dealloc to create freelist contention
          unsafe { a.dealloc(offset, size) };
        }
      }));
    }

    for h in handles {
      h.join().unwrap();
    }
  });
}

/// High contention test with pessimistic freelist
#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn test_high_contention_alloc_dealloc_pessimistic() {
  use std::sync::{Arc, Barrier};

  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(256 << 10)
      .with_freelist(crate::segment::Freelist::Pessimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    let barrier = Arc::new(Barrier::new(8));
    let mut handles = Vec::new();

    for _ in 0..8 {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        b.wait();
        for _ in 0..100 {
          let mut bytes = match a.alloc_bytes(64) {
            Ok(b) => b,
            Err(_) => continue,
          };
          unsafe { bytes.detach() };
          let offset = bytes.buffer_offset() as u32;
          let size = bytes.buffer_capacity() as u32;
          drop(bytes);
          unsafe { a.dealloc(offset, size) };
        }
      }));
    }

    for h in handles {
      h.join().unwrap();
    }
  });
}

/// Concurrent discard_freelist racing with alloc_bytes (optimistic).
#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn test_concurrent_discard_freelist_optimistic() {
  use std::sync::{Arc, Barrier};

  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(256 << 10)
      .with_freelist(crate::segment::Freelist::Optimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    // Pre-populate freelist with many segments
    let mut offsets = Vec::new();
    for _ in 0..200 {
      let mut bytes = arena.alloc_bytes(128).unwrap();
      unsafe { bytes.detach() };
      offsets.push((bytes.buffer_offset() as u32, bytes.buffer_capacity() as u32));
    }
    let remaining = arena.remaining();
    let mut fill = arena.alloc_bytes(remaining as u32).unwrap();
    unsafe { fill.detach() };
    for (offset, size) in offsets {
      unsafe { arena.dealloc(offset, size) };
    }

    let barrier = Arc::new(Barrier::new(3));
    let mut handles = Vec::new();

    // Thread 1: discard_freelist
    {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        b.wait();
        let _ = a.discard_freelist();
      }));
    }

    // Thread 2 & 3: alloc_bytes from freelist
    for _ in 0..2 {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        b.wait();
        for _ in 0..50 {
          let _ = a.alloc_bytes(64);
        }
      }));
    }

    for h in handles {
      h.join().unwrap();
    }
  });
}

/// Concurrent discard_freelist racing with alloc_bytes (pessimistic).
#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn test_concurrent_discard_freelist_pessimistic() {
  use std::sync::{Arc, Barrier};

  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(256 << 10)
      .with_freelist(crate::segment::Freelist::Pessimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    let mut offsets = Vec::new();
    for _ in 0..200 {
      let mut bytes = arena.alloc_bytes(128).unwrap();
      unsafe { bytes.detach() };
      offsets.push((bytes.buffer_offset() as u32, bytes.buffer_capacity() as u32));
    }
    let remaining = arena.remaining();
    let mut fill = arena.alloc_bytes(remaining as u32).unwrap();
    unsafe { fill.detach() };
    for (offset, size) in offsets {
      unsafe { arena.dealloc(offset, size) };
    }

    let barrier = Arc::new(Barrier::new(3));
    let mut handles = Vec::new();

    {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        b.wait();
        let _ = a.discard_freelist();
      }));
    }

    for _ in 0..2 {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        b.wait();
        for _ in 0..50 {
          let _ = a.alloc_bytes(64);
        }
      }));
    }

    for h in handles {
      h.join().unwrap();
    }
  });
}

/// Concurrent slow path allocations racing with each other (pessimistic).
#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn test_concurrent_slow_path_alloc_pessimistic() {
  use std::sync::{Arc, Barrier};

  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(256 << 10)
      .with_freelist(crate::segment::Freelist::Pessimistic)
      .alloc::<Segment<'static>>()
      .unwrap();

    let mut offsets = Vec::new();
    for _ in 0..200 {
      let mut bytes = arena.alloc_bytes(128).unwrap();
      unsafe { bytes.detach() };
      offsets.push((bytes.buffer_offset() as u32, bytes.buffer_capacity() as u32));
    }
    let remaining = arena.remaining();
    let mut fill = arena.alloc_bytes(remaining as u32).unwrap();
    unsafe { fill.detach() };
    for (offset, size) in offsets {
      unsafe { arena.dealloc(offset, size) };
    }

    let barrier = Arc::new(Barrier::new(4));
    let mut handles = Vec::new();

    for _ in 0..4 {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        b.wait();
        for _ in 0..50 {
          let _ = a.alloc_bytes(64);
        }
      }));
    }

    for h in handles {
      h.join().unwrap();
    }
  });
}

#[test]
#[cfg(not(all(loom, test)))]
fn aligned_reuse_skips_node_and_preserves_split_tail() {
  for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = SegmentOptions::new()
      .with_capacity(256)
      .with_unify(true)
      .with_format_version(FormatVersion::V0)
      .with_zeroed(true)
      .with_freelist(freelist)
      .alloc::<Segment<'static>>()
      .unwrap();
    let mut block = arena.alloc_bytes(128).unwrap();
    let offset = block.buffer_offset();
    block.put_slice(&[0xa5; 128]).unwrap();
    let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(block);

    let mut aligned = arena.alloc_aligned_bytes::<u64>(24).unwrap();
    assert_eq!(aligned.buffer_offset(), offset + SEGMENT_NODE_SIZE);
    assert_eq!(aligned.offset(), aligned.buffer_offset());
    // SAFETY: The whole aligned allocation is live, initialized and exclusively ours.
    let contents = unsafe { arena.get_bytes(aligned.offset(), aligned.capacity()) };
    assert!(contents.iter().all(|&byte| byte == 0));
    aligned.put_slice(&[0x5a; 32]).unwrap();

    let tail = arena.alloc_bytes(64).unwrap();
    assert!(tail.buffer_offset() >= aligned.offset() + aligned.capacity());
    assert_eq!(&*aligned, &[0x5a; 32]);
    drop(aligned);
    let reused = arena.alloc_bytes(24).unwrap();
    assert_eq!(reused.buffer_offset(), offset + 2 * SEGMENT_NODE_SIZE);
  }
}

#[cfg(all(loom, test))]
mod loom_freelist {
  use super::*;

  const NODE: u32 = SEGMENT_NODE_SIZE as u32;

  fn full_arena<const N: usize>(
    freelist: Freelist,
    sizes: [u32; N],
  ) -> (Segment<'static>, [u32; N]) {
    let arena = SegmentOptions::new()
      .with_capacity(512)
      .with_unify(true)
      .with_format_version(FormatVersion::V0)
      .with_maximum_retries(1)
      .with_freelist(freelist)
      .alloc::<Segment<'static>>()
      .unwrap();
    let blocks = sizes.map(|size| arena.alloc_bytes(size + NODE).unwrap());
    let offsets = blocks.each_ref().map(|block| block.buffer_offset() as u32);
    let mut fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    // SAFETY: Keep the bump cursor at capacity for the lifetime of this arena.
    unsafe { fill.detach() };
    drop(fill);
    drop(blocks);
    (arena, offsets)
  }

  // Follow exactly the expected links so a cycle or duplicate fails immediately.
  fn assert_list(arena: &Segment<'static>, expected: &[(u32, u32)]) {
    let guard = arena.lock_freelist();
    let mut offset = Link::load(&arena.header_v0().sentinel).next;
    for &(expected_offset, size) in expected {
      assert_eq!(offset, expected_offset);
      let node = guard.link_v0(offset);
      assert_eq!(node.size, size);
      offset = node.next;
    }
    assert_eq!(offset, SENTINEL_SEGMENT_NODE_OFFSET);
  }

  #[test]
  fn pessimistic_adjacent_removals_and_reinsertion() {
    loom::model(|| {
      // Both requests skip prev. A is the predecessor of B until removed.
      let (arena, [prev, a, b]) = full_arena(Freelist::Pessimistic, [24, 64, 96]);
      assert_list(&arena, &[(prev, 24), (a, 64), (b, 96)]);
      let other = arena.clone();
      let worker = loom::thread::spawn(move || {
        let block = other.alloc_bytes(96).unwrap();
        assert_eq!(block.buffer_offset() as u32, b + NODE);
        drop(block);
      });
      let block = arena.alloc_bytes(64).unwrap();
      assert_eq!(block.buffer_offset() as u32, a + NODE);
      drop(block);
      worker.join().unwrap();

      assert_list(
        &arena,
        &[(prev, 24), (a + NODE, 64 - NODE), (b + NODE, 96 - NODE)],
      );
    });
  }

  #[test]
  fn optimistic_head_reinsertion_races_discard() {
    loom::model(|| {
      let (arena, [head, tail]) = full_arena(Freelist::Optimistic, [96, 56]);
      assert_list(&arena, &[(head, 96), (tail, 56)]);
      let other = arena.clone();
      let worker = loom::thread::spawn(move || other.discard_freelist().unwrap());
      let reused = match arena.alloc_bytes(96) {
        Ok(block) => {
          assert_eq!(block.buffer_offset() as u32, head + NODE);
          drop(block);
          true
        }
        Err(Error::InsufficientSpace { .. }) => false,
        Err(e) => panic!("unexpected allocation error: {e}"),
      };
      let discarded = worker.join().unwrap();

      if !reused {
        assert_eq!(discarded, 96 + 56);
        assert_list(&arena, &[]);
      } else if discarded == 56 {
        // Discard ran after removal and before reinsertion.
        assert_list(&arena, &[(head + NODE, 96 - NODE)]);
      } else {
        assert_eq!(discarded, 96 - NODE + 56);
        assert_list(&arena, &[]);
      }
    });
  }

  #[test]
  fn bump_recheck_after_freelist_miss() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      loom::model(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let free_block = arena.alloc_bytes(256 + NODE).unwrap();
        let mut fill = arena.alloc_bytes(arena.remaining() as u32 - 32).unwrap();
        // SAFETY: Keep the middle range live for the lifetime of this arena.
        unsafe { fill.detach() };
        drop(fill);
        let tail = arena.alloc_bytes_owned(32).unwrap();
        assert_eq!(arena.remaining(), 0);
        drop(free_block);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          drop(tail);
          if let Ok(mut big) = other.alloc_bytes(256) {
            // SAFETY: Keep the concurrent winner detached so Loom explores only the allocation race.
            unsafe { big.detach() };
          }
        });

        // Either the 256-byte freelist segment or the rolled-back 32-byte tail
        // is continuously available across every interleaving.
        let mut small = arena.alloc_bytes(32).unwrap();
        assert_eq!(small.capacity(), 32);
        // SAFETY: Detach before join to avoid extra post-race freelist contention.
        unsafe { small.detach() };
        drop(small);
        worker.join().unwrap();
      });
    }
  }

  #[test]
  fn alternating_freelist_and_bump_never_exhausts() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(3);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_minimum_segment_size(1)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let seg_a = arena.alloc_bytes(72 + NODE).unwrap();
        let mut fill = arena.alloc_bytes(arena.remaining() as u32 - 64).unwrap();
        // SAFETY: Keep the middle range live for the lifetime of this arena.
        unsafe { fill.detach() };
        drop(fill);
        let tail = arena.alloc_bytes_owned(64).unwrap();
        assert_eq!(arena.remaining(), 0);
        drop(seg_a);
        // Saturate discarded ahead of the race so worker reinsertion avoids extra CAS branches.
        arena.increase_discarded(u32::MAX);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          drop(tail);
          if let Ok(seg) = other.alloc_bytes(72) {
            drop(seg);
            if let Ok(mut bump) = other.alloc_bytes(64) {
              // SAFETY: Keep detached so Loom focuses on the alternating-space race.
              unsafe { bump.detach() };
            }
          }
        });

        // At least 64 bytes remain continuously available across either the freelist
        // or the bump tail under every interleaving.
        let mut got = arena.alloc_bytes(64).unwrap();
        assert_eq!(got.capacity(), 64);
        // SAFETY: Detach before join to avoid extra post-race freelist contention.
        unsafe { got.detach() };
        drop(got);
        worker.join().unwrap();
      });
    }
  }

  #[test]
  fn dealloc_rechecks_tail_after_sampling_minimum_segment_size() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      loom::model(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_minimum_segment_size(16)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let align = arena::align_of::<SegmentNode>() as u32;
        let block_size = 120 + NODE;
        let base_fill = arena.remaining() as u32 - block_size - 8;
        let block_start = (arena.allocated() as u32 + base_fill) & !(align - 1);
        let fill_size = block_start - arena.allocated() as u32;
        let mut fill = arena.alloc_bytes(fill_size).unwrap();
        // SAFETY: Keep the prefix live for the lifetime of this arena.
        unsafe { fill.detach() };
        drop(fill);
        let block = arena.alloc_bytes_owned(block_size).unwrap();
        assert_eq!(block.buffer_offset() % arena::align_of::<SegmentNode>(), 0);
        let tail = arena.alloc_bytes_owned(arena.remaining() as u32).unwrap();
        assert_eq!(arena.remaining(), 0);
        // Saturate discarded ahead of the race so freelist insertion avoids CAS branches.
        arena.increase_discarded(u32::MAX);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          drop(tail);
          other.set_minimum_segment_size(121);
        });

        drop(block);
        worker.join().unwrap();

        // Every sequential ordering leaves at least 120 bytes reclaimable, either
        // via the freelist or via tail rollback.
        let mut got = arena.alloc_bytes(120).unwrap();
        assert_eq!(got.capacity(), 120);
        // SAFETY: Detach so Loom does not explore post-assertion teardown.
        unsafe { got.detach() };
      });
    }
  }

  #[test]
  fn set_minimum_segment_size_oscillation_never_discards_reclaimable_block() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(3);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_minimum_segment_size(16)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let align = arena::align_of::<SegmentNode>() as u32;
        let block_a_size = 56 + NODE;
        let base_fill = arena.remaining() as u32 - block_a_size - 32;
        let block_a_start = (arena.allocated() as u32 + base_fill) & !(align - 1);
        let fill_size = block_a_start - arena.allocated() as u32;
        let mut fill = arena.alloc_bytes(fill_size).unwrap();
        // SAFETY: Keep the prefix live for the lifetime of this arena.
        unsafe { fill.detach() };
        drop(fill);
        let block_a = arena.alloc_bytes_owned(block_a_size).unwrap();
        assert_eq!(
          block_a.buffer_offset() % arena::align_of::<SegmentNode>(),
          0
        );
        let tail_b_len = arena.remaining() as u32;
        let tail_b = arena.alloc_bytes_owned(tail_b_len).unwrap();
        assert_eq!(arena.remaining(), 0);
        // Saturate discarded ahead of the race so freelist insertion avoids CAS branches.
        arena.increase_discarded(u32::MAX);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          drop(tail_b);
          other.set_minimum_segment_size(57);
          other.set_minimum_segment_size(16);
          let mut reused = other.alloc_bytes(tail_b_len).unwrap();
          // SAFETY: Detach so Loom focuses on the race without post-race teardown.
          unsafe { reused.detach() };
        });

        drop(block_a);
        worker.join().unwrap();

        // Every sequential placement of `drop(block_a)` leaves at least 56 bytes available.
        let mut got = arena.alloc_bytes(56).unwrap();
        assert_eq!(got.capacity(), 56);
        // SAFETY: Detach so Loom does not explore post-assertion teardown.
        unsafe { got.detach() };
      });
    }
  }

  #[test]
  fn rejected_dealloc_publishes_discarded_before_unlock() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      loom::model(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_minimum_segment_size(64)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let align = arena::align_of::<SegmentNode>() as u32;
        let block_size = 56 + NODE;
        let pad_len = (align - (arena.allocated() as u32 % align)) % align;
        if pad_len > 0 {
          let mut pad = arena.alloc_bytes(pad_len).unwrap();
          // SAFETY: Keep alignment padding live for the lifetime of this arena.
          unsafe { pad.detach() };
        }
        let block = arena.alloc_bytes_owned(block_size).unwrap();
        assert_eq!(block.buffer_offset() % arena::align_of::<SegmentNode>(), 0);
        let mut fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
        // SAFETY: Keep the tail live so `block` cannot roll back the bump cursor.
        unsafe { fill.detach() };
        drop(fill);
        assert_eq!(arena.remaining(), 0);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          other.set_minimum_segment_size(32);
          other.discarded()
        });

        drop(block);
        let observed_discarded = worker.join().unwrap();

        if observed_discarded < block_size {
          // Worker lowered `min_segment_size` before `drop(block)` acquired `FreelistGuard`,
          // so `drop(block)` must have recycled the 56-byte payload into the freelist.
          let mut got = arena.alloc_bytes(56).unwrap();
          assert_eq!(got.capacity(), 56);
          // SAFETY: Detach so Loom does not explore post-assertion teardown.
          unsafe { got.detach() };
        }
      });
    }
  }

  #[test]
  fn discarded_serializes_with_pending_dealloc_decision() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      loom::model(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_minimum_segment_size(64)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let x_start = arena.allocated();
        // 4 bytes is smaller than `SegmentNode`, so non-tail deallocation must discard it.
        let x = arena.alloc_bytes_owned(4).unwrap();
        assert_eq!(x.buffer_offset(), x_start);
        let y = arena.alloc_bytes_owned(8).unwrap();
        assert_eq!(y.buffer_offset(), x_start + 4);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          drop(y);
          other.discarded()
        });

        drop(x);
        let observed_discarded = worker.join().unwrap();
        let final_allocated = arena.allocated();

        // Every sequential ordering either rolls `x` back to `x_start` (`y` before `x`)
        // or discards `x` before `worker`'s `discarded()` read (`x` before `y`).
        assert!(
          final_allocated == x_start || observed_discarded >= 4,
          "impossible history for {freelist:?}: final_allocated={final_allocated}, x_start={x_start}, observed_discarded={observed_discarded}"
        );
      });
    }
  }

  #[test]
  fn none_and_discard_dealloc_serializes_with_discarded() {
    for freelist in [Freelist::None, Freelist::Discard] {
      loom::model(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let mut a = arena.alloc_bytes(4).unwrap();
        let a_offset = a.buffer_offset() as u32;
        let a_size = a.buffer_capacity() as u32;
        // SAFETY: Detach so this test drives `dealloc` directly across both `None` and `Discard`.
        unsafe { a.detach() };
        drop(a);

        let mut b = arena.alloc_bytes(8).unwrap();
        let b_offset = b.buffer_offset() as u32;
        let b_size = b.buffer_capacity() as u32;
        assert_eq!(b_offset, a_offset + a_size);
        // SAFETY: Detach so the worker thread owns the exclusive deallocation of `b`.
        unsafe { b.detach() };
        drop(b);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          // SAFETY: `b` was detached above and has no remaining references.
          assert!(unsafe { other.dealloc(b_offset, b_size) });
          other.discarded()
        });

        // SAFETY: `a` was detached above and has no remaining references.
        assert!(unsafe { arena.dealloc(a_offset, a_size) });
        let observed_discarded = worker.join().unwrap();
        let final_allocated = arena.allocated();

        assert!(
          final_allocated == a_offset as usize || observed_discarded >= a_size,
          "impossible history for {freelist:?}: final_allocated={final_allocated}, a_offset={a_offset}, observed_discarded={observed_discarded}"
        );
      });
    }
  }

  #[test]
  fn slow_path_prefers_recovered_bump_before_splitting_freelist() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      loom::model(move || {
        let arena = SegmentOptions::new()
          .with_capacity(1024)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_minimum_segment_size(16)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let align = arena::align_of::<SegmentNode>() as u32;
        let pad_len = (align - (arena.allocated() as u32 % align)) % align;
        if pad_len > 0 {
          let mut pad = arena.alloc_bytes(pad_len).unwrap();
          // SAFETY: Keep alignment padding live for the lifetime of this arena.
          unsafe { pad.detach() };
        }
        let big = arena.alloc_bytes_owned(248 + NODE).unwrap();
        assert_eq!(big.buffer_offset() % arena::align_of::<SegmentNode>(), 0);
        let sep_len = arena.remaining() as u32 - 64;
        let mut sep = arena.alloc_bytes(sep_len).unwrap();
        // SAFETY: Keep the separator live so `big` stays non-tail while `tail` rolls back.
        unsafe { sep.detach() };
        drop(sep);
        let tail = arena.alloc_bytes_owned(64).unwrap();
        assert_eq!(arena.remaining(), 0);
        // Saturate discarded ahead of the race so freelist insertion avoids CAS branches.
        arena.increase_discarded(u32::MAX);

        let worker = loom::thread::spawn(move || {
          drop(tail);
          drop(big);
        });

        if let Ok(mut small) = arena.alloc_bytes(64) {
          // SAFETY: Detach so Loom does not explore post-race teardown of `small`.
          unsafe { small.detach() };
        }
        worker.join().unwrap();

        // Every sequential ordering of the 64-byte request and `drop(tail); drop(big)`
        // leaves the 248-byte segment intact in the freelist.
        let mut large = arena.alloc_bytes(248).unwrap();
        assert_eq!(large.capacity(), 248);
        // SAFETY: Detach so Loom does not explore post-assertion teardown.
        unsafe { large.detach() };
      });
    }
  }
}

#[cfg(all(loom, test))]
#[test]
fn loom_offset_v1_witness_active() {
  loom::model(|| {
    let arena = SegmentOptions::new()
      .with_capacity(256)
      .with_unify(false)
      .with_freelist(Freelist::Optimistic)
      .alloc::<Segment<'static>>()
      .unwrap();
    assert_eq!(arena.version(), FormatVersion::V1 as u16);
    let mut sb = arena
      .sub_bump(core::num::NonZeroU32::new(64).unwrap())
      .unwrap();
    let mut v = sb.alloc_uninit(16).unwrap();
    v.put_u64_le(0xDEAD_BEEF).unwrap();
    let span = v.commit();
    assert_eq!(span.len(), 8);
    let _ = sb.flush();

    let unified = SegmentOptions::new()
      .with_capacity(1024)
      .with_unify(true)
      .with_freelist(Freelist::Optimistic)
      .alloc::<Segment<'static>>()
      .unwrap();
    assert_eq!(unified.version(), FormatVersion::V1 as u16);
    let mut b = unified.alloc_uninit(16).unwrap();
    b.put_u32_le(7).unwrap();
    let _ = b.commit();
  });
}

#[cfg(all(loom, test))]
mod loom_offset_v1 {
  use core::num::NonZeroU32;

  use super::*;

  fn assert_v1_bijection_and_conservation(arena: &Segment<'static>, live_bytes: u32) {
    let stats = arena.stats();
    assert_eq!(stats.allocated() + stats.remaining(), stats.capacity());
    assert_eq!(
      stats.allocated() - stats.data_offset(),
      live_bytes + stats.freelist_bytes() + stats.discarded()
    );

    let guard = arena.lock_freelist();
    let header = arena.header_v1();
    let mut all_nodes = std::vec::Vec::new();
    let mut cur = header.all_free_head.load(Ordering::Acquire);
    let mut prev = SENTINEL_SEGMENT_NODE_OFFSET;
    let mut all_bytes = 0u32;
    while cur != SENTINEL_SEGMENT_NODE_OFFSET {
      // SAFETY: Validated v1 node offset under `FreelistGuard`.
      let node = unsafe { ptr::read(arena.ptr.add(cur as usize).cast::<freelist::NodeV1>()) };
      assert_eq!(node.prev_all(), prev);
      assert!(node.total_size >= freelist::NODE_V1_SIZE);
      all_nodes.push((cur, node.total_size));
      all_bytes += node.span_size();
      prev = cur;
      cur = node.next_all;
    }
    assert_eq!(all_nodes.len() as u32, stats.freelist_nodes());
    assert_eq!(all_bytes, stats.freelist_bytes());

    let mut bin_nodes = std::vec::Vec::new();
    arena.with_segregated_index(|idx| {
      for fl in 0..freelist::FL_COUNT {
        let fl_bit = (idx.fl_bitmap & (1u32 << fl)) != 0;
        assert_eq!(fl_bit, idx.sl_bitmap[fl] != 0);
        for sl in 0..freelist::SL_LEN {
          let bin = fl * freelist::SL_LEN + sl;
          let sl_bit = (idx.sl_bitmap[fl] & (1u8 << sl)) != 0;
          assert_eq!(sl_bit, idx.heads[bin] != freelist::SENTINEL_OFFSET);
          let mut bcur = idx.heads[bin];
          while bcur != freelist::SENTINEL_OFFSET {
            // SAFETY: Validated v1 node offset under `FreelistGuard`.
            let node =
              unsafe { ptr::read(arena.ptr.add(bcur as usize).cast::<freelist::NodeV1>()) };
            assert_eq!(freelist::mapping_insert(node.total_size), (fl, sl));
            bin_nodes.push((bcur, node.total_size));
            bcur = node.next_bin;
          }
        }
      }
    });
    drop(guard);

    all_nodes.sort_unstable();
    bin_nodes.sort_unstable();
    assert_eq!(all_nodes, bin_nodes);
  }

  #[test]
  fn sub_bump_refill_abort_trim_flush() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(3);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(false)
          .with_minimum_segment_size(16)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          let mut sb = other.sub_bump(NonZeroU32::new(64).unwrap()).unwrap();
          let mut v = sb.alloc_uninit(24).unwrap();
          v.put_u64_le(1).unwrap();
          let span = v.commit_and_trim();
          let aborted = sb.alloc_uninit(16).unwrap();
          drop(aborted);
          let _ = sb.flush();
          span
        });

        let mut sb = arena.sub_bump(NonZeroU32::new(64).unwrap()).unwrap();
        let mut v = sb.alloc_uninit(24).unwrap();
        v.put_u64_le(2).unwrap();
        let main_span = v.commit_and_trim();
        let _ = sb.flush();
        let worker_span = worker.join().unwrap();

        let a_end = main_span.memory_offset() + main_span.memory_size();
        let b_end = worker_span.memory_offset() + worker_span.memory_size();
        assert!(
          a_end <= worker_span.memory_offset() || b_end <= main_span.memory_offset(),
          "sub-bump spans must remain disjoint"
        );
        assert_v1_bijection_and_conservation(
          &arena,
          main_span.memory_size() + worker_span.memory_size(),
        );
      });
    }
  }

  #[test]
  fn multi_bin_segregated_alloc_dealloc() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(2);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(false)
          .with_minimum_segment_size(16)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let mut pad = arena.alloc_bytes(7).unwrap();
        // SAFETY: Keep 7-byte prefix live so subsequent allocations start 8-byte aligned.
        unsafe { pad.detach() };
        let live_pad = pad.buffer_capacity() as u32;
        drop(pad);

        let b1 = arena.alloc_bytes_owned(32).unwrap();
        let b2 = arena.alloc_bytes_owned(80).unwrap();
        let mut fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
        let live_fill = fill.buffer_capacity() as u32;
        // SAFETY: Keep bump tail pinned so allocations exercise the segregated freelist.
        unsafe { fill.detach() };
        drop(fill);
        drop(b1);
        drop(b2);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          let got = other.alloc_uninit(32).unwrap();
          let span = got.commit();
          // SAFETY: Span belongs exclusively to this worker.
          unsafe { other.dealloc(span.memory_offset(), span.memory_size()) };
        });

        let got = arena.alloc_uninit(48).unwrap();
        let span = got.commit();
        // SAFETY: Span belongs exclusively to the main thread.
        unsafe { arena.dealloc(span.memory_offset(), span.memory_size()) };
        worker.join().unwrap();

        assert_v1_bijection_and_conservation(&arena, live_pad + live_fill);
      });
    }
  }

  #[test]
  fn min_segment_size_oscillation_and_discarded() {
    for freelist in [
      Freelist::None,
      Freelist::Discard,
      Freelist::Optimistic,
      Freelist::Pessimistic,
    ] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(3);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(256)
          .with_unify(false)
          .with_minimum_segment_size(16)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let mut pad = arena.alloc_bytes(7).unwrap();
        // SAFETY: Align following block to 8 bytes.
        unsafe { pad.detach() };
        drop(pad);

        let mut a = arena.alloc_bytes(24).unwrap();
        let a_off = a.buffer_offset() as u32;
        let a_sz = a.buffer_capacity() as u32;
        // SAFETY: Ownership transferred to manual `dealloc`.
        unsafe { a.detach() };
        drop(a);

        let mut tail = arena.alloc_bytes(16).unwrap();
        let t_off = tail.buffer_offset() as u32;
        let t_sz = tail.buffer_capacity() as u32;
        // SAFETY: Ownership transferred to worker thread.
        unsafe { tail.detach() };
        drop(tail);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          // SAFETY: Worker exclusively owns `tail`.
          let _ = unsafe { other.dealloc(t_off, t_sz) };
          other.set_minimum_segment_size(48);
          other.discarded()
        });

        // SAFETY: Main thread exclusively owns `a`.
        let _ = unsafe { arena.dealloc(a_off, a_sz) };
        let observed_discarded = worker.join().unwrap();
        let final_stats = arena.stats();

        if matches!(freelist, Freelist::None | Freelist::Discard) {
          assert!(
            final_stats.allocated() == a_off || observed_discarded >= a_sz,
            "dealloc must either roll back or publish discarded"
          );
        } else {
          assert!(
            final_stats.allocated() == a_off
              || final_stats.freelist_bytes() >= a_sz
              || final_stats.discarded() >= a_sz
          );
        }
      });
    }
  }

  #[test]
  fn slow_path_prefers_recovered_bump_tail() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(3);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(false)
          .with_minimum_segment_size(16)
          .with_maximum_retries(1)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let mut pad = arena.alloc_bytes(7).unwrap();
        // SAFETY: Align following block to 8 bytes.
        unsafe { pad.detach() };
        drop(pad);

        let big = arena.alloc_bytes_owned(160).unwrap();
        let sep_len = arena.remaining() as u32 - 32;
        let mut sep = arena.alloc_bytes(sep_len).unwrap();
        // SAFETY: Keep separator live so `big` stays non-tail.
        unsafe { sep.detach() };
        drop(sep);
        let tail = arena.alloc_bytes_owned(32).unwrap();
        assert_eq!(arena.remaining(), 0);
        arena.increase_discarded(u32::MAX);

        let worker = loom::thread::spawn(move || {
          drop(tail);
          drop(big);
        });

        if let Ok(mut small) = arena.alloc_bytes(32) {
          // SAFETY: Detach so Loom focuses on the recovery preference race.
          unsafe { small.detach() };
        }
        worker.join().unwrap();

        let mut large = arena.alloc_bytes(160).unwrap();
        assert_eq!(large.capacity(), 160);
        // SAFETY: Detach to avoid post-assertion freelist branches.
        unsafe { large.detach() };
      });
    }
  }

  #[test]
  fn vacant_contiguous_abort_and_reclaim_tail() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(2);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(false)
          .with_minimum_segment_size(16)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let (layout, p0) = ContiguousLayout::new().push_typed::<u64>().unwrap();
        let (layout, p1) = layout.push_bytes(48).unwrap();

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          let mut v = other.alloc_uninit(40).unwrap();
          v.put_u64_le(7).unwrap();
          drop(v);
        });

        let mut res = arena.alloc_contiguous(&layout).unwrap();
        res.part_as_uninit_mut::<u64>(p0).unwrap().write(42);
        res.part_vacant(p1).unwrap().put_slice(b"trim").unwrap();
        let pub_span = res.commit_trim_last(4).unwrap();
        worker.join().unwrap();

        assert_v1_bijection_and_conservation(&arena, pub_span.memory_size());
      });
    }
  }

  #[test]
  fn discard_freelist_stats_and_dealloc_linearizable() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let mut builder = loom::model::Builder::new();
      builder.preemption_bound = Some(2);
      builder.check(move || {
        let arena = SegmentOptions::new()
          .with_capacity(512)
          .with_unify(false)
          .with_minimum_segment_size(16)
          .with_freelist(freelist)
          .alloc::<Segment<'static>>()
          .unwrap();
        let mut pad = arena.alloc_bytes(7).unwrap();
        // SAFETY: Align blocks to 8 bytes.
        unsafe { pad.detach() };
        let live_pad = pad.buffer_capacity() as u32;
        drop(pad);

        let a = arena.alloc_bytes_owned(32).unwrap();
        let b = arena.alloc_bytes_owned(48).unwrap();
        let mut fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
        let live_fill = fill.buffer_capacity() as u32;
        // SAFETY: Pin bump tail so deallocs enter the freelist.
        unsafe { fill.detach() };
        drop(fill);
        drop(a);

        let other = arena.clone();
        let worker = loom::thread::spawn(move || {
          let _ = other.discard_freelist().unwrap();
          other.stats()
        });

        drop(b);
        let mid_stats = worker.join().unwrap();
        assert_eq!(
          mid_stats.allocated() + mid_stats.remaining(),
          mid_stats.capacity()
        );
        assert_eq!(
          mid_stats.freelist_nodes() == 0,
          mid_stats.freelist_bytes() == 0
        );
        assert_v1_bijection_and_conservation(&arena, live_pad + live_fill);
      });
    }
  }
}

/// Test SegmentNode Debug impl for sync Segment
#[test]
#[cfg(not(all(loom, test)))]
fn test_sync_segment_node_debug() {
  use crate::segment::sync::AtomicU64;
  let node = SegmentNode {
    size_and_next: AtomicU64::new(encode_segment_node(100, 200)),
  };
  let debug_str = format!("{:?}", node);
  assert!(debug_str.contains("SegmentNode"));
  assert!(debug_str.contains("size"));
  assert!(debug_str.contains("next"));
}

#[test]
fn test_non_zero_offset() {
  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(4096)
      .alloc::<Segment<'static>>()
      .unwrap();
    let buf = arena.alloc_bytes(16).unwrap();
    let ptr = buf.as_ptr();
    let offset = unsafe { arena.non_zero_offset(ptr) };
    // An allocation in the arena should have a non-zero offset (header comes first)
    assert!(offset.is_some());
    assert!(offset.unwrap().get() > 0);
  });
}

#[test]
#[cfg(feature = "allocator_api2")]
fn test_allocator_api2_basic() {
  #[allow(unused_imports)]
  use allocator_api2::alloc::Allocator as Api2Allocator;

  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(4096)
      .alloc::<Segment<'static>>()
      .unwrap();

    let b = allocator_api2::boxed::Box::new_in(42u64, &arena);
    assert_eq!(*b, 42);
    drop(b);

    let mut v = allocator_api2::vec::Vec::new_in(&arena);
    v.push(1u32);
    v.push(2);
    v.push(3);
    assert_eq!(&v[..], &[1, 2, 3]);
    drop(v);
  });
}

#[test]
#[cfg(feature = "allocator_api2")]
fn test_allocator_api2_aligned() {
  use allocator_api2::alloc::Allocator as Api2Allocator;
  use core::alloc::Layout;

  crate::segment::tests::run(|| {
    let arena = SegmentOptions::new()
      .with_capacity(8192)
      .alloc::<Segment<'static>>()
      .unwrap();

    for align in [1, 2, 4, 8, 16, 32, 64] {
      let layout = Layout::from_size_align(64, align).unwrap();
      let ptr = arena.allocate(layout).unwrap();
      assert!((ptr.as_ptr().cast::<u8>() as usize).is_multiple_of(align));
      unsafe { arena.deallocate(ptr.cast(), layout) };
    }
  });
}
