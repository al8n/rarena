#![allow(dead_code)]

use super::*;

common_unit_tests!("unsync": Arena {
  type Header = crate::offset::unsync::sealed::Header;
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
    let arena = Options::new()
      .with_capacity(256)
      .with_freelist(freelist)
      .alloc::<Arena>()
      .unwrap();
    let allocated = arena.allocated();
    // RefMut contains an inline MaybeUninit<T>, so use the same private allocation
    // path without placing the oversized return type on the test thread's stack.
    assert!(matches!(
      arena.alloc_in::<[u8; u32::MAX as usize + 1]>(),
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
  let path = dir.path().join("unsync_over_page_aligned");
  // SAFETY: Fresh exclusive temporary file for this test.
  let arena = unsafe {
    Options::new()
      .with_capacity(512 * 1024)
      .with_read(true)
      .with_write(true)
      .with_create_new(true)
      .map_mut::<Arena, _>(&path)
  }
  .unwrap();
  assert!(arena.is_ondisk());
  assert!(arena.page_size() < mem::align_of::<OverPageAligned>());
  // Exercise `alloc_in` directly so `RefMut<OverPageAligned>` is not placed on the stack.
  assert!(matches!(
    arena.alloc_in::<OverPageAligned>(),
    Err(Error::InsufficientSpace {
      requested: 131072,
      available: 0,
    })
  ));
}

fn truncate(mut arena: Arena) {
  let mut b = arena.alloc_bytes(100).unwrap();
  b.set_len(100);
  b.fill(1);
  unsafe {
    b.detach();
  }
  let offset = b.offset();
  drop(b);

  let allocated = arena.allocated();
  let _ = arena.truncate(2048);

  assert_eq!(arena.allocated(), allocated);
  assert_eq!(arena.capacity(), 2048);

  unsafe {
    assert_eq!(arena.get_bytes(offset, 100), [1u8; 100]);
  }

  let _ = arena.truncate(0);
  assert_eq!(arena.allocated(), allocated);
  assert_eq!(arena.capacity(), allocated);

  unsafe {
    assert_eq!(arena.get_bytes(offset, 100), [1u8; 100]);
  }

  let err = arena.alloc_bytes(10).unwrap_err();
  assert!(matches!(err, Error::InsufficientSpace { .. }));

  let _ = arena.truncate(allocated + 100);
  assert_eq!(arena.allocated(), allocated);
  assert_eq!(arena.capacity(), allocated + 100);

  let b = arena.alloc_bytes(10).unwrap();
  assert_eq!(b.capacity(), 10);
}

#[test]
fn test_truncate_vec() {
  crate::offset::tests::run(|| {
    let arena = Options::new().with_capacity(1024).alloc::<Arena>().unwrap();
    truncate(arena);
  });
}

#[test]
fn test_truncate_vec_unify() {
  crate::offset::tests::run(|| {
    let arena = Options::new()
      .with_capacity(1024)
      .with_unify(true)
      .alloc::<Arena>()
      .unwrap();
    truncate(arena);
  })
}

#[test]
#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
fn test_truncate_map_anon() {
  crate::offset::tests::run(|| {
    let arena = Options::new()
      .with_capacity(1024)
      .map_anon::<Arena>()
      .unwrap();
    truncate(arena);
  })
}

#[test]
#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
fn test_truncate_map_anon_unify() {
  crate::offset::tests::run(|| {
    let arena = Options::new()
      .with_capacity(1024)
      .with_unify(true)
      .map_anon::<Arena>()
      .unwrap();
    truncate(arena);
  })
}

#[test]
#[cfg(not(all(loom, test)))]
fn tiny_tail_is_rejected_before_node_alignment() {
  let arena = Options::new().with_capacity(128).alloc::<Arena>().unwrap();
  // These segment checks reject the range without accessing storage at the offset.
  let last_aligned = u32::MAX - 7;
  for (offset, size, charge) in [
    (0, 1, 0),
    (last_aligned, 0, 0),
    (last_aligned, 1, 1),
    (last_aligned - 1, 8, 8),
  ] {
    let before = arena.discarded();
    assert!(!arena.validate_segment(offset, size));
    assert_eq!(arena.discarded(), before);
    assert!(matches!(arena.try_new_segment(offset, size), Err(c) if c == charge));
    assert_eq!(arena.discarded(), before + charge);
  }
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_type_in_slow_path() {
  crate::offset::tests::reuse::typed::<Arena>(Freelist::Optimistic);
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_type_in_slow_path_pessimistic() {
  crate::offset::tests::reuse::typed::<Arena>(Freelist::Pessimistic);
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_aligned_in_slow_path() {
  crate::offset::tests::reuse::aligned::<Arena>(Freelist::Optimistic);
}

#[test]
#[cfg(not(all(loom, test)))]
fn test_alloc_aligned_in_slow_path_pessimistic() {
  crate::offset::tests::reuse::aligned::<Arena>(Freelist::Pessimistic);
}

#[test]
#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[cfg_attr(miri, ignore)]
fn test_truncate_map() {
  crate::offset::tests::run(|| {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path().join("test_unsync_truncate_map");
    let arena = unsafe {
      Options::new()
        .with_capacity(1024)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<Arena, _>(&p)
        .unwrap()
    };
    truncate(arena);
  })
}

#[test]
#[cfg(all(feature = "std", not(all(loom, test))))]
fn test_print_segment_list_optimistic() {
  crate::offset::tests::run(|| {
    let arena = Options::new()
      .with_capacity(4096)
      .with_freelist(crate::offset::Freelist::Optimistic)
      .alloc::<Arena>()
      .unwrap();

    // Create segments by allocating, detaching, then deallocating
    let mut blocks = Vec::new();
    for i in 1..=3 {
      let mut b = arena.alloc_bytes(i * 100).unwrap();
      unsafe { b.detach() };
      blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
    }

    // Fill remaining
    let remaining = arena.remaining();
    if remaining > 0 {
      let mut b = arena.alloc_bytes(remaining as u32).unwrap();
      unsafe { b.detach() };
    }

    // Dealloc to create freelist entries
    for (offset, size) in blocks {
      unsafe { arena.dealloc(offset, size) };
    }

    // print_segment_list traverses the freelist and prints nodes
    arena.print_segment_list();
  });
}

#[test]
#[cfg(all(feature = "std", not(all(loom, test))))]
fn test_print_segment_list_pessimistic() {
  crate::offset::tests::run(|| {
    let arena = Options::new()
      .with_capacity(4096)
      .with_freelist(crate::offset::Freelist::Pessimistic)
      .alloc::<Arena>()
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
  crate::offset::tests::run(|| {
    let arena = Options::new()
      .with_capacity(4096)
      .with_freelist(crate::offset::Freelist::Optimistic)
      .alloc::<Arena>()
      .unwrap();

    // Print empty freelist - exercises the sentinel-only path
    arena.print_segment_list();
  });
}

/// Test SegmentNode Debug impl for unsync Arena
#[test]
#[cfg(not(all(loom, test)))]
fn test_unsync_segment_node_debug() {
  let node = SegmentNode(UnsafeCell::new(encode_segment_node(100, 200)));
  let debug_str = format!("{:?}", node);
  assert!(debug_str.contains("SegmentNode"));
  assert!(debug_str.contains("offset"));
  assert!(debug_str.contains("next"));
}

#[test]
fn test_non_zero_offset() {
  crate::offset::tests::run(|| {
    let arena = Options::new().with_capacity(4096).alloc::<Arena>().unwrap();
    let buf = arena.alloc_bytes(16).unwrap();
    let ptr = buf.as_ptr();
    let offset = unsafe { arena.non_zero_offset(ptr) };
    assert!(offset.is_some());
    assert!(offset.unwrap().get() > 0);
  });
}

#[test]
#[cfg(feature = "allocator_api2")]
#[allow(unused_imports)]
fn test_allocator_api2_basic() {
  use allocator_api2::alloc::Allocator as Api2Allocator;

  crate::offset::tests::run(|| {
    let arena = Options::new().with_capacity(4096).alloc::<Arena>().unwrap();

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

  crate::offset::tests::run(|| {
    let arena = Options::new().with_capacity(8192).alloc::<Arena>().unwrap();

    for align in [1, 2, 4, 8, 16, 32, 64] {
      let layout = Layout::from_size_align(64, align).unwrap();
      let ptr = arena.allocate(layout).unwrap();
      assert!((ptr.as_ptr().cast::<u8>() as usize).is_multiple_of(align));
      unsafe { arena.deallocate(ptr.cast(), layout) };
    }
  });
}

#[test]
#[cfg(not(all(loom, test)))]
fn zero_size_freelist_nodes_are_spliced_in_memory() {
  // Leading zero-size node on Optimistic and Pessimistic paths.
  for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = Options::new()
      .with_capacity(256)
      .with_unify(true)
      .with_freelist(policy)
      .alloc::<Arena>()
      .unwrap();
    let b1 = arena.alloc_bytes(32).unwrap();
    let b2 = arena.alloc_bytes(48).unwrap();
    let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(b1);
    drop(b2);

    let (head_off, next_off, live_size) = if policy == Freelist::Optimistic {
      (64u32, 32u32, 24u32)
    } else {
      (32u32, 64u32, 40u32)
    };
    *arena.get_segment_node(head_off).as_inner_ref_mut() =
      encode_segment_node(REMOVED_SEGMENT_NODE, next_off);

    let got = arena.alloc_bytes(live_size).unwrap();
    assert_eq!(got.offset(), next_off as usize + SEGMENT_NODE_SIZE);
    assert_eq!(arena.discard_freelist().unwrap(), 0);
  }

  // Interior zero-size node spliced during optimistic and pessimistic dealloc insertion.
  for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = Options::new()
      .with_capacity(256)
      .with_unify(true)
      .with_freelist(policy)
      .alloc::<Arena>()
      .unwrap();
    let b0 = arena.alloc_bytes(28).unwrap();
    let _pad = arena.alloc_bytes(4).unwrap();
    let b1 = arena.alloc_bytes(32).unwrap();
    let b2 = arena.alloc_bytes(48).unwrap();
    let b3 = arena.alloc_bytes(32).unwrap();
    let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(b0);
    drop(b1);
    drop(b2);

    // b0 -> 32 (20B), b1 -> 64 (24B), b2 -> 96 (40B); mark middle node 64 zero-size.
    let next_after_mid = if policy == Freelist::Optimistic {
      32u32
    } else {
      96u32
    };
    *arena.get_segment_node(64).as_inner_ref_mut() =
      encode_segment_node(REMOVED_SEGMENT_NODE, next_after_mid);

    // Dropping b3 (144, data_size 24B) traverses and splices out zero-size node 64.
    drop(b3);
    let mid = arena.alloc_bytes(24).unwrap();
    if policy == Freelist::Optimistic {
      assert_eq!(mid.offset(), 104);
      let second = arena.alloc_bytes(24).unwrap();
      assert_eq!(second.offset(), 152);
      assert_eq!(arena.discard_freelist().unwrap(), 20);
    } else {
      assert_eq!(mid.offset(), 152);
      assert_eq!(arena.discard_freelist().unwrap(), 60);
    }
  }
}
