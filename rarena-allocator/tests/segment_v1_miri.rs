#![cfg(all(feature = "segment", feature = "std"))]

use std::num::NonZeroU32;

#[cfg(any(target_has_atomic = "64", feature = "serde"))]
use rarena_allocator::segment::FormatVersion;
use rarena_allocator::segment::{
  AnySegment, Borrows, ContiguousLayout, Error, Freelist, LayoutError, LocalSegment, Position,
  PreFault, SegmentOptions,
};
#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::{Segment, SubBump, SubBumpOwned};

#[path = "support/place.rs"]
mod place;

use place::{AllocIn, Place, everywhere};

/// Runs each function as a test. It chooses the format and the layout itself.
macro_rules! test_everywhere {
  ($($(#[$attr:meta])* $name:ident),+ $(,)?) => {
    mod in_both_places {
      $(
        #[test]
        $(#[$attr])*
        fn $name() {
          super::everywhere(&[super::SegmentOptions::new()], super::$name);
        }
      )+
    }
  };
}

test_everywhere!(
  pre_zero_size_validation_and_dealloc_zero_contract,
  non_shrinking_try_reclaim_tail_preserves_small_absorbed_slack,
  allocated_ptr_survives_clear_across_self_and_clones,
  segregated_freelist_overaligned_multi_bin_walk_and_conservation,
  v1_rewind_pruning_and_discard_freelist_conservation,
  #[cfg(feature = "allocator_api2")]
  v1_allocator_api2_strict_provenance_roundtrip,
  #[cfg(target_has_atomic = "64")]
  sync_miri_sub_bump_two_threads_disjoint_and_conserved,
);

const fn assert_send<T: Send>() {}

#[cfg(target_has_atomic = "64")]
const _: () = {
  assert_send::<SubBump<'static, Segment<'static>>>();
  assert_send::<SubBumpOwned<Segment<'static>>>();
};

#[test]
fn contiguous_layout_and_strict_usize_bounds() {
  // Reject invalid alignment, zero-sized slice element, too many parts, and u32 overflow.
  assert_eq!(
    ContiguousLayout::new().push_layout(16, 0).unwrap_err(),
    LayoutError::InvalidAlignment
  );
  assert_eq!(
    ContiguousLayout::new().push_layout(16, 3).unwrap_err(),
    LayoutError::InvalidAlignment
  );
  assert_eq!(
    ContiguousLayout::new().push_slice::<()>(4).unwrap_err(),
    LayoutError::ZeroSizedElement
  );
  assert_eq!(
    ContiguousLayout::new()
      .push_layout(u32::MAX, 1)
      .unwrap()
      .0
      .push_bytes(1)
      .unwrap_err(),
    LayoutError::SizeOverflow
  );

  let mut layout = ContiguousLayout::new();
  for _ in 0..8 {
    layout = layout.push_bytes(4).unwrap().0;
  }
  assert_eq!(layout.push_bytes(1).unwrap_err(), LayoutError::TooManyParts);

  // Zero-sized part + 4 GiB type must fail with TypeMismatch (never truncate size_of::<T>()).
  #[cfg(target_pointer_width = "64")]
  {
    let arena = SegmentOptions::new()
      .with_capacity(512)
      .alloc::<LocalSegment<'static>>()
      .unwrap();
    let (layout, p0) = ContiguousLayout::new().push_bytes(0).unwrap();
    let mut res = arena.alloc_contiguous(&layout).unwrap();
    let err = res
      .part_as_uninit_mut::<[u8; 1usize << 32]>(p0)
      .unwrap_err();
    assert!(matches!(
      err,
      LayoutError::TypeMismatch {
        expected_size: 0,
        actual_size,
        ..
      } if actual_size == (1usize << 32)
    ));
    let _ = res.commit();
  }
}

fn pre_zero_size_validation_and_dealloc_zero_contract(place: Place<'_>) {
  for fl in [
    Freelist::None,
    Freelist::Discard,
    Freelist::Optimistic,
    Freelist::Pessimistic,
  ] {
    let arena = SegmentOptions::new()
      .with_capacity(256)
      .with_freelist(fl)
      .alloc_in::<LocalSegment<'_>>(place)
      .unwrap();
    assert_eq!(
      arena.alloc_uninit_aligned(0, 3).unwrap_err(),
      Error::Layout(LayoutError::InvalidAlignment)
    );
    let data_off = arena.data_offset() as u32;
    // SAFETY: Zero-size dealloc is defined as an immediate `false` across all 4 modes.
    assert!(!unsafe { arena.dealloc(data_off, 0) });
    assert_eq!(arena.discarded(), 0);
  }
}

fn non_shrinking_try_reclaim_tail_preserves_small_absorbed_slack(place: Place<'_>) {
  for fl in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = SegmentOptions::new()
      .with_capacity(512)
      .with_freelist(fl)
      .with_minimum_segment_size(16)
      .alloc_in::<LocalSegment<'_>>(place)
      .unwrap();

    // Align bump cursor to 8 bytes.
    let mut pad = arena.alloc_uninit(7).unwrap();
    pad.fill_zero(7).unwrap();
    let _pad = pad.commit();

    // Allocate 32 bytes, pin bump tail, then trim to 26 bytes -> 6 B slack (< 16 B NodeV1).
    let mut vb = arena.alloc_uninit(32).unwrap();
    vb.put_slice(&[0x55; 26]).unwrap();
    let _pin = arena.alloc_uninit(16).unwrap().commit();

    let before_disc = arena.discarded();
    let span = vb.commit_and_trim();
    assert_eq!(span.len(), 26);
    // Non-shrinking trim must keep full 32 B ownership and charge 0 discarded bytes.
    assert_eq!(span.memory_size(), 32);
    assert_eq!(arena.discarded(), before_disc);

    // Later deallocating the span returns all 32 bytes with zero double-discard.
    // SAFETY: Exclusively owned committed span.
    assert!(unsafe { arena.dealloc(span.memory_offset(), span.memory_size()) });
    assert_eq!(arena.discarded(), before_disc);
    assert_eq!(arena.stats().freelist_bytes(), 32);
  }
}

fn allocated_ptr_survives_clear_across_self_and_clones(place: Place<'_>) {
  fn check<'m, A: Borrows<'m> + Clone>(place: Place<'m>) {
    for unify in [false, true] {
      let a = SegmentOptions::new()
        .with_capacity(512)
        .with_unify(unify)
        .with_freelist(Freelist::Optimistic)
        .alloc_in::<A>(place)
        .unwrap();
      let b = a.clone();

      let s1 = a.alloc_uninit(32).unwrap().commit();
      assert_eq!(b.allocated(), a.allocated());
      assert!(s1.memory_size() == 32);

      // SAFETY: Quiescent clear with no outstanding borrows into arena data.
      unsafe { a.clear().unwrap() };
      assert_eq!(a.allocated(), a.data_offset());
      assert_eq!(b.allocated(), b.data_offset());

      // Both `a` and sibling clone `b` must continue bumping via their cached `allocated_ptr`.
      let s2 = b.alloc_uninit(24).unwrap().commit();
      assert_eq!(s2.offset() as usize, b.data_offset());
      let s3 = a.alloc_uninit(24).unwrap().commit();
      assert_eq!(s3.offset(), s2.offset() + 24);
    }
  }

  check::<LocalSegment<'_>>(place);
  #[cfg(target_has_atomic = "64")]
  check::<Segment<'_>>(place);
}

#[test]
fn sub_bump_generation_invalidation_clamping_oversized_and_shared_clones() {
  let mut arena = SegmentOptions::new()
    .with_capacity(256)
    .with_zeroed(true)
    .with_freelist(Freelist::Optimistic)
    .alloc::<LocalSegment<'static>>()
    .unwrap();

  let mut sb = arena.sub_bump(NonZeroU32::new(64).unwrap()).unwrap();
  let mut v = sb.alloc_uninit(16).unwrap();
  v.put_u64_le(0x1234).unwrap();
  let _ = v.commit();
  assert!(sb.remaining() > 0);

  // Oversized request bypasses and preserves the active local chunk.
  let rem_before = sb.remaining();
  let big = sb.alloc_uninit(80).unwrap().commit();
  assert_eq!(big.memory_size(), 80);
  assert_eq!(sb.remaining(), rem_before);

  // Backward rewind invalidates the parked SubBump chunk and zeroes rewound range under zeroed=true.
  let old_alloc = arena.allocated();
  assert!(old_alloc > arena.data_offset() + 16);
  // SAFETY: Quiescent rewind; no live references into reclaimed region.
  unsafe { arena.rewind(Position::Start(arena.data_offset() as u32)) };
  // Non-mutating stats() / remaining() immediately observe invalidation.
  assert_eq!(sb.remaining(), 0);
  assert_eq!(sb.stats().remaining(), 0);
  assert_eq!(sb.stats().end(), 0);
  // Flushing an invalidated SubBump must be a no-op (zero stale dealloc).
  assert_eq!(sb.flush(), 0);
  assert_eq!(arena.discarded(), 0);
  // Under zeroed=true, rewound bytes were zeroed.
  // SAFETY: Arena was created with `zeroed = true` and has no concurrent writers.
  assert!(
    unsafe { arena.memory() }[arena.data_offset()..old_alloc]
      .iter()
      .all(|&b| b == 0)
  );

  // Clear also invalidates a freshly refilled SubBump.
  let _ = sb.alloc_uninit(8).unwrap().commit();
  assert!(sb.remaining() > 0);
  // SAFETY: Quiescent clear.
  unsafe { arena.clear().unwrap() };
  assert_eq!(sb.remaining(), 0);
  assert_eq!(sb.flush(), 0);

  // Near-full clamping: chunk_size = 64 can still allocate down to the last bytes near capacity.
  let fill_len = (arena.remaining() - 12) as u32;
  let _fill = arena.alloc_uninit(fill_len).unwrap().commit();
  let last = sb.alloc_uninit(12).unwrap().commit();
  assert_eq!(last.memory_size(), 12);
  assert_eq!(arena.remaining(), 0);
  drop(sb);

  // LocalSegment::try_truncate rejects refs > 1 with Error::SharedClones.
  let sbo = arena.sub_bump_owned(NonZeroU32::new(32).unwrap()).unwrap();
  assert_eq!(
    arena.try_truncate(512),
    Err(Error::SharedClones { refs: 2 })
  );
  drop(sbo);
  arena.try_truncate(512).unwrap();
  assert_eq!(arena.capacity(), 512);
  let post = arena.alloc_uninit(16).unwrap().commit();
  assert_eq!(post.memory_size(), 16);
}

#[test]
fn a_sub_bump_names_its_arena() {
  let arena = SegmentOptions::new()
    .with_capacity(256)
    .alloc::<LocalSegment<'static>>()
    .unwrap();
  let chunk = NonZeroU32::new(32).unwrap();

  // The reference lives as long as the arena, not only as long as the sub-bump.
  let named = arena.sub_bump(chunk).unwrap().arena();
  assert!(core::ptr::eq(named, &arena));

  let owned = arena.sub_bump_owned(chunk).unwrap();
  assert_eq!(owned.arena().raw_ptr(), arena.raw_ptr());
}

fn segregated_freelist_overaligned_multi_bin_walk_and_conservation(place: Place<'_>) {
  // Multi-bin align > 8 test: req = 32, align = 64 with free nodes at (off=72, sz=36) and (off=128, sz=72).
  for fl in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = SegmentOptions::new()
      .with_capacity(512)
      .with_maximum_alignment(64)
      .with_unify(false)
      .with_minimum_segment_size(16)
      .with_freelist(fl)
      .alloc_in::<LocalSegment<'_>>(place)
      .unwrap();
    // Bump cursor starts at 1; allocate 71 bytes to reach offset 72.
    let _p0 = arena.alloc_uninit(71).unwrap().commit();
    assert_eq!(arena.allocated(), 72);
    let n1 = arena.alloc_uninit(36).unwrap().commit(); // [72..108) -> bin (1,1), needs 56+32=88 > 36
    let _gap = arena.alloc_uninit(20).unwrap().commit(); // [108..128)
    assert_eq!(arena.allocated(), 128);
    let n2 = arena.alloc_uninit(72).unwrap().commit(); // [128..200) -> bin (2,1), 128%64==0, needs 32 <= 72!
    let _pin = arena
      .alloc_uninit(arena.remaining() as u32)
      .unwrap()
      .commit();
    assert_eq!(arena.remaining(), 0);

    // SAFETY: Exclusively owned committed spans.
    unsafe {
      assert!(arena.dealloc(n1.memory_offset(), n1.memory_size()));
      assert!(arena.dealloc(n2.memory_offset(), n2.memory_size()));
    }

    let got = arena.alloc_uninit_aligned(32, 64).unwrap().commit();
    assert_eq!(got.offset(), 128);
    assert!(
      arena
        .raw_ptr()
        .wrapping_add(got.offset() as usize)
        .addr()
        .is_multiple_of(64)
    );
  }

  // Zero-shrinkage 16-byte NodeV1 full-header recovery over repeated alloc/dealloc cycles.
  let cycles = if cfg!(miri) { 256 } else { 100_000 };
  for fl in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = SegmentOptions::new()
      .with_capacity(512)
      .with_unify(true)
      .with_minimum_segment_size(16)
      .with_freelist(fl)
      .alloc_in::<LocalSegment<'_>>(place)
      .unwrap();
    let initial = arena.alloc_uninit(64).unwrap().commit();
    let pin = arena
      .alloc_uninit(arena.remaining() as u32)
      .unwrap()
      .commit();
    assert_eq!(arena.remaining(), 0);
    // SAFETY: Exclusively owned committed span.
    unsafe { arena.dealloc(initial.memory_offset(), initial.memory_size()) };

    for _ in 0..cycles {
      let span = arena.alloc_uninit(64).unwrap().commit();
      assert_eq!(span.memory_size(), 64);
      // SAFETY: Exclusively owned committed span.
      unsafe { arena.dealloc(span.memory_offset(), span.memory_size()) };
    }

    let stats = arena.stats();
    assert_eq!(stats.discarded(), 0, "v1 reuse must have zero shrinkage");
    assert_eq!(stats.freelist_nodes(), 1);
    assert_eq!(stats.freelist_bytes(), 64);
    assert_eq!(
      stats.allocated() - stats.data_offset(),
      pin.memory_size() + stats.freelist_bytes() + stats.discarded()
    );
  }
}

fn v1_rewind_pruning_and_discard_freelist_conservation(place: Place<'_>) {
  for fl in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = SegmentOptions::new()
      .with_capacity(512)
      .with_unify(true)
      .with_minimum_segment_size(16)
      .with_freelist(fl)
      .alloc_in::<LocalSegment<'_>>(place)
      .unwrap();
    let d0 = arena.data_offset() as u32; // 56 (8-byte aligned)
    let a = arena.alloc_uninit(32).unwrap().commit(); // [56..88)
    let b = arena.alloc_uninit(40).unwrap().commit(); // [88..128)
    let c = arena.alloc_uninit(32).unwrap().commit(); // [128..160)
    let _tail = arena.alloc_uninit(16).unwrap().commit(); // [160..176)

    // SAFETY: Exclusively owned spans.
    unsafe {
      arena.dealloc(a.memory_offset(), a.memory_size());
      arena.dealloc(b.memory_offset(), b.memory_size());
      arena.dealloc(c.memory_offset(), c.memory_size());
    }
    assert_eq!(arena.stats().freelist_nodes(), 3);
    assert_eq!(arena.stats().freelist_bytes(), 104);

    // Rewind to 104: `a` [56..88) kept, `b` [88..128) straddles (16 B discarded), `c` [128..160) pruned.
    // SAFETY: Quiescent rewind.
    unsafe { arena.rewind(Position::Start(104)) };
    let stats = arena.stats();
    assert_eq!(stats.allocated(), 104);
    assert_eq!(stats.freelist_nodes(), 1);
    assert_eq!(stats.freelist_bytes(), 32);
    assert_eq!(stats.discarded(), 16);
    assert_eq!(
      stats.allocated() - d0,
      stats.freelist_bytes() + stats.discarded()
    );

    let flushed = arena.discard_freelist().unwrap();
    assert_eq!(flushed, 32);
    let stats2 = arena.stats();
    assert_eq!(stats2.freelist_nodes(), 0);
    assert_eq!(stats2.freelist_bytes(), 0);
    assert_eq!(stats2.discarded(), 48);
    assert_eq!(stats2.allocated() - d0, stats2.discarded());
  }
}

#[cfg(feature = "allocator_api2")]
fn v1_allocator_api2_strict_provenance_roundtrip(place: Place<'_>) {
  use allocator_api2::alloc::Allocator as Api2Alloc;
  use core::alloc::Layout;

  let arena = SegmentOptions::new()
    .with_capacity(4096)
    .with_freelist(Freelist::Pessimistic)
    .alloc_in::<LocalSegment<'_>>(place)
    .unwrap();
  for align in [1, 8, 16, 64] {
    let layout = Layout::from_size_align(48, align).unwrap();
    let ptr = arena.allocate(layout).unwrap();
    assert_eq!(ptr.len(), 48);
    assert!(ptr.as_ptr().cast::<u8>().addr().is_multiple_of(align));
    // SAFETY: Deallocate with matching layout.
    unsafe { arena.deallocate(ptr.cast(), layout) };
  }
}

#[cfg(target_has_atomic = "64")]
fn sync_miri_sub_bump_two_threads_disjoint_and_conserved(place: Place<'_>) {
  use std::sync::Barrier;

  let arena = SegmentOptions::new()
    .with_capacity(4096)
    .with_freelist(Freelist::Optimistic)
    .with_minimum_segment_size(16)
    .alloc_in::<Segment<'_>>(place)
    .unwrap();
  let barrier = Barrier::new(2);

  let work = |arena: Segment<'_>, tag: u64| {
    let mut sb = arena.sub_bump(NonZeroU32::new(128).unwrap()).unwrap();
    barrier.wait();
    let mut owned = Vec::new();
    for i in 0..8u64 {
      let mut vb = sb.alloc_uninit(24).unwrap();
      vb.put_u64_le(tag + i).unwrap();
      owned.push(vb.commit_and_trim());
    }
    let _ = sb.flush();
    owned
  };
  let (mine, theirs) = std::thread::scope(|scope| {
    let other = arena.clone();
    let other = scope.spawn(|| work(other, 100));
    (work(arena.clone(), 200), other.join().unwrap())
  });

  let mut all: Vec<(u32, u32)> = mine
    .iter()
    .chain(theirs.iter())
    .map(|s| (s.memory_offset(), s.memory_offset() + s.memory_size()))
    .collect();
  all.sort_unstable();
  for pair in all.windows(2) {
    assert!(pair[0].1 <= pair[1].0, "overlapping extents: {pair:?}");
  }

  let live: u32 = mine
    .iter()
    .chain(theirs.iter())
    .map(|s| s.memory_size())
    .sum();
  let stats = arena.stats();
  assert_eq!(stats.format_version(), FormatVersion::V1);
  assert_eq!(
    stats.allocated() - stats.data_offset(),
    live + stats.freelist_bytes() + stats.discarded()
  );
}

#[cfg(feature = "serde")]
#[test]
fn offset_enums_and_stats_are_serde_compatible() {
  fn assert_serialize<T: serde::Serialize>() {}
  fn assert_deserialize<'de, T: serde::Deserialize<'de>>() {}

  assert_serialize::<FormatVersion>();
  assert_deserialize::<FormatVersion>();
  assert_serialize::<rarena_allocator::segment::LegacyV0Policy>();
  assert_deserialize::<rarena_allocator::segment::LegacyV0Policy>();
  assert_serialize::<rarena_allocator::segment::RecoveryMode>();
  assert_deserialize::<rarena_allocator::segment::RecoveryMode>();
  assert_serialize::<Freelist>();
  assert_deserialize::<Freelist>();
  assert_serialize::<rarena_allocator::segment::SegmentStats>();
}

#[cfg(all(feature = "tracing", target_has_atomic = "ptr"))]
#[test]
fn emit_offset_stats_snapshot_executes_cleanly() {
  let arena = SegmentOptions::new()
    .with_capacity(256)
    .alloc::<LocalSegment<'static>>()
    .unwrap();
  let stats = arena.stats();
  rarena_allocator::tracing::emit_segment_stats(&stats);
}

#[cfg(target_has_atomic = "64")]
#[test]
fn object_guards_propagate_unwind_safety_for_sync_arena() {
  use core::panic::{RefUnwindSafe, UnwindSafe};
  use rarena_allocator::segment::{Owned, RefMut};

  fn assert_unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
  assert_unwind_safe::<Segment<'static>>();
  assert_unwind_safe::<Owned<u64, Segment<'static>>>();
  assert_unwind_safe::<RefMut<'static, u64, Segment<'static>>>();
}

#[test]
fn pages_of_the_heap_that_are_brought_in_stay_usable() {
  fn check<A: AnySegment>(arena: &A, zeroed: bool) {
    let len = arena.remaining();
    let mut span = arena.alloc_uninit(len as u32).unwrap();
    if zeroed {
      // SAFETY: The block came with zeros, and nothing but the arena has written to it.
      let bytes = unsafe { arena.get_bytes(span.offset() as usize, len) };
      assert!(bytes.iter().all(|&byte| byte == 0));
    }
    span.fill_zero(len).unwrap();
  }

  for prefault in [
    PreFault::None,
    PreFault::Bytes(1),
    PreFault::Bytes(9000),
    PreFault::Bytes(usize::MAX),
    PreFault::All,
  ] {
    for zeroed in [false, true] {
      let options = SegmentOptions::new()
        .with_capacity(10_000)
        .with_zeroed(zeroed)
        .with_prefault(prefault);
      let mut arena = options.alloc::<LocalSegment<'static>>().unwrap();
      check(&arena, zeroed);
      arena.try_truncate(20_000).unwrap();
      check(&arena, zeroed);
      #[cfg(target_has_atomic = "64")]
      check(&options.alloc::<Segment<'static>>().unwrap(), zeroed);
    }
  }
}

#[test]
#[should_panic]
fn measure_v1_freelist_steps_rejects_huge_count_without_truncation() {
  let _ = rarena_allocator::segment::__private::measure_v1_freelist_steps(
    usize::MAX,
    Freelist::Optimistic,
  );
}
