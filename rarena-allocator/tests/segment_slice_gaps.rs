#![cfg(all(feature = "segment", any(feature = "std", feature = "alloc")))]

//! Additional coverage for documented `segment` promises over borrowed slices.

use std::{fmt::Debug, mem::MaybeUninit, num::NonZeroU32, ops::Range};

use rarena_allocator::segment::{
  AnySegment, Borrows, Buffer, ContiguousLayout, Error, Freelist, LocalSegment, Position,
  SegmentOptions,
};

#[path = "support/place.rs"]
mod place;

use place::{Lender, every_kind};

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
  capacity_below_data_offset_and_reserved_overflow_leave_slice_untouched,
  clear_rewind_sub_bump_and_read_only_rejection_in_slice,
  contiguous_layout_reservation_and_trim_in_slice,
  #[cfg(feature = "allocator_api2")]
  allocator_api2_full_lifecycle_in_slice,
);

const PATTERN: u8 = 0xA5;

fn fill(slice: &mut [MaybeUninit<u8>]) {
  // SAFETY: Exclusive mutable slice.
  unsafe { slice.as_mut_ptr().write_bytes(PATTERN, slice.len()) };
}

fn is_untouched(slice: &[MaybeUninit<u8>]) -> bool {
  // SAFETY: Callers filled the slice with `PATTERN` beforehand.
  unsafe { slice.assume_init_ref() }
    .iter()
    .all(|&b| b == PATTERN)
}

fn write<A: AnySegment>(arena: &A, text: &[u8]) -> Range<usize> {
  let mut span = arena.alloc_uninit(text.len() as u32).unwrap();
  span.put_slice(text).unwrap();
  let start = span.commit().offset() as usize;
  start..start + text.len()
}

fn read<A: AnySegment>(arena: &A, at: Range<usize>) -> &[u8] {
  // SAFETY: Bytes were written above and have no concurrent writers.
  unsafe { arena.get_bytes(at.start, at.len()) }
}

fn data_offset<A: AnySegment>(options: SegmentOptions) -> usize {
  if options.unify() {
    options.data_offset_unify::<A>()
  } else {
    options.data_offset::<A>()
  }
}

fn capacity_below_data_offset_and_reserved_overflow_leave_slice_untouched<K: Kind>() {
  let lender = Lender::default();
  for options in every_kind(SegmentOptions::new().with_reserved(5)) {
    let own = data_offset::<K::Arena<'_>>(options);
    let block = lender.lend(4096);
    fill(block);

    let err = options
      .with_capacity((own - 1) as u32)
      .in_slice::<K::Arena<'_>>(block)
      .unwrap_err();
    assert_eq!(
      err,
      Error::InsufficientSpace {
        requested: own as u32,
        available: (own - 1) as u32,
      }
    );
    assert!(is_untouched(block));

    // Reserved prefixes that overflow u32 must fail cleanly without touching the slice.
    for bad_reserved in [u32::MAX, 0xFFFF_FFC1] {
      let err = options
        .with_reserved(bad_reserved)
        .in_slice::<K::Arena<'_>>(block)
        .unwrap_err();
      assert!(matches!(err, Error::InsufficientSpace { .. }));
      assert!(is_untouched(block));
    }
  }
}

fn clear_rewind_sub_bump_and_read_only_rejection_in_slice<K: Kind>() {
  for options in every_kind(
    SegmentOptions::new()
      .with_capacity(512)
      .with_reserved(7)
      .with_freelist(Freelist::Optimistic),
  ) {
    for zeroed in [false, true] {
      let lender = Lender::default();
      let block = lender.lend(1024);
      fill(block);

      let slice = &mut block[3..];
      let arena = options
        .with_zeroed(zeroed)
        .in_slice::<K::Arena<'_>>(slice)
        .unwrap();

      assert!(!arena.read_only());
      assert_eq!(arena.as_read_only().unwrap_err(), Error::NotReadOnly);

      // SAFETY: Exclusive access to reserved prefix.
      unsafe { arena.reserved_slice_mut() }.copy_from_slice(b"RESRVED");
      assert_eq!(arena.reserved_slice(), b"RESRVED");

      let mut sb = arena.sub_bump(NonZeroU32::new(64).unwrap()).unwrap();
      assert!(core::ptr::eq(sb.arena(), &arena));
      let mut vb = sb.alloc_uninit(16).unwrap();
      vb.put_slice(b"0123456789ABCDEF").unwrap();
      let span = vb.commit();
      assert_eq!(
        read(&arena, span.offset() as usize..span.offset() as usize + 16),
        b"0123456789ABCDEF"
      );
      assert!(sb.remaining() > 0);

      let old_alloc = arena.allocated();
      // SAFETY: Quiescent rewind with no live borrows into the reclaimed region.
      unsafe { arena.rewind(Position::Start(arena.data_offset() as u32)) };
      assert_eq!(arena.allocated(), arena.data_offset());
      assert_eq!(sb.remaining(), 0);
      assert_eq!(sb.stats().remaining(), 0);
      assert_eq!(sb.flush(), 0);
      if zeroed {
        assert!(
          read(&arena, arena.data_offset()..old_alloc)
            .iter()
            .all(|&b| b == 0)
        );
      }

      // Refill SubBump, then clear the arena: reserved prefix zeroes, SubBump invalidates,
      // and bytes outside `[start..start + cap)` remain untouched.
      let _ = sb.alloc_uninit(24).unwrap().commit();
      assert!(sb.remaining() > 0);
      // SAFETY: Quiescent clear with no outstanding data borrows.
      unsafe { arena.clear().unwrap() };
      assert_eq!(arena.allocated(), arena.data_offset());
      assert_eq!(arena.reserved_slice(), [0u8; 7]);
      assert_eq!(sb.remaining(), 0);
      assert_eq!(sb.flush(), 0);
      drop(sb);
      drop(arena);

      let start = 3usize.next_multiple_of(8);
      assert!(is_untouched(&block[..start]));
      assert!(is_untouched(&block[start + 512..]));
    }
  }
}

fn contiguous_layout_reservation_and_trim_in_slice<K: Kind>() {
  let mut memory = [MaybeUninit::<u8>::uninit(); 2048];
  for options in every_kind(SegmentOptions::new().with_freelist(Freelist::Pessimistic)) {
    let arena = options.in_slice::<K::Arena<'_>>(&mut memory).unwrap();
    let (layout, p_hdr) = ContiguousLayout::new().push_typed::<u64>().unwrap();
    let (layout, p_key) = layout.push_bytes(12).unwrap();
    let (layout, p_val) = layout.push_bytes(32).unwrap();

    let mut res = arena.alloc_contiguous(&layout).unwrap();
    res
      .part_as_uninit_mut::<u64>(p_hdr)
      .unwrap()
      .write(0x1122_3344_5566_7788u64.to_le());
    res
      .part_vacant(p_key)
      .unwrap()
      .put_slice(b"slice-key-01")
      .unwrap();
    res
      .part_vacant(p_val)
      .unwrap()
      .put_slice(b"trimmed-val")
      .unwrap();
    let published = res.commit_trim_last(11).unwrap();

    let hdr_off = published.part_offset(p_hdr).unwrap() as usize;
    let key_off = published.part_offset(p_key).unwrap() as usize;
    let val_off = published.part_offset(p_val).unwrap() as usize;
    // SAFETY: All three parts were initialized above and have no concurrent writers.
    unsafe {
      assert_eq!(arena.get_u64_le(hdr_off).unwrap(), 0x1122_3344_5566_7788u64);
      assert_eq!(arena.get_bytes(key_off, 12), b"slice-key-01");
      assert_eq!(arena.get_bytes(val_off, 11), b"trimmed-val");
    }
  }
}

#[cfg(feature = "allocator_api2")]
fn allocator_api2_full_lifecycle_in_slice<K: Kind>()
where
  for<'a> K::Arena<'a>: allocator_api2::alloc::Allocator,
{
  use allocator_api2::alloc::Allocator as Api2Alloc;
  use core::alloc::Layout;

  let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
  let arena = SegmentOptions::new()
    .with_maximum_alignment(64)
    .with_freelist(Freelist::Pessimistic)
    .in_slice::<K::Arena<'_>>(&mut memory)
    .unwrap();

  let l1 = Layout::from_size_align(24, 8).unwrap();
  let l2 = Layout::from_size_align(64, 16).unwrap();
  let l3 = Layout::from_size_align(16, 8).unwrap();

  let p = arena.allocate_zeroed(l1).unwrap();
  assert!(p.len() >= 24);
  assert!(p.as_ptr().cast::<u8>().addr().is_multiple_of(8));
  // SAFETY: `p` was just zero-allocated with `l1`.
  unsafe {
    assert!(p.as_ref().iter().all(|&b| b == 0));
    p.as_ptr().cast::<u8>().write_bytes(0x7C, 24);
  }

  // SAFETY: `p` is live with `l1`, growing to `l2`.
  let grown = unsafe { arena.grow_zeroed(p.cast(), l1, l2) }.unwrap();
  assert!(grown.len() >= 64);
  assert!(grown.as_ptr().cast::<u8>().addr().is_multiple_of(16));
  // SAFETY: First 24 bytes preserved, remaining bytes zeroed.
  unsafe {
    let slice = grown.as_ref();
    assert!(slice[..24].iter().all(|&b| b == 0x7C));
    assert!(slice[24..64].iter().all(|&b| b == 0));
  }

  // SAFETY: `grown` is live with `l2`, shrinking to `l3`.
  let shrunk = unsafe { arena.shrink(grown.cast(), l2, l3) }.unwrap();
  assert!(shrunk.len() >= 16);
  // SAFETY: Prefix of 16 bytes preserved; then deallocate cleanly.
  unsafe {
    assert!(shrunk.as_ref()[..16].iter().all(|&b| b == 0x7C));
    arena.deallocate(shrunk.cast(), l3);
  }
}

#[test]
fn owned_handles_block_slice_truncate_until_dropped() {
  let mut memory = [MaybeUninit::<u8>::uninit(); 2048];
  let mut arena = SegmentOptions::new()
    .with_capacity(512)
    .in_slice::<LocalSegment<'_>>(&mut memory)
    .unwrap();

  // 1. SubBumpOwned
  let mut sbo = arena.sub_bump_owned(NonZeroU32::new(64).unwrap()).unwrap();
  assert_eq!(sbo.arena().raw_ptr(), arena.raw_ptr());
  assert_eq!(arena.refs(), 2);
  assert_eq!(
    arena.try_truncate(1024),
    Err(Error::SharedClones { refs: 2 })
  );
  let mut vb = sbo.alloc_uninit(8).unwrap();
  vb.put_slice(b"sub-own!").unwrap();
  let sbo_span = vb.commit();
  drop(sbo);
  arena.try_truncate(640).unwrap();
  assert_eq!(arena.capacity(), 640);

  // 2. BytesMut
  let mut bm = arena.alloc_bytes_owned(16).unwrap();
  bm.put_slice(b"bytes-mut-owned!").unwrap();
  assert_eq!(arena.refs(), 2);
  assert_eq!(
    arena.try_truncate(1024),
    Err(Error::SharedClones { refs: 2 })
  );
  let bm_off = bm.offset();
  // SAFETY: Keep committed bytes intact after dropping handle.
  unsafe { bm.detach() };
  drop(bm);
  arena.try_truncate(768).unwrap();
  assert_eq!(arena.capacity(), 768);

  // 3. VacantBufferOwned
  let mut vbo = arena.alloc_uninit_owned(12).unwrap();
  vbo.put_slice(b"vacant-owned").unwrap();
  assert_eq!(arena.refs(), 2);
  assert_eq!(
    arena.try_truncate(1024),
    Err(Error::SharedClones { refs: 2 })
  );
  let vbo_span = vbo.commit();
  arena.try_truncate(896).unwrap();
  assert_eq!(arena.capacity(), 896);

  // 4. Owned<u64, _>
  // SAFETY: Plain `u64` has no drop glue.
  let mut owned = unsafe { arena.alloc_owned::<u64>() }.unwrap();
  owned.write(0xCAFE_BABE_DEAD_BEEFu64);
  // SAFETY: `owned` was initialized via `write` above.
  assert_eq!(unsafe { *owned.as_ref() }, 0xCAFE_BABE_DEAD_BEEFu64);
  assert_eq!(arena.refs(), 2);
  assert_eq!(
    arena.try_truncate(1024),
    Err(Error::SharedClones { refs: 2 })
  );
  drop(owned);
  arena.try_truncate(1024).unwrap();
  assert_eq!(arena.capacity(), 1024);

  assert_eq!(
    read(
      &arena,
      sbo_span.offset() as usize..sbo_span.offset() as usize + 8
    ),
    b"sub-own!"
  );
  assert_eq!(read(&arena, bm_off..bm_off + 16), b"bytes-mut-owned!");
  assert_eq!(
    read(
      &arena,
      vbo_span.offset() as usize..vbo_span.offset() as usize + 12
    ),
    b"vacant-owned"
  );
}

#[cfg(target_has_atomic = "64")]
#[test]
fn owned_handles_of_sync_slice_arena_move_to_scoped_threads() {
  use rarena_allocator::segment::Segment;

  let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
  let start = memory.as_ptr().addr();
  let arena = SegmentOptions::new()
    .in_slice::<Segment<'_>>(&mut memory)
    .unwrap();
  let lead = arena.raw_ptr().addr() - start;

  let sbo = arena.sub_bump_owned(NonZeroU32::new(64).unwrap()).unwrap();
  let bm = arena.alloc_bytes_owned(12).unwrap();
  let vbo = arena.alloc_uninit_owned(12).unwrap();
  // SAFETY: Plain `u64` has no drop glue.
  let owned = unsafe { arena.alloc_owned::<u64>() }.unwrap();

  // Drop the original handle before workers finish so workers hold the final references to the slice.
  drop(arena);

  let (r_sbo, r_bm, r_own) = std::thread::scope(|scope| {
    let t1 = scope.spawn(move || {
      let mut sbo = sbo;
      let mut vb = sbo.alloc_uninit(12).unwrap();
      vb.put_slice(b"SCOPED-SBO!!").unwrap();
      let span = vb.commit();
      span.offset() as usize..span.offset() as usize + 12
    });
    let t2 = scope.spawn(move || {
      let mut bm = bm;
      bm.put_slice(b"SCOPED-BM!!!").unwrap();
      let off = bm.offset();
      // SAFETY: Keep bytes readable in slice after scope ends.
      unsafe { bm.detach() };
      off..off + 12
    });
    let t3 = scope.spawn(move || {
      let mut owned = owned;
      owned.write(0x0102_0304_0506_0708u64.to_le());
      let off = owned.offset();
      // SAFETY: Plain `u64`; keep bytes readable in slice after scope ends.
      unsafe { owned.detach() };
      off..off + 8
    });
    (t1.join().unwrap(), t2.join().unwrap(), t3.join().unwrap())
  });

  // `VacantBufferOwned` is `!Send` and stays on the creating thread after `arena` was dropped.
  let mut vbo = vbo;
  vbo.put_slice(b"SCOPED-VBO!!").unwrap();
  let vbo_span = vbo.commit();
  let r_vbo = vbo_span.offset() as usize..vbo_span.offset() as usize + 12;

  // SAFETY: All four ranges were initialized by the scoped threads, which have joined.
  unsafe {
    assert_eq!(
      memory[lead + r_sbo.start..lead + r_sbo.end].assume_init_ref(),
      b"SCOPED-SBO!!"
    );
    assert_eq!(
      memory[lead + r_bm.start..lead + r_bm.end].assume_init_ref(),
      b"SCOPED-BM!!!"
    );
    assert_eq!(
      memory[lead + r_vbo.start..lead + r_vbo.end].assume_init_ref(),
      b"SCOPED-VBO!!"
    );
    assert_eq!(
      memory[lead + r_own.start..lead + r_own.end].assume_init_ref(),
      &0x0102_0304_0506_0708u64.to_le_bytes()
    );
  }
}

mod truncate {
  use super::*;

  #[test]
  fn reserved_prefix_and_unused_slice_tail_survive_resize() {
    for options in every_kind(SegmentOptions::new().with_capacity(200).with_reserved(13)) {
      for zeroed in [false, true] {
        let lender = Lender::default();
        let block = lender.lend(1024);
        fill(block);

        let mut arena = options
          .with_zeroed(zeroed)
          .in_slice::<LocalSegment<'_>>(&mut block[3..])
          .unwrap();
        let raw = arena.raw_ptr();
        // SAFETY: Exclusive access to reserved prefix.
        unsafe { arena.reserved_slice_mut() }.copy_from_slice(b"RESERVED-13B!");
        let at = write(&arena, b"payload-kept");

        // Grow partially from 200 to 500: reserved + payload intact, bytes beyond 500 untouched.
        arena.try_truncate(500).unwrap();
        assert_eq!(arena.capacity(), 500);
        assert_eq!(arena.raw_ptr(), raw);
        assert_eq!(arena.reserved_slice(), b"RESERVED-13B!");
        assert_eq!(read(&arena, at.clone()), b"payload-kept");

        // Shrink down to allocated, then grow to 700.
        let used = arena.allocated();
        arena.try_truncate(0).unwrap();
        assert_eq!(arena.capacity(), used);
        arena.try_truncate(700).unwrap();
        assert_eq!(arena.capacity(), 700);
        assert_eq!(arena.reserved_slice(), b"RESERVED-13B!");
        assert_eq!(read(&arena, at), b"payload-kept");
        drop(arena);

        let start = 3usize.next_multiple_of(8);
        assert!(is_untouched(&block[..start]));
        assert!(is_untouched(&block[start + 700..]));
      }
    }
  }

  #[test]
  fn regrowing_after_tail_reclaim_and_shrink_zeroes_reentered_bytes() {
    for options in every_kind(SegmentOptions::new().with_capacity(300).with_zeroed(true)) {
      let lender = Lender::default();
      let block = lender.lend(1024);
      fill(block);

      let mut arena = options.in_slice::<LocalSegment<'_>>(block).unwrap();
      let kept = write(&arena, b"anchor");
      let anchor_end = arena.allocated();

      arena.try_truncate(600).unwrap();
      let mut dirty = arena.alloc_uninit(400).unwrap();
      dirty.put_slice(&[0xBB; 400]).unwrap();
      let dirty_span = dirty.commit();
      assert!(arena.allocated() > 300);

      // Tail rollback brings `allocated` back to `anchor_end` without zeroing `[anchor_end..600)`.
      // SAFETY: Exclusively owned tail span.
      assert!(unsafe { arena.dealloc(dirty_span.memory_offset(), dirty_span.memory_size()) });
      assert_eq!(arena.allocated(), anchor_end);

      // Shrink to 300, then regrow to 600: newly re-entered `[300..600)` must be zeroed.
      arena.try_truncate(300).unwrap();
      assert_eq!(arena.capacity(), 300);
      arena.try_truncate(600).unwrap();
      assert_eq!(arena.capacity(), 600);
      assert_eq!(read(&arena, kept), b"anchor");
      assert!(read(&arena, 300..600).iter().all(|&b| b == 0));
    }
  }

  #[cfg(not(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))]
  #[test]
  fn non_memmap_truncate_resizes_in_place() {
    let mut memory = [MaybeUninit::<u8>::uninit(); 1024];
    let mut arena = SegmentOptions::new()
      .with_capacity(256)
      .in_slice::<LocalSegment<'_>>(&mut memory)
      .unwrap();
    let at = write(&arena, b"no-memmap");
    arena.truncate(512);
    assert_eq!(arena.capacity(), 512);
    arena.truncate(0);
    assert_eq!(arena.capacity(), arena.allocated());
    assert_eq!(read(&arena, at), b"no-memmap");
  }

  #[cfg(not(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))]
  #[test]
  #[should_panic(expected = "cannot truncate arena")]
  fn non_memmap_truncate_panics_past_slice_end() {
    let mut memory = [MaybeUninit::<u8>::uninit(); 512];
    let mut arena = SegmentOptions::new()
      .with_capacity(256)
      .in_slice::<LocalSegment<'_>>(&mut memory)
      .unwrap();
    arena.truncate(1024);
  }

  #[cfg(not(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))]
  #[test]
  #[should_panic(expected = "cannot truncate arena")]
  fn non_memmap_truncate_panics_with_sibling_clone() {
    let mut memory = [MaybeUninit::<u8>::uninit(); 1024];
    let mut arena = SegmentOptions::new()
      .with_capacity(256)
      .in_slice::<LocalSegment<'_>>(&mut memory)
      .unwrap();
    let _clone = arena.clone();
    arena.truncate(512);
  }
}
