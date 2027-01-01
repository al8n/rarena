#![cfg(all(feature = "segment", feature = "std"))]

use std::{
  io::Write,
  num::NonZeroU32,
  sync::atomic::{AtomicUsize, Ordering},
};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{
  AnySegment, Borrows, ContiguousLayout, Error, Freelist, LayoutError, LocalSegment, SegmentOptions,
};

#[path = "support/place.rs"]
mod place;

use place::{AllocIn, Place, every_kind, everywhere};

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EntryHeader {
  tag: u64,
  key_off: u32,
  key_len: u32,
  val_off: u32,
  val_len: u32,
  height: u16,
  _pad: u16,
}

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TowerLink {
  next: u32,
  prev: u32,
}

fn exercise_uninit_and_wrappers<'m, A: Borrows<'m> + Clone + core::fmt::Debug>(place: Place<'m>) {
  for freelist in [
    Freelist::None,
    Freelist::Discard,
    Freelist::Optimistic,
    Freelist::Pessimistic,
  ] {
    let arena = place
      .options()
      .with_capacity(64 * 1024)
      .with_freelist(freelist)
      .with_minimum_segment_size(16)
      .alloc_in::<A>(place)
      .unwrap();

    // 1. VacantBuffer: put_*, spare_capacity_mut + advance_init, commit, commit_and_trim, commit_full, abort.
    {
      let mut vb = arena.alloc_uninit(64).unwrap();
      vb.put_u64_le(0x1122_3344_5566_7788).unwrap();
      vb.put_u32_varint(300_000).unwrap();
      vb.write_all(b"vacant-write").unwrap();
      let spare = vb.spare_capacity_mut();
      spare[0].write(0xAA);
      spare[1].write(0xBB);
      // SAFETY: First two spare bytes were just initialized.
      unsafe { vb.advance_init(2) };
      let filled_copy = vb.filled().to_vec();
      assert_eq!(filled_copy.len(), vb.len() as usize);
      let span = vb.commit_and_trim();
      // SAFETY: `[offset..offset + len)` was initialized before commit.
      let read_back = unsafe { arena.get_bytes(span.offset() as usize, span.len() as usize) };
      assert_eq!(read_back, &filled_copy[..]);
    }

    // commit_full failure preserves reservation and succeeds once completely filled.
    {
      let mut vb = arena.alloc_uninit_owned(16).unwrap();
      vb.put_u64_le(42).unwrap();
      let (mut vb, err) = vb.commit_full().unwrap_err();
      assert_eq!(err.available(), 8);
      vb.put_u64_be(99).unwrap();
      let span = vb.commit_full().unwrap();
      assert_eq!(span.len(), 16);
      // SAFETY: All 16 bytes were initialized before commit_full.
      assert_eq!(
        unsafe { arena.get_u64_le(span.offset() as usize) }.unwrap(),
        42
      );
      // SAFETY: Bytes [8..16) were initialized above.
      assert_eq!(
        unsafe { arena.get_u64_be(span.offset() as usize + 8) }.unwrap(),
        99
      );
    }

    // Aborted VacantBuffer with and without zero_on_abort never exposes uninitialized bytes.
    {
      let mut vb = arena.alloc_uninit(32).unwrap().with_zero_on_abort(true);
      vb.put_slice(b"secret-aborted").unwrap();
      drop(vb);
      let mut vb2 = arena.alloc_uninit(32).unwrap();
      vb2.put_u64_le(123).unwrap();
      drop(vb2);
    }

    // 2. ContiguousReservation: [EntryHeader | TowerLink slice | Key | Value], commit_trim_last, abort.
    {
      let (layout, p_hdr) = ContiguousLayout::new().push_typed::<EntryHeader>().unwrap();
      let (layout, p_tower) = layout.push_slice::<TowerLink>(4).unwrap();
      let (layout, p_key) = layout.push_bytes(19).unwrap();
      let (layout, p_val) = layout.push_bytes(64).unwrap();

      let mut res = arena.alloc_contiguous(&layout).unwrap();
      let key_off = res.part_offset(p_key).unwrap();
      let val_off = res.part_offset(p_val).unwrap();
      {
        let mut kv = res.part_vacant(p_key).unwrap();
        kv.put_slice(b"contiguous-key-0001").unwrap();
      }
      {
        let mut vv = res.part_vacant(p_val).unwrap();
        vv.put_slice(b"trimmed-value").unwrap();
      }
      for (i, slot) in res
        .part_as_uninit_slice_mut::<TowerLink>(p_tower)
        .unwrap()
        .iter_mut()
        .enumerate()
      {
        slot.write(TowerLink {
          next: i as u32 + 1,
          prev: i as u32,
        });
      }
      res
        .part_as_uninit_mut::<EntryHeader>(p_hdr)
        .unwrap()
        .write(EntryHeader {
          tag: 0xCAFE_BABE_1234_5678,
          key_off,
          key_len: 19,
          val_off,
          val_len: 13,
          height: 4,
          _pad: 0,
        });

      let published = res.commit_trim_last(13).unwrap();
      assert_eq!(published.part_len(p_val), Some(13));
      // SAFETY: All four parts were initialized before commit.
      unsafe {
        assert_eq!(
          arena.get_bytes(key_off as usize, 19),
          b"contiguous-key-0001"
        );
        assert_eq!(arena.get_bytes(val_off as usize, 13), b"trimmed-value");
      }

      // Aborted ContiguousReservation with zero_on_abort scrubs cleanly.
      let mut aborted = arena
        .alloc_contiguous(&layout)
        .unwrap()
        .with_zero_on_abort(true);
      aborted
        .part_vacant(p_key)
        .unwrap()
        .put_slice(b"secret")
        .unwrap();
      drop(aborted);
    }

    // 3. Hardened BytesRefMut / BytesMut on unzeroed arena: get_*, get_slice(0), align_to, put_varint.
    {
      let mut buf = arena.alloc_bytes(64).unwrap();
      assert_eq!(buf.get_slice(0).unwrap(), b"");
      assert_eq!(buf.get_slice_mut(0).unwrap(), b"");
      buf.put_u8(0x11).unwrap();
      let _ = buf.align_to::<u64>().unwrap();
      // Every byte in `[0..buf.len()]` including alignment padding must be initialized.
      assert!(buf[1..].iter().all(|&b| b == 0));
      buf.put_u64_le(0xAABB_CCDD_EEFF_0011).unwrap();
      assert_eq!(buf.get_u64_le().unwrap(), 0xAABB_CCDD_EEFF_0011);
      buf.put_u32_varint(12_345).unwrap();
      let mut owned = arena.alloc_bytes_zeroed_owned(32).unwrap();
      assert_eq!(owned.len(), 32);
      assert!(owned.iter().all(|&b| b == 0));
      owned.set_len(16);
      owned.set_len(24);
      assert!(owned[16..24].iter().all(|&b| b == 0));
    }

    // 4. Direct in-arena RefMut / Owned with needs_drop::<T>(): written, overwritten, unwritten drop, to_owned.
    {
      struct DropCounter<'a>(&'a AtomicUsize, u64);
      impl Drop for DropCounter<'_> {
        fn drop(&mut self) {
          self.0.fetch_add(1, Ordering::Relaxed);
        }
      }

      let drops = AtomicUsize::new(0);
      // Unwritten RefMut must NOT drop T.
      {
        // SAFETY: Test-only scoped allocation dropped before `drops` goes out of scope.
        let _unwritten = unsafe { arena.alloc::<DropCounter<'_>>() }.unwrap();
      }
      assert_eq!(drops.load(Ordering::Relaxed), 0);

      // Written + overwritten RefMut drops old T on overwrite and new T on guard drop.
      {
        // SAFETY: Test-only scoped allocation dropped before `drops` goes out of scope.
        let mut r = unsafe { arena.alloc::<DropCounter<'_>>() }.unwrap();
        r.write(DropCounter(&drops, 1));
        assert_eq!(unsafe { r.as_ref() }.1, 1);
        r.write(DropCounter(&drops, 2));
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        assert_eq!(unsafe { r.as_ref() }.1, 2);
      }
      assert_eq!(drops.load(Ordering::Relaxed), 2);

      // Owned via alloc_owned: unwritten drop does not drop T; written drop drops T once.
      {
        // SAFETY: Test-only scoped allocation dropped before `drops` goes out of scope.
        let _unwritten = unsafe { arena.alloc_owned::<DropCounter<'_>>() }.unwrap();
      }
      assert_eq!(drops.load(Ordering::Relaxed), 2);
      {
        // SAFETY: Test-only scoped allocation dropped before `drops` goes out of scope.
        let mut o = unsafe { arena.alloc_owned::<DropCounter<'_>>() }.unwrap();
        o.write(DropCounter(&drops, 3));
      }
      assert_eq!(drops.load(Ordering::Relaxed), 3);
    }

    // 5. SubBump & SubBumpOwned alloc / abort / trim / refill / flush + O(1) freelist reuse.
    {
      let mut sb = arena.sub_bump(NonZeroU32::new(128).unwrap()).unwrap();
      for i in 0..16u64 {
        let mut vb = sb.alloc_uninit(24).unwrap();
        vb.put_u64_le(i).unwrap();
        let span = vb.commit_and_trim();
        // SAFETY: First 8 bytes initialized above.
        assert_eq!(
          unsafe { arena.get_u64_le(span.offset() as usize) }.unwrap(),
          i
        );
      }
      let aborted = sb.alloc_uninit(32).unwrap();
      drop(aborted);
      let _ = sb.flush();

      let mut sbo = arena.sub_bump_owned(NonZeroU32::new(64).unwrap()).unwrap();
      let mut zb = sbo.alloc_bytes_zeroed(16).unwrap();
      assert!(zb.iter().all(|&b| b == 0));
      zb[0] = 7;
      drop(zb);
      let _ = sbo.flush();
    }

    // 6. Reuse of previously uninitialized spans through the O(1) freelist.
    if matches!(freelist, Freelist::Optimistic | Freelist::Pessimistic) {
      let mut freed = Vec::new();
      for _ in 0..8 {
        let vb = arena.alloc_uninit(64).unwrap();
        freed.push(vb.commit());
      }
      let rem = arena.remaining() as u32;
      if rem > 0 {
        let _pin = arena.alloc_uninit(rem).unwrap().commit();
      }
      for span in freed {
        // SAFETY: Exclusively owned committed span.
        unsafe { arena.dealloc(span.memory_offset(), span.memory_size()) };
      }
      for i in 0..8u64 {
        let mut reused = arena.alloc_uninit(48).unwrap();
        reused.put_u64_le(i ^ 0x5A5A).unwrap();
        let span = reused.commit();
        // SAFETY: First 8 bytes initialized above.
        assert_eq!(
          unsafe { arena.get_u64_le(span.offset() as usize) }.unwrap(),
          i ^ 0x5A5A
        );
      }
    }

    // Reject invalid alignment cleanly.
    assert_eq!(
      arena.alloc_uninit_aligned(16, 3).unwrap_err(),
      Error::Layout(LayoutError::InvalidAlignment)
    );
  }
}

#[test]
fn unsync_uninit_msan_positive() {
  everywhere(&every_kind(SegmentOptions::new()), |place| {
    exercise_uninit_and_wrappers::<LocalSegment<'_>>(place);
  });
}

#[cfg(target_has_atomic = "64")]
#[test]
fn sync_uninit_msan_positive() {
  everywhere(&every_kind(SegmentOptions::new()), |place| {
    exercise_uninit_and_wrappers::<Segment<'_>>(place);
  });
}

#[cfg(all(feature = "memmap", not(target_family = "wasm"), not(miri)))]
#[test]
fn read_only_view_msan_positive() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("ro_msan.bin");
  let off;
  {
    // SAFETY: Fresh exclusive temporary file.
    let arena = unsafe {
      SegmentOptions::new()
        .with_capacity(4096)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    let mut vb = arena.alloc_uninit(32).unwrap();
    vb.put_u64_le(0xDEAD_BEEF_CAFE_BABE).unwrap();
    vb.put_slice(b"hello-ro").unwrap();
    let span = vb.commit();
    off = span.offset() as usize;
    arena.flush().unwrap();
  }
  // SAFETY: Writer dropped; read-only map of private file.
  let ro = unsafe {
    SegmentOptions::new()
      .with_read(true)
      .map::<LocalSegment<'static>, _>(&path)
  }
  .unwrap();
  let view = ro.as_read_only().unwrap();
  assert_eq!(view.get_u64_le(off).unwrap(), 0xDEAD_BEEF_CAFE_BABE);
  assert_eq!(view.get_bytes(off + 8, 8).unwrap(), b"hello-ro");
  assert_eq!(view.memory().len(), 4096);
  assert!(view.allocated_memory().len() >= off + 16);
}

#[cfg(target_has_atomic = "64")]
#[test]
fn sync_multithreaded_sub_bump_and_freelist_stress() {
  use std::sync::{Arc, Barrier};

  for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
    let arena = SegmentOptions::new()
      .with_capacity(256 * 1024)
      .with_freelist(freelist)
      .with_minimum_segment_size(16)
      .alloc::<Segment<'static>>()
      .unwrap();

    let threads = 4usize;
    let barrier = Arc::new(Barrier::new(threads));
    let mut handles = Vec::with_capacity(threads);

    for tid in 0..threads {
      let a = arena.clone();
      let b = barrier.clone();
      handles.push(std::thread::spawn(move || {
        let mut sb = a.sub_bump(NonZeroU32::new(2048).unwrap()).unwrap();
        let (layout, p0) = ContiguousLayout::new().push_typed::<u64>().unwrap();
        let (layout, p1) = layout.push_bytes(32).unwrap();
        b.wait();

        let mut spans = Vec::new();
        for iter in 0..128u64 {
          let mut res = sb.alloc_contiguous(&layout).unwrap();
          let tag = ((tid as u64) << 32) | iter;
          res.part_as_uninit_mut::<u64>(p0).unwrap().write(tag);
          res
            .part_vacant(p1)
            .unwrap()
            .put_u64_le(tag ^ 0x5555)
            .unwrap();
          let published = res.commit_trim_last(8).unwrap();
          spans.push((published, tag));

          if iter % 16 == 0 {
            let _ = a.stats();
            let _ = a.discarded();
            a.set_minimum_segment_size(if iter % 32 == 0 { 16 } else { 32 });
          }
          if spans.len() > 8 {
            let (old, old_tag) = spans.remove(0);
            // SAFETY: Exclusively owned committed span initialized by this thread.
            let got = unsafe { a.get_u64_le(old.part_offset(p0).unwrap() as usize) }.unwrap();
            assert_eq!(got, old_tag);
            // SAFETY: Exclusively owned committed span.
            unsafe { a.dealloc(old.memory_offset(), old.memory_size()) };
          }
        }
        for (old, _) in spans {
          // SAFETY: Exclusively owned committed span.
          unsafe { a.dealloc(old.memory_offset(), old.memory_size()) };
        }
        let _ = sb.flush();
      }));
    }

    for h in handles {
      h.join().unwrap();
    }

    let stats = arena.stats();
    assert_eq!(stats.allocated() + stats.remaining(), stats.capacity());
    assert_eq!(
      stats.allocated() - stats.data_offset(),
      stats.freelist_bytes() + stats.discarded()
    );
  }
}
