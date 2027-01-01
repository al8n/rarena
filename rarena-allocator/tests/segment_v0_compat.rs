#![cfg(all(
  feature = "segment",
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri)
))]

use std::{fs, io::ErrorKind, num::NonZeroU32, path::PathBuf};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{
  AnySegment, Buffer, ContiguousLayout, FormatVersion, Freelist, LegacyV0Policy, LocalSegment,
  SegmentOptions,
};

fn fixture_path(name: &str) -> PathBuf {
  PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("tests")
    .join("fixtures")
    .join("offset_v0")
    .join(name)
}

#[test]
fn committed_v0_fixtures_match_expected_crc32() {
  for (name, expected_crc, expected_len) in [
    ("v0_sync_optimistic_r0.bin", 0xF616_9FBAu32, 512usize),
    ("v0_unsync_pessimistic_r5.bin", 0x7FD8_E422u32, 512usize),
    ("v0_discard_r0.bin", 0x980A_F0F1u32, 256usize),
  ] {
    let bytes = fs::read(fixture_path(name)).unwrap();
    assert_eq!(
      bytes.len(),
      expected_len,
      "fixture length mismatch for {name}"
    );
    assert_eq!(
      crc32fast::hash(&bytes),
      expected_crc,
      "fixture CRC32 mismatch for {name}"
    );
  }
}

fn check_read_only_default_policy<A: AnySegment + core::fmt::Debug>() {
  // 1. v0_sync_optimistic_r0.bin
  let p1 = fixture_path("v0_sync_optimistic_r0.bin");
  let orig1 = fs::read(&p1).unwrap();
  for copy_ro in [false, true] {
    let opts = SegmentOptions::new()
      .with_magic_version(0x1234)
      .with_read(true);
    // SAFETY: Committed immutable fixture file with no concurrent writers.
    let arena = unsafe {
      if copy_ro {
        opts.map_copy_read_only::<A, _>(&p1)
      } else {
        opts.map::<A, _>(&p1)
      }
    }
    .unwrap();
    assert_eq!(arena.version(), 0);
    assert_eq!(arena.data_offset(), 32);
    assert_eq!(arena.allocated(), 195);
    assert_eq!(arena.discarded(), 22);
    let stats = arena.stats();
    assert_eq!(stats.format_version(), FormatVersion::V0);
    assert_eq!(stats.freelist_nodes(), 2);
    assert_eq!(stats.freelist_bytes(), 64 + 32);
    assert!(stats.read_only());

    let view = arena.as_read_only().unwrap();
    assert_eq!(view.reserved_slice(), b"");
    assert_eq!(view.get_bytes(32, 13).unwrap(), b"v0-sync-rec-0");
    assert_eq!(view.get_bytes(45, 21).unwrap(), b"v0-sync-rec-1-payload");
    assert_eq!(view.get_bytes(184, 11).unwrap(), b"TAIL-ANCHOR");
  }

  // Mutable reopen fails under default LegacyV0Policy::ReadOnlyOnly without touching disk.
  let mut_opts = SegmentOptions::new()
    .with_magic_version(0x1234)
    .with_freelist(Freelist::Optimistic)
    .with_read(true)
    .with_write(true);
  // SAFETY: Expected fail-closed rejection before any writes.
  assert_eq!(
    unsafe { mut_opts.map_mut::<A, _>(&p1) }.unwrap_err().kind(),
    ErrorKind::InvalidData
  );
  // SAFETY: Expected fail-closed rejection before any writes.
  assert_eq!(
    unsafe { mut_opts.map_copy::<A, _>(&p1) }
      .unwrap_err()
      .kind(),
    ErrorKind::InvalidData
  );
  assert_eq!(fs::read(&p1).unwrap(), orig1);

  // 2. v0_unsync_pessimistic_r5.bin (contains persisted @104:0 zero-size tombstone)
  let p2 = fixture_path("v0_unsync_pessimistic_r5.bin");
  let orig2 = fs::read(&p2).unwrap();
  for copy_ro in [false, true] {
    let opts = SegmentOptions::new()
      .with_reserved(5)
      .with_magic_version(0x5678)
      .with_read(true);
    // SAFETY: Committed immutable fixture file with no concurrent writers.
    let arena = unsafe {
      if copy_ro {
        opts.map_copy_read_only::<A, _>(&p2)
      } else {
        opts.map::<A, _>(&p2)
      }
    }
    .unwrap();
    assert_eq!(arena.version(), 0);
    assert_eq!(arena.data_offset(), 40);
    assert_eq!(arena.allocated(), 179);
    assert_eq!(arena.discarded(), 26);
    let stats = arena.stats();
    assert_eq!(stats.format_version(), FormatVersion::V0);
    // Live nodes are @72:24 and @112:48; @104:0 tombstone must be skipped by stats().
    assert_eq!(stats.freelist_nodes(), 2);
    assert_eq!(stats.freelist_bytes(), 24 + 48);

    let view = arena.as_read_only().unwrap();
    assert_eq!(view.reserved_slice(), b"CRC32");
    assert_eq!(view.get_bytes(40, 15).unwrap(), b"v0-unsync-rec-A");
    assert_eq!(view.get_bytes(55, 15).unwrap(), b"v0-unsync-rec-B");
    assert_eq!(view.get_bytes(168, 11).unwrap(), b"TAIL-ANCHOR");
  }
  assert_eq!(fs::read(&p2).unwrap(), orig2);

  // 3. v0_discard_r0.bin
  let p3 = fixture_path("v0_discard_r0.bin");
  let opts3 = SegmentOptions::new()
    .with_magic_version(0x0001)
    .with_read(true);
  // SAFETY: Committed immutable fixture file with no concurrent writers.
  let arena3 = unsafe { opts3.map::<A, _>(&p3) }.unwrap();
  assert_eq!(arena3.version(), 0);
  assert_eq!(arena3.data_offset(), 32);
  assert_eq!(arena3.allocated(), 66);
  assert_eq!(arena3.discarded(), 12);
  let stats3 = arena3.stats();
  assert_eq!(stats3.freelist_nodes(), 0);
  assert_eq!(stats3.freelist_bytes(), 0);
  let view3 = arena3.as_read_only().unwrap();
  assert_eq!(view3.get_bytes(32, 23).unwrap(), b"v0-discard-only-payload");
  assert_eq!(view3.get_bytes(55, 11).unwrap(), b"TAIL-ANCHOR");
}

#[test]
fn legacy_v0_fixtures_read_only_cross_reopen() {
  check_read_only_default_policy::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check_read_only_default_policy::<Segment<'static>>();
}

#[test]
fn legacy_v0_tiny_40_byte_file_opens_under_default_options() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("tiny_v0_40b.bin");
  {
    // SAFETY: Fresh exclusive temporary file.
    let writer = unsafe {
      SegmentOptions::new()
        .with_format_version(FormatVersion::V0)
        .with_capacity(40)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    assert_eq!(writer.data_offset(), 32);
    let mut b = writer.alloc_uninit(8).unwrap();
    b.put_slice(b"TINY_V0!").unwrap();
    let _ = b.commit();
    writer.flush().unwrap();
  }
  assert_eq!(fs::metadata(&path).unwrap().len(), 40);

  // Default SegmentOptions::new() has FormatVersion::V1 (56 B prefix), yet reopening a 40 B v0 file
  // read-only must succeed via version-independent preamble dispatch.
  // SAFETY: Private flushed temporary file with no concurrent writers.
  let ro = unsafe {
    SegmentOptions::new()
      .with_read(true)
      .map::<LocalSegment<'static>, _>(&path)
  }
  .unwrap();
  assert_eq!(ro.version(), 0);
  assert_eq!(ro.data_offset(), 32);
  assert_eq!(ro.allocated(), 40);
  assert_eq!(
    ro.as_read_only().unwrap().get_bytes(32, 8).unwrap(),
    b"TINY_V0!"
  );
}

fn check_read_write_compat<A: AnySegment + core::fmt::Debug>() {
  let src = fixture_path("v0_unsync_pessimistic_r5.bin");
  let orig = fs::read(&src).unwrap();

  // (a) Copy-on-write map_copy directly on committed fixture leaves disk file bit-identical.
  {
    let opts = SegmentOptions::new()
      .with_reserved(5)
      .with_magic_version(0x5678)
      .with_freelist(Freelist::Pessimistic)
      .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
      .with_read(true);
    // SAFETY: Copy-on-write mapping of immutable fixture file.
    let cow = unsafe { opts.map_copy::<A, _>(&src) }.unwrap();
    assert_eq!(cow.version(), 0);
    let mut fill = cow.alloc_bytes(cow.remaining() as u32).unwrap();
    // SAFETY: Pin bump tail so next allocation exercises the v0 freelist with tombstone.
    unsafe { fill.detach() };
    drop(fill);
    let mut reused = cow.alloc_uninit(40).unwrap();
    reused.put_slice(b"cow-tombstone-splice").unwrap();
    let span = reused.commit();
    assert_eq!(span.offset(), 120);
  }
  assert_eq!(fs::read(&src).unwrap(), orig);

  // (b) Real map_mut persistence on a tempfile copy + SubBump + alloc_contiguous + flush + reopen.
  let dir = tempfile::tempdir().unwrap();
  let copy_path = dir.path().join("v0_rw_compat.bin");
  fs::write(&copy_path, &orig).unwrap();

  let (reused_off, contig_key_off, contig_val_off);
  {
    let opts = SegmentOptions::new()
      .with_reserved(5)
      .with_magic_version(0x5678)
      .with_freelist(Freelist::Pessimistic)
      .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
      .with_read(true)
      .with_write(true);
    // SAFETY: Private temporary copy with exclusive access.
    let arena = unsafe { opts.map_mut::<A, _>(&copy_path) }.unwrap();
    assert_eq!(arena.version(), 0);

    // Allocate via SubBump and contiguous layout from bump tail.
    let mut sb = arena.sub_bump(NonZeroU32::new(128).unwrap()).unwrap();
    let (layout, p_hdr) = ContiguousLayout::new().push_typed::<u64>().unwrap();
    let (layout, p_key) = layout.push_bytes(10).unwrap();
    let (layout, p_val) = layout.push_bytes(16).unwrap();
    let mut res = sb.alloc_contiguous(&layout).unwrap();
    res
      .part_as_uninit_mut::<u64>(p_hdr)
      .unwrap()
      .write(0x1122_3344_5566_7788u64.to_le());
    res
      .part_vacant(p_key)
      .unwrap()
      .put_slice(b"v0-sub-key")
      .unwrap();
    res
      .part_vacant(p_val)
      .unwrap()
      .put_slice(b"v0-sub-val")
      .unwrap();
    let published = res.commit_trim_last(10).unwrap();
    contig_key_off = published.part_offset(p_key).unwrap() as usize;
    contig_val_off = published.part_offset(p_val).unwrap() as usize;
    let _ = sb.flush();
    drop(sb);

    // Fill remaining bump space so the next allocation splices past the @104:0 tombstone.
    let rem = arena.remaining() as u32;
    if rem > 0 {
      let mut fill = arena.alloc_bytes_zeroed(rem).unwrap();
      // SAFETY: Keep tail occupied in the persisted image.
      unsafe { fill.detach() };
    }
    let mut spliced = arena.alloc_uninit(40).unwrap();
    spliced.put_slice(b"persisted-after-tombstone").unwrap();
    let span = spliced.commit();
    reused_off = span.offset() as usize;
    assert_eq!(reused_off, 120);
    arena.flush().unwrap();
  }

  // Reopen read-only under default LegacyV0Policy::ReadOnlyOnly and verify persistence.
  // SAFETY: Writer dropped above; private file has no concurrent writers.
  let ro = unsafe {
    SegmentOptions::new()
      .with_reserved(5)
      .with_magic_version(0x5678)
      .with_read(true)
      .map::<A, _>(&copy_path)
  }
  .unwrap();
  assert_eq!(ro.version(), 0);
  let stats = ro.stats();
  // Only @72:24 remains in the v0 freelist after @112:48 was consumed and @104:0 spliced out.
  assert_eq!(stats.freelist_nodes(), 1);
  assert_eq!(stats.freelist_bytes(), 24);
  let view = ro.as_read_only().unwrap();
  assert_eq!(view.reserved_slice(), b"CRC32");
  assert_eq!(view.get_bytes(40, 15).unwrap(), b"v0-unsync-rec-A");
  assert_eq!(
    view.get_bytes(reused_off, 25).unwrap(),
    b"persisted-after-tombstone"
  );
  assert_eq!(view.get_bytes(contig_key_off, 10).unwrap(), b"v0-sub-key");
  assert_eq!(view.get_bytes(contig_val_off, 10).unwrap(), b"v0-sub-val");
}

#[test]
fn legacy_v0_read_write_compat_and_persistence() {
  check_read_write_compat::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check_read_write_compat::<Segment<'static>>();
}

#[test]
fn legacy_v0_reject_policy_blocks_all_fixtures() {
  let cases = [
    (
      "v0_sync_optimistic_r0.bin",
      0u32,
      0x1234u16,
      Freelist::Optimistic,
    ),
    (
      "v0_unsync_pessimistic_r5.bin",
      5,
      0x5678,
      Freelist::Pessimistic,
    ),
    ("v0_discard_r0.bin", 0, 0x0001, Freelist::Discard),
  ];
  for (name, reserved, magic, fl) in cases {
    let p = fixture_path(name);
    let ro_opts = SegmentOptions::new()
      .with_reserved(reserved)
      .with_magic_version(magic)
      .with_legacy_v0_policy(LegacyV0Policy::Reject)
      .with_read(true);
    let rw_opts = ro_opts.with_freelist(fl).with_write(true);

    // SAFETY: Private immutable fixtures; all opens must fail with InvalidData.
    unsafe {
      assert_eq!(
        ro_opts
          .map::<LocalSegment<'static>, _>(&p)
          .unwrap_err()
          .kind(),
        ErrorKind::InvalidData
      );
      assert_eq!(
        ro_opts
          .map_copy_read_only::<LocalSegment<'static>, _>(&p)
          .unwrap_err()
          .kind(),
        ErrorKind::InvalidData
      );
      assert_eq!(
        rw_opts
          .map_mut::<LocalSegment<'static>, _>(&p)
          .unwrap_err()
          .kind(),
        ErrorKind::InvalidData
      );
      assert_eq!(
        rw_opts
          .map_copy::<LocalSegment<'static>, _>(&p)
          .unwrap_err()
          .kind(),
        ErrorKind::InvalidData
      );
      #[cfg(target_has_atomic = "64")]
      {
        assert_eq!(
          ro_opts.map::<Segment<'static>, _>(&p).unwrap_err().kind(),
          ErrorKind::InvalidData
        );
        assert_eq!(
          rw_opts
            .map_mut::<Segment<'static>, _>(&p)
            .unwrap_err()
            .kind(),
          ErrorKind::InvalidData
        );
      }
    }
  }
}
