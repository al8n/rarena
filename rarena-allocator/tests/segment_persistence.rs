#![cfg(all(
  feature = "segment",
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri)
))]

use std::{fs, io::ErrorKind, path::Path};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{
  AnySegment, Buffer, Error, FormatVersion, Freelist, LocalSegment, RecoveryMode, SegmentOptions,
};

const SENTINEL: u32 = u32::MAX;
const DIRTY_FREELIST: u32 = 1;

fn write_u32(buf: &mut [u8], off: usize, val: u32) {
  buf[off..off + 4].copy_from_slice(&val.to_ne_bytes());
}

fn write_node_v1(buf: &mut [u8], off: usize, total_size: u32, prev_all: u32, next_all: u32) {
  write_u32(buf, off, total_size);
  // The low three bits count the bytes of the span in front of the node.
  write_u32(buf, off + 4, prev_all & !7);
  write_u32(buf, off + 8, next_all);
  write_u32(buf, off + 12, SENTINEL);
}

fn make_v1_image(freelist: Freelist, cap: u32, payload: &[u8]) -> (Vec<u8>, usize) {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("seed_v1.bin");
  let payload_off;
  {
    // SAFETY: Fresh exclusive temporary file.
    let arena = unsafe {
      SegmentOptions::new()
        .with_capacity(cap)
        .with_freelist(freelist)
        .with_zeroed(true)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    let mut vb = arena.alloc_uninit(payload.len() as u32).unwrap();
    vb.put_slice(payload).unwrap();
    let span = vb.commit();
    payload_off = span.offset() as usize;
    // Reserve space above payload so freelist injection offsets lie within [data_offset..allocated).
    let mut pad = arena.alloc_bytes_zeroed(256).unwrap();
    // SAFETY: Keep allocated boundary past injected freelist offsets.
    unsafe { pad.detach() };
    arena.flush().unwrap();
  }
  (fs::read(&path).unwrap(), payload_off)
}

#[test]
fn truncations_and_pre_extension_validation_do_not_grow_file() {
  let (good, _) = make_v1_image(Freelist::Optimistic, 512, b"COMMITTED-DATA-1");
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("trunc.bin");

  for trunc_len in [4usize, 7, 55, 64] {
    fs::write(&path, &good[..trunc_len]).unwrap();
    let opts = SegmentOptions::new()
      .with_capacity(1024)
      .with_read(true)
      .with_write(true);
    // SAFETY: Private file rejected before any `set_len` growth.
    let err = unsafe { opts.map_mut::<LocalSegment<'static>, _>(&path) }.unwrap_err();
    assert!(matches!(
      err.kind(),
      ErrorKind::InvalidInput | ErrorKind::InvalidData
    ));
    assert_eq!(
      fs::metadata(&path).unwrap().len() as usize,
      trunc_len,
      "file must not be extended on failed pre-open validation (len={trunc_len})"
    );
  }
}

#[test]
fn preamble_and_header_v1_fault_matrix() {
  let (clean, _) = make_v1_image(Freelist::Optimistic, 512, b"HEADER-CHECK");
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("hdr_fault.bin");

  let mut cases: Vec<(&str, Vec<u8>)> = Vec::new();

  let mut bad_magic = clean.clone();
  bad_magic[2] ^= 0xFF;
  cases.push(("bad_magic", bad_magic));

  let mut bad_magic_ver = clean.clone();
  bad_magic_ver[4..6].copy_from_slice(&99u16.to_le_bytes());
  cases.push(("bad_magic_version", bad_magic_ver));

  for ver in [2u16, u16::MAX] {
    let mut bad_ver = clean.clone();
    bad_ver[6..8].copy_from_slice(&ver.to_le_bytes());
    cases.push(("future_version", bad_ver));
  }

  let mut flipped_endian = clean.clone();
  flipped_endian[0] ^= 0x01;
  cases.push(("flipped_endian", flipped_endian));

  for bit in [0x02u8, 0x80u8] {
    let mut bad_flag = clean.clone();
    bad_flag[0] |= bit;
    cases.push(("reserved_preamble_bit", bad_flag));
  }

  let mut bad_fl = clean.clone();
  bad_fl[1] = 4;
  cases.push(("invalid_freelist_enum", bad_fl));

  // HeaderV1 starts at offset 8 when reserved == 0.
  let mut bad_hdr_size = clean.clone();
  write_u32(&mut bad_hdr_size, 8 + 28, 32);
  cases.push(("bad_header_size", bad_hdr_size));

  let mut bad_data_off = clean.clone();
  write_u32(&mut bad_data_off, 8 + 32, 64);
  cases.push(("bad_data_offset", bad_data_off));

  for bad_cap in [0u32, 2048, 6000, 33_554_432] {
    let mut bad_page = clean.clone();
    write_u32(&mut bad_page, 8 + 36, bad_cap);
    cases.push(("bad_page_alignment_cap", bad_page));
  }

  let mut bad_reserved_zero = clean.clone();
  bad_reserved_zero[8 + 43] = 0x42;
  cases.push(("non_zero_reserved_zero", bad_reserved_zero));

  let mut bad_state = clean.clone();
  write_u32(&mut bad_state, 8 + 24, 0x02);
  cases.push(("unknown_state_flag", bad_state));

  let mut alloc_low = clean.clone();
  write_u32(&mut alloc_low, 8, 55);
  cases.push(("allocated_below_data_offset", alloc_low));

  let mut alloc_high = clean.clone();
  write_u32(&mut alloc_high, 8, 513);
  cases.push(("allocated_past_file_len", alloc_high));

  for (label, bytes) in cases {
    fs::write(&path, &bytes).unwrap();
    for mode in [RecoveryMode::Strict, RecoveryMode::DiscardCorruptFreelist] {
      let opts = SegmentOptions::new()
        .with_recovery_mode(mode)
        .with_read(true)
        .with_write(true);
      // SAFETY: Private file with no concurrent writers.
      let err = unsafe { opts.map_mut::<LocalSegment<'static>, _>(&path) }.unwrap_err();
      assert_eq!(
        err.kind(),
        ErrorKind::InvalidData,
        "case {label} ({mode:?}) expected InvalidData, got {err}"
      );
      // SAFETY: Private file with no concurrent writers.
      let ro_err = unsafe { opts.map::<LocalSegment<'static>, _>(&path) }.unwrap_err();
      assert_eq!(
        ro_err.kind(),
        ErrorKind::InvalidData,
        "case {label} read-only ({mode:?}) expected InvalidData, got {ro_err}"
      );
    }
  }

  // A file with a free list, opened without one.
  fs::write(&path, &clean).unwrap();
  // SAFETY: Private file with no concurrent writers.
  let err = unsafe {
    SegmentOptions::new()
      .with_freelist(Freelist::None)
      .with_read(true)
      .with_write(true)
      .map_mut::<LocalSegment<'static>, _>(&path)
  }
  .unwrap_err();
  assert_eq!(err.kind(), ErrorKind::InvalidData);

  // Disabled freelist mode with non-empty all_free metadata must fail in every recovery mode.
  for fl in [Freelist::None, Freelist::Discard] {
    let (mut disabled, _) = make_v1_image(fl, 512, b"DISABLED");
    write_u32(&mut disabled, 8 + 12, 128);
    write_u32(&mut disabled, 8 + 16, 1);
    write_u32(&mut disabled, 8 + 20, 32);
    write_node_v1(&mut disabled, 128, 32, SENTINEL, SENTINEL);
    fs::write(&path, &disabled).unwrap();
    for mode in [
      RecoveryMode::DiscardCorruptFreelist,
      RecoveryMode::DiscardFreelist,
    ] {
      // SAFETY: Private file with no concurrent writers.
      let err = unsafe {
        SegmentOptions::new()
          .with_freelist(fl)
          .with_recovery_mode(mode)
          .with_read(true)
          .with_write(true)
          .map_mut::<LocalSegment<'static>, _>(&path)
      }
      .unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidData);
    }
  }
}

fn check_freelist_fault_dual<A: AnySegment + core::fmt::Debug>(
  path: &Path,
  label: &str,
  faulty: &[u8],
  payload_off: usize,
  expected_payload: &[u8],
) {
  // 1. RecoveryMode::Strict must reject both mutable and read-only opens.
  fs::write(path, faulty).unwrap();
  let strict = SegmentOptions::new()
    .with_recovery_mode(RecoveryMode::Strict)
    .with_read(true)
    .with_write(true);
  // SAFETY: Private file with no concurrent writers.
  assert_eq!(
    unsafe { strict.map_mut::<A, _>(path) }.unwrap_err().kind(),
    ErrorKind::InvalidData,
    "{label}: strict map_mut must fail"
  );
  // SAFETY: Private file with no concurrent writers.
  assert_eq!(
    unsafe { strict.map::<A, _>(path) }.unwrap_err().kind(),
    ErrorKind::InvalidData,
    "{label}: strict map must fail"
  );

  // 2. RecoveryMode::DiscardCorruptFreelist read-only reports 0/0 without modifying file.
  let recover_ro = SegmentOptions::new()
    .with_recovery_mode(RecoveryMode::DiscardCorruptFreelist)
    .with_read(true);
  {
    // SAFETY: Private file with no concurrent writers.
    let ro = unsafe { recover_ro.map::<A, _>(path) }.unwrap();
    let stats = ro.stats();
    assert_eq!(stats.freelist_nodes(), 0, "{label}: ro recovered nodes");
    assert_eq!(stats.freelist_bytes(), 0, "{label}: ro recovered bytes");
    let view = ro.as_read_only().unwrap();
    assert_eq!(
      view.get_bytes(payload_off, expected_payload.len()).unwrap(),
      expected_payload,
      "{label}: ro recovered payload"
    );
  }
  assert_eq!(fs::read(path).unwrap(), faulty);

  // 3. RecoveryMode::DiscardCorruptFreelist mutable clears freelist on disk and preserves data.
  let recover_rw = recover_ro.with_write(true);
  {
    // SAFETY: Private file with no concurrent writers.
    let rw = unsafe { recover_rw.map_mut::<A, _>(path) }.unwrap();
    let stats = rw.stats();
    assert_eq!(stats.freelist_nodes(), 0, "{label}: rw recovered nodes");
    assert_eq!(stats.freelist_bytes(), 0, "{label}: rw recovered bytes");
    // SAFETY: Committed payload range was initialized before fault injection.
    assert_eq!(
      unsafe { rw.get_bytes(payload_off, expected_payload.len()) },
      expected_payload,
      "{label}: rw recovered payload"
    );
    // Further allocations continue cleanly after recovery.
    let mut b = rw.alloc_uninit(16).unwrap();
    b.put_slice(b"POST-RECOVER-16B").unwrap();
    let _ = b.commit();
    rw.flush().unwrap();
  }

  // Subsequent Strict reopen succeeds cleanly because header freelist was sanitized.
  // SAFETY: Writer dropped above; private file has no concurrent writers.
  let clean_reopen = unsafe { strict.map::<A, _>(path) }.unwrap();
  assert_eq!(clean_reopen.stats().freelist_nodes(), 0);
  assert_eq!(
    clean_reopen
      .as_read_only()
      .unwrap()
      .get_bytes(payload_off, expected_payload.len())
      .unwrap(),
    expected_payload
  );
}

#[test]
fn simulated_mid_freelist_crash_fault_matrix() {
  let payload = b"DURABLE-COMMITTED-USER-RECORD";
  let (clean, payload_off) = make_v1_image(Freelist::Optimistic, 512, payload);
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("crash_ring.bin");

  // Node placement region starts at 128 (aligned, well after payload_off + payload.len() <= 86,
  // and within allocated = 56 + 29 + 256 = 341).
  let mut faults: Vec<(&str, Vec<u8>)> = Vec::new();

  // 1. DIRTY_FREELIST = 1 with otherwise valid ring.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 32);
  write_u32(&mut f, 8 + 24, DIRTY_FREELIST);
  write_node_v1(&mut f, 128, 32, SENTINEL, SENTINEL);
  faults.push(("dirty_freelist_flag", f));

  // 2. Broken head prev_all != SENTINEL.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 32);
  write_node_v1(&mut f, 128, 32, 160, SENTINEL);
  faults.push(("broken_head_prev_all", f));

  // 3. Broken second node prev_all.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 2);
  write_u32(&mut f, 8 + 20, 64);
  write_node_v1(&mut f, 128, 32, SENTINEL, 160);
  write_node_v1(&mut f, 160, 32, 999, SENTINEL);
  faults.push(("broken_node2_prev_all", f));

  // 4. Self-loop cycle.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 32);
  write_node_v1(&mut f, 128, 32, SENTINEL, 128);
  faults.push(("self_loop_cycle", f));

  // 5. Two-node cycle.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 2);
  write_u32(&mut f, 8 + 20, 64);
  write_node_v1(&mut f, 128, 32, SENTINEL, 160);
  write_node_v1(&mut f, 160, 32, 128, 128);
  faults.push(("two_node_cycle", f));

  // 6. Lollipop cycle A -> B -> C -> B.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 3);
  write_u32(&mut f, 8 + 20, 96);
  write_node_v1(&mut f, 128, 32, SENTINEL, 160);
  write_node_v1(&mut f, 160, 32, 128, 192);
  write_node_v1(&mut f, 192, 32, 160, 160);
  faults.push(("lollipop_cycle", f));

  // 7. Unaligned node offset (% 8 != 0).
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 132);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 32);
  write_node_v1(&mut f, 132, 32, SENTINEL, SENTINEL);
  faults.push(("unaligned_offset", f));

  // 8. Offset below data_offset.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 48);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 16);
  faults.push(("offset_below_data_offset", f));

  // 9. 0xFFFF_FFF8 32-bit off + 16 wrap trap.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 0xFFFF_FFF8);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 16);
  faults.push(("offset_u32_wrap_trap", f));

  // 10. Span extends past allocated.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 300);
  write_node_v1(&mut f, 128, 300, SENTINEL, SENTINEL);
  faults.push(("span_past_allocated", f));

  // 11. total_size < 16.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 8);
  write_node_v1(&mut f, 128, 8, SENTINEL, SENTINEL);
  faults.push(("total_size_under_16", f));

  // 12. Overlapping extents [128..192) and [160..224).
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 2);
  write_u32(&mut f, 8 + 20, 128);
  write_node_v1(&mut f, 128, 64, SENTINEL, 160);
  write_node_v1(&mut f, 160, 64, 128, SENTINEL);
  faults.push(("overlapping_extents", f));

  // 13. Count off-by-1.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 2);
  write_u32(&mut f, 8 + 20, 32);
  write_node_v1(&mut f, 128, 32, SENTINEL, SENTINEL);
  faults.push(("count_off_by_one", f));

  // 14. Bytes off-by-1.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 33);
  write_node_v1(&mut f, 128, 32, SENTINEL, SENTINEL);
  faults.push(("bytes_off_by_one", f));

  // 15. The three bytes in front of the second node belong to the first span.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 2);
  write_u32(&mut f, 8 + 20, 67);
  write_node_v1(&mut f, 128, 32, SENTINEL, 160);
  write_node_v1(&mut f, 160, 32, 128, SENTINEL);
  write_u32(&mut f, 160 + 4, 128 | 3);
  faults.push(("lead_overlaps_the_span_below", f));

  // 16. A lead that the header does not count.
  let mut f = clean.clone();
  write_u32(&mut f, 8 + 12, 128);
  write_u32(&mut f, 8 + 16, 1);
  write_u32(&mut f, 8 + 20, 32);
  write_node_v1(&mut f, 128, 32, SENTINEL, SENTINEL);
  write_u32(&mut f, 128 + 4, (SENTINEL & !7) | 5);
  faults.push(("lead_not_in_the_byte_count", f));

  for (label, bytes) in faults {
    check_freelist_fault_dual::<LocalSegment<'static>>(&path, label, &bytes, payload_off, payload);
    #[cfg(target_has_atomic = "64")]
    check_freelist_fault_dual::<Segment<'static>>(&path, label, &bytes, payload_off, payload);
  }
}

/// Opens files whose valid free list names a block that the application still refers to.
fn ignores_the_stored_list<A: AnySegment + core::fmt::Debug>(name: &str) {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join(name);
  let opts = SegmentOptions::new().with_read(true).with_write(true);

  let (mut hostile, live) = make_v1_image(Freelist::Pessimistic, 512, &[0x11; 64]);
  write_u32(&mut hostile, 8 + 12, live as u32);
  write_u32(&mut hostile, 8 + 16, 1);
  write_u32(&mut hostile, 8 + 20, 64);
  write_node_v1(&mut hostile, live, 64, SENTINEL, SENTINEL);
  let mut damaged = hostile.clone();
  write_u32(&mut damaged, 8 + 16, 2);

  // Where a block lies that is allocated when the bump region is full.
  let handed_out = |file: &[u8], mode: RecoveryMode| {
    fs::write(&path, file).unwrap();
    // SAFETY: Private file with no concurrent writers.
    let arena = unsafe { opts.with_recovery_mode(mode).map_mut::<A, _>(&path) }.unwrap();
    let _ = arena
      .alloc_uninit(arena.remaining() as u32)
      .unwrap()
      .commit();
    let block = arena.alloc_uninit(48).ok()?;
    Some(block.offset() as usize)
  };
  for mode in [RecoveryMode::Strict, RecoveryMode::DiscardCorruptFreelist] {
    assert_eq!(handed_out(&hostile, mode), Some(live), "{mode:?}");
  }
  for file in [&hostile, &damaged] {
    assert_eq!(handed_out(file, RecoveryMode::DiscardFreelist), None);
    // The file has no list any more.
    // SAFETY: The arena of `handed_out` was dropped.
    let arena = unsafe { opts.map_mut::<A, _>(&path) }.unwrap();
    assert_eq!(arena.stats().freelist_nodes(), 0);
    assert_eq!(arena.allocated(), arena.capacity());
    drop(arena);

    // A read-only arena reports none, and leaves the file as it is.
    fs::write(&path, file).unwrap();
    let ignore = opts.with_recovery_mode(RecoveryMode::DiscardFreelist);
    // SAFETY: Private file with no concurrent writers.
    let reader = unsafe { ignore.map::<A, _>(&path) }.unwrap();
    let stats = reader.stats();
    assert_eq!((stats.freelist_nodes(), stats.freelist_bytes()), (0, 0));
    drop(reader);
    assert_eq!(&fs::read(&path).unwrap(), file);
  }
}

#[test]
fn a_stored_free_list_is_ignored_on_request() {
  ignores_the_stored_list::<LocalSegment<'static>>("ignore_unsync.bin");
  #[cfg(target_has_atomic = "64")]
  ignores_the_stored_list::<Segment<'static>>("ignore_sync.bin");
}

#[test]
fn pre_open_truncate_create_orphan_lock_meta_and_alignment_traps() {
  let dir = tempfile::tempdir().unwrap();

  // 1. reserved boundary table for v1 vs v0.
  assert!(
    SegmentOptions::new()
      .with_reserved(0xFFFF_FFC0)
      .data_offset_unify_checked::<LocalSegment<'static>>()
      .is_some()
  );
  assert!(
    SegmentOptions::new()
      .with_reserved(0xFFFF_FFC1)
      .data_offset_unify_checked::<LocalSegment<'static>>()
      .is_none()
  );
  assert!(
    SegmentOptions::new()
      .with_reserved(0xFFFF_FFC1)
      .data_offset_for_version::<LocalSegment<'static>>(FormatVersion::V0)
      .is_some()
  );
  assert!(
    SegmentOptions::new()
      .with_reserved(0xFFFF_FFD9)
      .data_offset_for_version::<LocalSegment<'static>>(FormatVersion::V0)
      .is_none()
  );

  // 2. with_create(true) with capacity == None on non-existent path leaves zero orphan files.
  let no_orphan = dir.path().join("no_orphan.bin");
  // SAFETY: File does not exist; open must fail without creating a 0-byte file.
  let err = unsafe {
    SegmentOptions::new()
      .with_create(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<LocalSegment<'static>, _>(&no_orphan)
  }
  .unwrap_err();
  assert_eq!(err.kind(), ErrorKind::NotFound);
  assert!(!no_orphan.exists(), "must not leave an orphan 0-byte file");

  // 3. with_truncate(true) with capacity == None must reject without wiping existing file.
  let existing = dir.path().join("existing_no_wipe.bin");
  fs::write(&existing, b"KEEP-ME-INTACT").unwrap();
  // SAFETY: Rejected pre-open before opening with truncate.
  let err = unsafe {
    SegmentOptions::new()
      .with_truncate(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<LocalSegment<'static>, _>(&existing)
  }
  .unwrap_err();
  assert_eq!(err.kind(), ErrorKind::InvalidInput);
  assert_eq!(fs::read(&existing).unwrap(), b"KEEP-ME-INTACT");

  // 4. with_truncate(true) with capacity == Some(4096) and offset == 4096 creates 8192-byte file.
  let trunc_ok = dir.path().join("trunc_offset.bin");
  fs::write(&trunc_ok, b"OLD-GARBAGE").unwrap();
  {
    // SAFETY: Private temporary file.
    let arena = unsafe {
      SegmentOptions::new()
        .with_truncate(true)
        .with_capacity(4096)
        .with_offset(4096)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&trunc_ok)
    }
    .unwrap();
    assert_eq!(arena.capacity(), 4096);
    assert_eq!(arena.version(), 1);
    arena.flush().unwrap();
  }
  assert_eq!(fs::metadata(&trunc_ok).unwrap().len(), 8192);

  // 5. Non-unified map_anon with lock_meta = true succeeds without locking data mmap.
  let anon = SegmentOptions::new()
    .with_capacity(4096)
    .with_unify(false)
    .with_lock_meta(true)
    .map_anon::<LocalSegment<'static>>()
    .unwrap();
  assert!(!anon.unify());
  drop(anon);

  // 6. reserved = 4088 crosses page 0/1 boundary: preamble [4088..4096), HeaderV1 [4096..4144).
  let page_cross = dir.path().join("page_cross_4088.bin");
  {
    // SAFETY: Private temporary file.
    let arena = unsafe {
      SegmentOptions::new()
        .with_reserved(4088)
        .with_capacity(8192)
        .with_lock_meta(cfg!(not(windows)))
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&page_cross)
    }
    .unwrap();
    assert_eq!(arena.data_offset(), 4144);
    let mut vb = arena.alloc_uninit(16).unwrap();
    vb.put_slice(b"CROSS-PAGE-DATA!").unwrap();
    let span = vb.commit();
    arena
      .flush_header_and_range(span.offset() as usize, span.len() as usize)
      .unwrap();
    arena.flush_header().unwrap();
    // Checked overflow rejection on flush_range.
    assert_eq!(
      arena.flush_range(usize::MAX, 2).unwrap_err().kind(),
      ErrorKind::InvalidInput
    );
  }
  // SAFETY: Writer dropped; reopen read-only and verify ReadOnlyView checked_add overflow rejection.
  let ro = unsafe {
    SegmentOptions::new()
      .with_reserved(4088)
      .with_read(true)
      .map::<LocalSegment<'static>, _>(&page_cross)
  }
  .unwrap();
  let view = ro.as_read_only().unwrap();
  assert_eq!(view.get_bytes(4144, 16).unwrap(), b"CROSS-PAGE-DATA!");
  assert!(matches!(
    view.get_u64_le(usize::MAX - 3),
    Err(Error::OutOfBounds { .. })
  ));
  assert!(matches!(
    view.get_bytes(usize::MAX - 1, 8),
    Err(Error::OutOfBounds { .. })
  ));

  // 7. Synthetic v1 file with page_alignment_cap = 4096 enforces effective cap <= 4096 even on 16 KiB hosts.
  let cap_path = dir.path().join("page_cap_4096.bin");
  let (mut cap_bytes, _) = make_v1_image(Freelist::Optimistic, 65_536, b"CAP4096");
  write_u32(&mut cap_bytes, 8 + 36, 4096);
  fs::write(&cap_path, &cap_bytes).unwrap();
  // SAFETY: Private temporary file with synthetic 4 KiB page_alignment_cap.
  let capped = unsafe {
    SegmentOptions::new()
      .with_read(true)
      .with_write(true)
      .map_mut::<LocalSegment<'static>, _>(&cap_path)
  }
  .unwrap();
  assert!(capped.alloc_uninit_aligned(64, 4096).is_ok());
  assert!(matches!(
    capped.alloc_uninit_aligned(64, 8192),
    Err(Error::InsufficientSpace {
      requested: 64,
      available: 0,
    })
  ));
  assert!(matches!(
    capped.alloc_uninit_aligned(0, 16384),
    Err(Error::InsufficientSpace {
      requested: 0,
      available: 0,
    })
  ));
}

#[test]
fn an_arena_that_cannot_be_made_leaves_no_new_file() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("arena");
  // Without the right to read, the file can be created and not mapped.
  let options = SegmentOptions::new().with_capacity(4096).with_write(true);
  for options in [
    options.with_create_new(true),
    options.with_create(true),
    options.with_create(true).with_truncate(true),
  ] {
    // SAFETY: Nobody else knows the file.
    let refused = unsafe { options.map_mut::<LocalSegment<'static>, _>(&path) };
    assert_eq!(refused.unwrap_err().kind(), ErrorKind::PermissionDenied);
    assert!(!path.exists());

    // A file that was there stays.
    fs::write(&path, b"something else").unwrap();
    // SAFETY: As above.
    let refused = unsafe { options.map_mut::<LocalSegment<'static>, _>(&path) };
    assert!(refused.is_err());
    assert!(path.exists());
    fs::remove_file(&path).unwrap();
  }
}

#[test]
fn map_copy_rejects_truncate_without_unmapping_or_mutating_file() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("cow_truncate.bin");

  let payload_off = {
    // SAFETY: Private temporary file with exclusive writer.
    let arena = unsafe {
      SegmentOptions::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    let mut vb = arena.alloc_uninit(12).unwrap();
    vb.put_slice(b"COW-ORIGINAL").unwrap();
    let span = vb.commit();
    arena.flush().unwrap();
    span.offset() as usize
  };

  let original_bytes = fs::read(&path).unwrap();
  assert_eq!(original_bytes.len(), 4096);

  // Read-only `map_copy`: `try_truncate` and `truncate` must fail cleanly without unmapping.
  {
    // SAFETY: Private temporary file, never mutated externally while mapped.
    let mut cow = unsafe {
      SegmentOptions::new()
        .with_freelist(Freelist::Optimistic)
        .with_read(true)
        .map_copy::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    let mut vb = cow.alloc_uninit(16).unwrap();
    vb.put_slice(b"PRIVATE-COW-DATA").unwrap();
    let priv_span = vb.commit();
    let alloc_before = cow.allocated();

    // There is nothing to write, and no system refuses that.
    cow.flush().unwrap();
    cow.flush_header_and_range(0, 64).unwrap();
    cow.flush_range(0, 64).unwrap();

    assert_eq!(
      cow.try_truncate(8192),
      Err(Error::Io(ErrorKind::Unsupported))
    );
    assert_eq!(
      cow.truncate(8192).unwrap_err().kind(),
      ErrorKind::Unsupported
    );
    assert_eq!(
      cow.truncate(2048).unwrap_err().kind(),
      ErrorKind::Unsupported
    );

    // Arena must remain live and usable with valid `ptr` and `allocated_ptr`.
    assert_eq!(cow.allocated(), alloc_before);
    assert_eq!(cow.stats().allocated() as usize, alloc_before);
    assert_eq!(cow.capacity(), 4096);
    // SAFETY: Private initialized payload written above.
    assert_eq!(
      unsafe { cow.get_bytes(priv_span.offset() as usize, 16) },
      b"PRIVATE-COW-DATA"
    );
    assert!(cow.alloc_uninit(32).is_ok());
  }
  assert_eq!(fs::read(&path).unwrap(), original_bytes);

  // `map_copy` with `.with_write(true).with_truncate(true)` must never truncate the disk file
  // and must still reject `truncate` without converting to a shared mapping.
  {
    // SAFETY: Private temporary file, never mutated externally while mapped.
    let mut cow = unsafe {
      SegmentOptions::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_read(true)
        .with_write(true)
        .with_truncate(true)
        .map_copy::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    // SAFETY: Original committed payload is initialized at `payload_off`.
    assert_eq!(unsafe { cow.get_bytes(payload_off, 12) }, b"COW-ORIGINAL");
    let alloc_before = cow.allocated();
    assert_eq!(
      cow.truncate(8192).unwrap_err().kind(),
      ErrorKind::Unsupported
    );
    assert_eq!(cow.allocated(), alloc_before);
  }
  assert_eq!(fs::read(&path).unwrap(), original_bytes);
}

/// Whoever may only read a file can map it, also as a copy that keeps its writes to itself. The
/// file stays as it is, even if the capacity goes beyond the end of it.
#[cfg(unix)]
#[test]
fn a_file_that_nobody_may_write_to_is_mapped() {
  use std::os::unix::fs::PermissionsExt;

  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("sealed.bin");
  let opts = SegmentOptions::new().with_read(true);
  let offset = {
    let new = opts
      .with_capacity(4096)
      .with_write(true)
      .with_create_new(true);
    // SAFETY: Nobody else knows the file.
    let arena = unsafe { new.map_mut::<LocalSegment<'static>, _>(&path) }.unwrap();
    let mut record = arena.alloc_uninit(6).unwrap();
    record.put_slice(b"SEALED").unwrap();
    record.commit().offset() as usize
  };
  fs::set_permissions(&path, fs::Permissions::from_mode(0o444)).unwrap();
  let sealed = fs::read(&path).unwrap();

  let opts = opts.with_capacity(8192);
  // SAFETY: Nobody writes to the file.
  let arenas = unsafe {
    [
      opts.map::<LocalSegment<'static>, _>(&path).unwrap(),
      opts.map_copy_read_only(&path).unwrap(),
      opts.map_copy(&path).unwrap(),
    ]
  };
  let [.., copy] = &arenas;
  let mut private = copy.alloc_uninit(4).unwrap();
  private.put_slice(b"MINE").unwrap();
  let _ = private.commit();
  for arena in &arenas {
    assert_eq!(arena.capacity(), 4096);
    // SAFETY: The bytes were written before, and nobody changes them.
    assert_eq!(unsafe { arena.get_bytes(offset, 6) }, b"SEALED");
  }
  drop(arenas);
  assert_eq!(fs::read(&path).unwrap(), sealed);

  // Whoever is `root` may write to it all the same.
  if fs::OpenOptions::new().write(true).open(&path).is_err() {
    // SAFETY: As above.
    let refused = unsafe {
      opts
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    };
    assert_eq!(refused.unwrap_err().kind(), ErrorKind::PermissionDenied);
  }
}

#[test]
fn map_mut_truncate_error_preserves_mapping_and_growth_persists() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("mut_truncate.bin");

  let off = {
    // SAFETY: Private temporary file with exclusive writer.
    let mut arena = unsafe {
      SegmentOptions::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    let mut vb = arena.alloc_uninit(12).unwrap();
    vb.put_slice(b"TRUNC-KEEP!!").unwrap();
    let span = vb.commit();
    let alloc_before = arena.allocated();

    // Recoverable capacity error must leave `arena` intact.
    assert!(arena.truncate(usize::MAX).is_err());
    assert!(arena.try_truncate(usize::MAX).is_err());
    assert_eq!(arena.allocated(), alloc_before);
    assert_eq!(arena.capacity(), 4096);

    // Out-of-bounds offset with `len == 0` must be rejected by `flush_*header_and_range`.
    assert_eq!(
      arena
        .flush_header_and_range(usize::MAX, 0)
        .unwrap_err()
        .kind(),
      ErrorKind::InvalidInput
    );
    assert_eq!(
      arena
        .flush_async_header_and_range(usize::MAX, 0)
        .unwrap_err()
        .kind(),
      ErrorKind::InvalidInput
    );
    arena.flush_header().unwrap();

    // Transactional growth preserves existing bytes and updates capacity/file length.
    arena.truncate(8192).unwrap();
    assert_eq!(arena.capacity(), 8192);
    assert_eq!(arena.allocated(), alloc_before);
    arena.flush().unwrap();
    span.offset() as usize
  };

  assert_eq!(fs::metadata(&path).unwrap().len(), 8192);
  // SAFETY: Writer dropped; reopen read-only and verify preserved payload.
  let ro = unsafe {
    SegmentOptions::new()
      .with_read(true)
      .map::<LocalSegment<'static>, _>(&path)
  }
  .unwrap();
  assert_eq!(ro.capacity(), 8192);
  let view = ro.as_read_only().unwrap();
  assert_eq!(view.get_bytes(off, 12).unwrap(), b"TRUNC-KEEP!!");
}

#[test]
fn ondisk_freelist_mutations_and_create_truncate_leave_clean_state() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("create_trunc_freelist.bin");

  // `with_create(true).with_truncate(true)` on a fresh path creates cleanly.
  {
    // SAFETY: Private temporary file with exclusive writer.
    let arena = unsafe {
      SegmentOptions::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_minimum_segment_size(16)
        .with_create(true)
        .with_truncate(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    let _pad = arena.alloc_uninit(3).unwrap().commit();
    let s1 = arena.alloc_uninit(48).unwrap().commit();
    let s2 = arena.alloc_uninit(64).unwrap().commit();
    let _anchor = arena.alloc_uninit(16).unwrap().commit();
    // SAFETY: Exclusively owned spans.
    unsafe {
      assert!(arena.dealloc(s1.memory_offset(), s1.memory_size()));
      assert!(arena.dealloc(s2.memory_offset(), s2.memory_size()));
    }
    let _reused = arena.alloc_uninit(32).unwrap().commit();
    arena.flush().unwrap();
  }

  // Reopen under strict recovery to verify `DIRTY_FREELIST == 0` and intact freelist metadata.
  {
    // SAFETY: Writer dropped.
    let ro = unsafe {
      SegmentOptions::new()
        .with_read(true)
        .with_recovery_mode(RecoveryMode::Strict)
        .map::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    assert_eq!(ro.stats().format_version(), FormatVersion::V1);
  }

  // `with_create(true).with_truncate(true)` on an existing path resets cleanly (`Segment`).
  #[cfg(target_has_atomic = "64")]
  {
    // SAFETY: Previous reader dropped; exclusive writer on private temp file.
    let arena = unsafe {
      SegmentOptions::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Pessimistic)
        .with_minimum_segment_size(16)
        .with_create(true)
        .with_truncate(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<Segment<'static>, _>(&path)
    }
    .unwrap();
    let s1 = arena.alloc_uninit(64).unwrap().commit();
    let _anchor = arena.alloc_uninit(16).unwrap().commit();
    // SAFETY: Exclusively owned span.
    unsafe {
      assert!(arena.dealloc(s1.memory_offset(), s1.memory_size()));
    }
    let discarded = arena.discard_freelist().unwrap();
    assert_eq!(discarded, 64);
    arena.flush().unwrap();
  }
}

fn starts_in_a_blank_file<A: AnySegment + core::fmt::Debug>(name: &str) {
  const CAP: usize = 96 * 1024;
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join(name);
  let opts = SegmentOptions::new()
    .with_capacity(CAP as u32)
    .with_read(true)
    .with_write(true);
  let zeros_but_one = |len: usize, at: usize| {
    let mut file = vec![0u8; len];
    file[at] = 0xA5;
    file
  };

  // No byte, too few of them, the right number, and one that lies behind the arena.
  for file in [
    Vec::new(),
    vec![0; 100],
    vec![0; CAP],
    zeros_but_one(CAP + 1, CAP),
  ] {
    fs::write(&path, &file).unwrap();
    // SAFETY: Private file with no concurrent writers.
    let err = unsafe { opts.map_mut::<A, _>(&path) }.unwrap_err();
    assert!(matches!(
      err.kind(),
      ErrorKind::InvalidInput | ErrorKind::InvalidData
    ));
    assert_eq!(fs::read(&path).unwrap(), file);

    {
      // SAFETY: Private file with no concurrent writers.
      let arena = unsafe { opts.with_create(true).map_mut::<A, _>(&path) }.unwrap();
      assert_eq!(arena.capacity(), CAP);
      assert_eq!(arena.allocated(), arena.data_offset());
      let mut record = arena.alloc_uninit(4).unwrap();
      record.put_slice(b"KEPT").unwrap();
      let _ = record.commit();
    }
    if let Some(behind) = file.get(CAP) {
      assert_eq!(fs::read(&path).unwrap()[CAP], *behind);
    }

    // It has an arena now, which is not started again.
    // SAFETY: The arena above was dropped.
    let arena = unsafe { opts.with_create(true).map_mut::<A, _>(&path) }.unwrap();
    // SAFETY: Written above.
    assert_eq!(unsafe { arena.get_bytes(arena.data_offset(), 4) }, b"KEPT");
  }

  // One byte in the place of the arena can be data: in the header, behind it, and far behind it.
  for file in [
    zeros_but_one(CAP, 20),
    zeros_but_one(100, 99),
    zeros_but_one(CAP, 56),
    zeros_but_one(CAP, 64 * 1024),
    zeros_but_one(CAP, CAP - 1),
  ] {
    for create in [false, true] {
      fs::write(&path, &file).unwrap();
      // SAFETY: Private file with no concurrent writers.
      let err = unsafe { opts.with_create(create).map_mut::<A, _>(&path) }.unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidData);
      assert_eq!(fs::read(&path).unwrap(), file);
    }
  }

  // The bytes in front of `offset` are not the arena's.
  let file = zeros_but_one(64 * 1024, 7);
  fs::write(&path, &file).unwrap();
  let shifted = opts.with_offset(file.len() as u64).with_create(true);
  // SAFETY: Private file with no concurrent writers.
  drop(unsafe { shifted.map_mut::<A, _>(&path) }.unwrap());
  let written = fs::read(&path).unwrap();
  assert_eq!(written.len(), file.len() + CAP);
  assert_eq!(&written[..file.len()], file);

  // A reserved prefix that the application does not use is zero, and the arena is behind it.
  fs::remove_file(&path).unwrap();
  let reserved = opts.with_reserved(80 * 1024).with_create(true);
  // SAFETY: Fresh exclusive temporary file.
  let arena = unsafe { reserved.map_mut::<A, _>(&path) }.unwrap();
  let _ = arena.alloc_uninit(100).unwrap().commit();
  let allocated = arena.allocated();
  drop(arena);
  // SAFETY: The arena above was dropped.
  let arena = unsafe { reserved.map_mut::<A, _>(&path) }.unwrap();
  assert_eq!(arena.allocated(), allocated);
  drop(arena);

  // Opened with the wrong options, it is refused and not started again.
  let file = fs::read(&path).unwrap();
  // SAFETY: The arena above was dropped.
  let err = unsafe { opts.with_create(true).map_mut::<A, _>(&path) }.unwrap_err();
  assert_eq!(err.kind(), ErrorKind::InvalidData);
  assert_eq!(fs::read(&path).unwrap(), file);
}

#[test]
fn a_file_that_holds_nothing_yet_gets_an_arena_only_with_create() {
  starts_in_a_blank_file::<LocalSegment<'static>>("blank_unsync.bin");
  #[cfg(target_has_atomic = "64")]
  starts_in_a_blank_file::<Segment<'static>>("blank_sync.bin");
}

fn closes<A: AnySegment + core::fmt::Debug>(name: &str) {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join(name);
  let opts = SegmentOptions::new().with_read(true).with_write(true);

  let offset;
  {
    // SAFETY: Fresh exclusive temporary file.
    let arena = unsafe {
      opts
        .with_capacity(4096)
        .with_create_new(true)
        .map_mut::<A, _>(&path)
    }
    .unwrap();
    let mut record = arena.alloc_uninit(6).unwrap();
    record.put_slice(b"CLOSED").unwrap();
    offset = record.commit().offset() as usize;

    // Another handle goes on.
    let other = arena.clone();
    arena.close().unwrap();
    assert_eq!(other.refs(), 1);
    assert_eq!(&fs::read(&path).unwrap()[offset..offset + 6], b"CLOSED");
    let _ = other.alloc_uninit(6).unwrap().commit();
    other.close().unwrap();
  }

  // There is nothing to write for an arena that no file keeps.
  // SAFETY: The writer is closed.
  let reader = unsafe { opts.map::<A, _>(&path) }.unwrap();
  assert_eq!(
    reader.as_read_only().unwrap().get_bytes(offset, 6).unwrap(),
    b"CLOSED"
  );
  reader.close().unwrap();

  let before = fs::read(&path).unwrap();
  // SAFETY: The reader is closed.
  let copy = unsafe { opts.map_copy::<A, _>(&path) }.unwrap();
  let mut private = copy.alloc_uninit(4).unwrap();
  private.put_slice(b"MINE").unwrap();
  let _ = private.commit();
  copy.close().unwrap();
  assert_eq!(fs::read(&path).unwrap(), before);

  let opts = opts.with_capacity(4096);
  opts.alloc::<A>().unwrap().close().unwrap();
  opts.map_anon::<A>().unwrap().close().unwrap();

  // SAFETY: The copy is closed.
  let last = unsafe { opts.map_mut::<A, _>(&path) }.unwrap();
  last.remove_on_drop(true);
  last.close().unwrap();
  assert!(!path.exists());
}

#[test]
fn close_writes_the_file_and_lets_other_handles_go_on() {
  closes::<LocalSegment<'static>>("close_unsync.bin");
  #[cfg(target_has_atomic = "64")]
  closes::<Segment<'static>>("close_sync.bin");
}

/// Three parts of a file, whole pages on every system: the header, a reference to an object, and
/// the object itself.
const PART: usize = 64 * 1024;
const OBJECT: &[u8] = b"REACHABLE-ONLY-WHEN-IT-IS-SAFE";

/// Opens the parts as a loss of power left them. `None` if nothing refers to the object, else
/// whether the arena still has it.
fn object_after_power_loss(path: &Path, parts: [&[u8]; 3]) -> Option<bool> {
  fs::write(path, parts.concat()).unwrap();
  // SAFETY: Private file with no concurrent writers.
  let arena = unsafe {
    SegmentOptions::new()
      .with_read(true)
      .with_write(true)
      .map_mut::<LocalSegment<'static>, _>(path)
  }
  .unwrap();
  // SAFETY: The reference is initialized in both states of its part.
  let offset = unsafe { arena.get_u64_le(PART) }.unwrap() as usize;
  if offset == 0 {
    return None;
  }
  let next = arena.alloc_uninit(1).unwrap().commit();
  Some(next.offset() as usize >= offset + OBJECT.len())
}

#[test]
fn the_documented_order_of_writes_survives_a_loss_of_power() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("order.bin");
  let opts = SegmentOptions::new().with_read(true).with_write(true);
  {
    // SAFETY: Fresh exclusive temporary file.
    let arena = unsafe {
      opts
        .with_capacity(3 * PART as u32)
        .with_create_new(true)
        .map_mut::<LocalSegment<'static>, _>(&path)
    }
    .unwrap();
    let fill = (PART - arena.data_offset()) as u32;
    let _ = arena.alloc_uninit(fill).unwrap().commit();
    let mut reference = arena.alloc_uninit(PART as u32).unwrap();
    reference.put_u64_le(0).unwrap();
    assert_eq!(reference.commit().offset() as usize, PART);
  }
  let before = fs::read(&path).unwrap();
  {
    // SAFETY: The arena above was dropped.
    let arena = unsafe { opts.map_mut::<LocalSegment<'static>, _>(&path) }.unwrap();
    let mut object = arena.alloc_uninit(OBJECT.len() as u32).unwrap();
    object.put_slice(OBJECT).unwrap();
    let offset = object.commit().offset();
    assert_eq!(offset as usize, 2 * PART);
    arena
      .flush_header_and_range(offset as usize, OBJECT.len())
      .unwrap();
    // SAFETY: The eight bytes are initialized, and nothing else uses them.
    unsafe { arena.get_bytes_mut(PART, 8) }.copy_from_slice(&u64::from(offset).to_le_bytes());
    arena.flush_range(PART, 8).unwrap();
  }
  let after = fs::read(&path).unwrap();

  let old: Vec<&[u8]> = before.chunks(PART).collect();
  let new: Vec<&[u8]> = after.chunks(PART).collect();
  // The object and the header are flushed first, and either can arrive alone.
  for parts in [
    [old[0], old[1], old[2]],
    [new[0], old[1], old[2]],
    [old[0], old[1], new[2]],
    [new[0], old[1], new[2]],
  ] {
    assert_eq!(object_after_power_loss(&path, parts), None);
  }
  let parts = [new[0], new[1], new[2]];
  assert_eq!(object_after_power_loss(&path, parts), Some(true));
  // This is what can be left when the reference is flushed together with the header.
  let parts = [old[0], new[1], new[2]];
  assert_eq!(object_after_power_loss(&path, parts), Some(false));
}

fn either_list_policy_goes_on<A: AnySegment + core::fmt::Debug>(name: &str) {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join(name);
  let open = |freelist: Freelist| {
    SegmentOptions::new()
      .with_freelist(freelist)
      .with_read(true)
      .with_write(true)
  };
  let (sizes, start, live);
  {
    // SAFETY: Fresh exclusive temporary file.
    let arena = unsafe {
      open(Freelist::Optimistic)
        .with_capacity(1024)
        .with_create_new(true)
        .map_mut::<A, _>(&path)
    }
    .unwrap();
    let _ = arena.alloc_uninit(3).unwrap().commit();
    let blocks = [61u32, 90, 43].map(|size| arena.alloc_uninit(size).unwrap().commit());
    let mut rest = arena.alloc_uninit(arena.remaining() as u32).unwrap();
    rest.put_slice(b"LIVE").unwrap();
    let rest = rest.commit();
    live = rest.offset() as usize;
    start = blocks[0].memory_offset();
    sizes = 61 + 90 + 43;
    for i in [1, 0, 2] {
      // SAFETY: Exclusively owned spans, each freed once.
      assert!(unsafe { arena.dealloc(blocks[i].memory_offset(), blocks[i].memory_size()) });
    }
    assert_eq!(arena.stats().freelist_bytes(), sizes);
    arena.flush().unwrap();
  }

  for round in 0..3 {
    let freelist = [Freelist::Pessimistic, Freelist::Optimistic][round % 2];
    // SAFETY: The previous arena was dropped.
    let arena = unsafe { open(freelist).map_mut::<A, _>(&path) }.unwrap();
    let stats = arena.stats();
    assert_eq!(stats.freelist_bytes(), sizes, "round {round}");
    assert_eq!(stats.freelist_nodes(), if round == 0 { 3 } else { 1 });
    let joined = arena.alloc_uninit(sizes - 7).unwrap().commit();
    assert_eq!(joined.memory_offset(), start);
    assert_eq!(joined.memory_size(), sizes);
    // SAFETY: Exclusively owned span, freed once.
    assert!(unsafe { arena.dealloc(joined.memory_offset(), joined.memory_size()) });
    // SAFETY: Written when the file was made.
    assert_eq!(unsafe { arena.get_bytes(live, 4) }, b"LIVE");
    assert_eq!(arena.discarded(), 0);
    arena.flush().unwrap();
  }
}

#[test]
fn a_file_goes_on_under_either_list_policy() {
  either_list_policy_goes_on::<LocalSegment<'static>>("policy_unsync.bin");
  #[cfg(target_has_atomic = "64")]
  either_list_policy_goes_on::<Segment<'static>>("policy_sync.bin");
}
