#![cfg(all(
  feature = "offset",
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri)
))]

use std::{fs, io::ErrorKind, path::Path};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::offset::sync;
use rarena_allocator::offset::{
  Allocator, Buffer, Error, FormatVersion, Freelist, Options, RecoveryMode, unsync,
};

const SENTINEL: u32 = u32::MAX;
const DIRTY_FREELIST: u32 = 1;

fn write_u32(buf: &mut [u8], off: usize, val: u32) {
  buf[off..off + 4].copy_from_slice(&val.to_ne_bytes());
}

fn write_node_v1(buf: &mut [u8], off: usize, total_size: u32, prev_all: u32, next_all: u32) {
  write_u32(buf, off, total_size);
  write_u32(buf, off + 4, prev_all);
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
      Options::new()
        .with_capacity(cap)
        .with_freelist(freelist)
        .with_zeroed(true)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<unsync::Arena, _>(&path)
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
    let opts = Options::new()
      .with_capacity(1024)
      .with_read(true)
      .with_write(true);
    // SAFETY: Private file rejected before any `set_len` growth.
    let err = unsafe { opts.map_mut::<unsync::Arena, _>(&path) }.unwrap_err();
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
      let opts = Options::new()
        .with_recovery_mode(mode)
        .with_read(true)
        .with_write(true);
      // SAFETY: Private file with no concurrent writers.
      let err = unsafe { opts.map_mut::<unsync::Arena, _>(&path) }.unwrap_err();
      assert_eq!(
        err.kind(),
        ErrorKind::InvalidData,
        "case {label} ({mode:?}) expected InvalidData, got {err}"
      );
      // SAFETY: Private file with no concurrent writers.
      let ro_err = unsafe { opts.map::<unsync::Arena, _>(&path) }.unwrap_err();
      assert_eq!(
        ro_err.kind(),
        ErrorKind::InvalidData,
        "case {label} read-only ({mode:?}) expected InvalidData, got {ro_err}"
      );
    }
  }

  // Mutable freelist mismatch.
  fs::write(&path, &clean).unwrap();
  // SAFETY: Private file with no concurrent writers.
  let err = unsafe {
    Options::new()
      .with_freelist(Freelist::Pessimistic)
      .with_read(true)
      .with_write(true)
      .map_mut::<unsync::Arena, _>(&path)
  }
  .unwrap_err();
  assert_eq!(err.kind(), ErrorKind::InvalidData);

  // Disabled freelist mode with non-empty all_free metadata must fail even under DiscardCorruptFreelist.
  for fl in [Freelist::None, Freelist::Discard] {
    let (mut disabled, _) = make_v1_image(fl, 512, b"DISABLED");
    write_u32(&mut disabled, 8 + 12, 128);
    write_u32(&mut disabled, 8 + 16, 1);
    write_u32(&mut disabled, 8 + 20, 32);
    write_node_v1(&mut disabled, 128, 32, SENTINEL, SENTINEL);
    fs::write(&path, &disabled).unwrap();
    // SAFETY: Private file with no concurrent writers.
    let err = unsafe {
      Options::new()
        .with_freelist(fl)
        .with_recovery_mode(RecoveryMode::DiscardCorruptFreelist)
        .with_read(true)
        .with_write(true)
        .map_mut::<unsync::Arena, _>(&path)
    }
    .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
  }
}

fn check_freelist_fault_dual<A: Allocator + core::fmt::Debug>(
  path: &Path,
  label: &str,
  faulty: &[u8],
  payload_off: usize,
  expected_payload: &[u8],
) {
  // 1. RecoveryMode::Strict must reject both mutable and read-only opens.
  fs::write(path, faulty).unwrap();
  let strict = Options::new()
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
  let recover_ro = Options::new()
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

  for (label, bytes) in faults {
    check_freelist_fault_dual::<unsync::Arena>(&path, label, &bytes, payload_off, payload);
    #[cfg(target_has_atomic = "64")]
    check_freelist_fault_dual::<sync::Arena>(&path, label, &bytes, payload_off, payload);
  }
}

#[test]
fn pre_open_truncate_create_orphan_lock_meta_and_alignment_traps() {
  let dir = tempfile::tempdir().unwrap();

  // 1. reserved boundary table for v1 vs v0.
  assert!(
    Options::new()
      .with_reserved(0xFFFF_FFC0)
      .data_offset_unify_checked::<unsync::Arena>()
      .is_some()
  );
  assert!(
    Options::new()
      .with_reserved(0xFFFF_FFC1)
      .data_offset_unify_checked::<unsync::Arena>()
      .is_none()
  );
  assert!(
    Options::new()
      .with_reserved(0xFFFF_FFC1)
      .data_offset_for_version::<unsync::Arena>(FormatVersion::V0)
      .is_some()
  );
  assert!(
    Options::new()
      .with_reserved(0xFFFF_FFD9)
      .data_offset_for_version::<unsync::Arena>(FormatVersion::V0)
      .is_none()
  );

  // 2. with_create(true) with capacity == None on non-existent path leaves zero orphan files.
  let no_orphan = dir.path().join("no_orphan.bin");
  // SAFETY: File does not exist; open must fail without creating a 0-byte file.
  let err = unsafe {
    Options::new()
      .with_create(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<unsync::Arena, _>(&no_orphan)
  }
  .unwrap_err();
  assert_eq!(err.kind(), ErrorKind::NotFound);
  assert!(!no_orphan.exists(), "must not leave an orphan 0-byte file");

  // 3. with_truncate(true) with capacity == None must reject without wiping existing file.
  let existing = dir.path().join("existing_no_wipe.bin");
  fs::write(&existing, b"KEEP-ME-INTACT").unwrap();
  // SAFETY: Rejected pre-open before opening with truncate.
  let err = unsafe {
    Options::new()
      .with_truncate(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<unsync::Arena, _>(&existing)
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
      Options::new()
        .with_truncate(true)
        .with_capacity(4096)
        .with_offset(4096)
        .with_read(true)
        .with_write(true)
        .map_mut::<unsync::Arena, _>(&trunc_ok)
    }
    .unwrap();
    assert_eq!(arena.capacity(), 4096);
    assert_eq!(arena.version(), 1);
    arena.flush().unwrap();
  }
  assert_eq!(fs::metadata(&trunc_ok).unwrap().len(), 8192);

  // 5. Non-unified map_anon with lock_meta = true succeeds without locking data mmap.
  let anon = Options::new()
    .with_capacity(4096)
    .with_unify(false)
    .with_lock_meta(true)
    .map_anon::<unsync::Arena>()
    .unwrap();
  assert!(!anon.unify());
  drop(anon);

  // 6. reserved = 4088 crosses page 0/1 boundary: preamble [4088..4096), HeaderV1 [4096..4144).
  let page_cross = dir.path().join("page_cross_4088.bin");
  {
    // SAFETY: Private temporary file.
    let arena = unsafe {
      Options::new()
        .with_reserved(4088)
        .with_capacity(8192)
        .with_lock_meta(true)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<unsync::Arena, _>(&page_cross)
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
    Options::new()
      .with_reserved(4088)
      .with_read(true)
      .map::<unsync::Arena, _>(&page_cross)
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
    Options::new()
      .with_read(true)
      .with_write(true)
      .map_mut::<unsync::Arena, _>(&cap_path)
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
fn map_copy_rejects_truncate_without_unmapping_or_mutating_file() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("cow_truncate.bin");

  let payload_off = {
    // SAFETY: Private temporary file with exclusive writer.
    let arena = unsafe {
      Options::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<unsync::Arena, _>(&path)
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
      Options::new()
        .with_freelist(Freelist::Optimistic)
        .with_read(true)
        .map_copy::<unsync::Arena, _>(&path)
    }
    .unwrap();
    let mut vb = cow.alloc_uninit(16).unwrap();
    vb.put_slice(b"PRIVATE-COW-DATA").unwrap();
    let priv_span = vb.commit();
    let alloc_before = cow.allocated();

    assert!(cow.try_truncate(8192).is_err());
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
      Options::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_read(true)
        .with_write(true)
        .with_truncate(true)
        .map_copy::<unsync::Arena, _>(&path)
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

#[test]
fn map_mut_truncate_error_preserves_mapping_and_growth_persists() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("mut_truncate.bin");

  let off = {
    // SAFETY: Private temporary file with exclusive writer.
    let mut arena = unsafe {
      Options::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<unsync::Arena, _>(&path)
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
    Options::new()
      .with_read(true)
      .map::<unsync::Arena, _>(&path)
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
      Options::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Optimistic)
        .with_minimum_segment_size(16)
        .with_create(true)
        .with_truncate(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<unsync::Arena, _>(&path)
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
      Options::new()
        .with_read(true)
        .with_recovery_mode(RecoveryMode::Strict)
        .map::<unsync::Arena, _>(&path)
    }
    .unwrap();
    assert_eq!(ro.stats().format_version(), FormatVersion::V1);
  }

  // `with_create(true).with_truncate(true)` on an existing path resets cleanly (`sync::Arena`).
  #[cfg(target_has_atomic = "64")]
  {
    // SAFETY: Previous reader dropped; exclusive writer on private temp file.
    let arena = unsafe {
      Options::new()
        .with_capacity(4096)
        .with_freelist(Freelist::Pessimistic)
        .with_minimum_segment_size(16)
        .with_create(true)
        .with_truncate(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<sync::Arena, _>(&path)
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
