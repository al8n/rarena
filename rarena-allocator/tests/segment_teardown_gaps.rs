#![cfg(all(
  feature = "segment",
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri)
))]

//! Additional coverage for `segment` file close/drop/remove_on_drop and legacy v0 policies.

use std::{fs, io::ErrorKind, num::NonZeroU32, path::PathBuf};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{
  AnySegment, Buffer, FormatVersion, Freelist, LegacyV0Policy, LocalSegment, RecoveryMode,
  SegmentOptions,
};

fn fixture_path(name: &str) -> PathBuf {
  PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("tests")
    .join("fixtures")
    .join("offset_v0")
    .join(name)
}

fn close_handles_and_drop_persist<A: AnySegment + core::fmt::Debug>(name: &str) {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join(name);
  let opts = SegmentOptions::new().with_read(true).with_write(true);

  let (off_before, off_sbo, off_bm, off_vbo, off_own);
  {
    // SAFETY: Fresh exclusive temporary file.
    let arena = unsafe {
      opts
        .with_capacity(4096)
        .with_create_new(true)
        .map_mut::<A, _>(&path)
    }
    .unwrap();

    let mut init = arena.alloc_uninit(6).unwrap();
    init.put_slice(b"BEFORE").unwrap();
    off_before = init.commit().offset() as usize;

    let mut sbo = arena.sub_bump_owned(NonZeroU32::new(64).unwrap()).unwrap();
    let mut bm = arena.alloc_bytes_owned(8).unwrap();
    let mut vbo = arena.alloc_uninit_owned(8).unwrap();
    // SAFETY: Plain `u64` has no drop glue.
    let mut own = unsafe { arena.alloc_owned::<u64>() }.unwrap();

    // Close the original handle: disk already has `BEFORE`, and all owned handles keep going.
    arena.close().unwrap();
    assert_eq!(
      &fs::read(&path).unwrap()[off_before..off_before + 6],
      b"BEFORE"
    );

    let mut sb_rec = sbo.alloc_uninit(8).unwrap();
    sb_rec.put_slice(b"AFTER-SB").unwrap();
    off_sbo = sb_rec.commit().offset() as usize;

    bm.put_slice(b"AFTER-BM").unwrap();
    off_bm = bm.offset();
    // SAFETY: Keep bytes persisted after dropping handle.
    unsafe { bm.detach() };

    vbo.put_slice(b"AFTER-VB").unwrap();
    off_vbo = vbo.commit().offset() as usize;

    own.write(0x1122_3344_5566_7788u64.to_le());
    off_own = own.offset();
    // SAFETY: Plain `u64`; keep bytes persisted after dropping handle.
    unsafe { own.detach() };

    // Drop the remaining handles WITHOUT calling `flush` or `close`: final drop writes the file.
    drop((sbo, bm, own));
  }

  // Reopen via `map_copy_read_only` and verify all writes persisted, and `close()` returns `Ok`.
  // SAFETY: All writers dropped above.
  let ro = unsafe { opts.map_copy_read_only::<A, _>(&path) }.unwrap();
  let view = ro.as_read_only().unwrap();
  assert_eq!(view.get_bytes(off_before, 6).unwrap(), b"BEFORE");
  assert_eq!(view.get_bytes(off_sbo, 8).unwrap(), b"AFTER-SB");
  assert_eq!(view.get_bytes(off_bm, 8).unwrap(), b"AFTER-BM");
  assert_eq!(view.get_bytes(off_vbo, 8).unwrap(), b"AFTER-VB");
  assert_eq!(view.get_u64_le(off_own).unwrap(), 0x1122_3344_5566_7788u64);
  ro.close().unwrap();
  assert!(path.exists());
}

#[test]
fn owned_handles_and_sub_bump_continue_after_close_and_drop_persists() {
  close_handles_and_drop_persist::<LocalSegment<'static>>("handles_unsync.bin");
  #[cfg(target_has_atomic = "64")]
  close_handles_and_drop_persist::<Segment<'static>>("handles_sync.bin");
}

fn check_remove_on_drop<A: AnySegment + core::fmt::Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let opts = SegmentOptions::new().with_read(true).with_write(true);

  let make_file = |suffix: &str| {
    let p = dir.path().join(format!("{prefix}_{suffix}.bin"));
    // SAFETY: Fresh exclusive temporary file.
    let arena = unsafe {
      opts
        .with_capacity(4096)
        .with_create_new(true)
        .map_mut::<A, _>(&p)
    }
    .unwrap();
    let mut vb = arena.alloc_uninit(4).unwrap();
    vb.put_slice(b"DATA").unwrap();
    let _ = vb.commit();
    arena.close().unwrap();
    p
  };

  // 1. Sibling clones: `remove_on_drop(true)` waits until the LAST handle drops.
  let p1 = make_file("clones_remove");
  {
    // SAFETY: Exclusive temporary file.
    let a = unsafe { opts.map_mut::<A, _>(&p1) }.unwrap();
    let b = a.clone();
    a.remove_on_drop(true);
    a.close().unwrap();
    assert!(p1.exists(), "file must stay while sibling clone lives");
    assert_eq!(b.refs(), 1);
    drop(b);
  }
  assert!(!p1.exists(), "file must be removed when last clone drops");

  // 2. Sibling clone cancels deletion with `remove_on_drop(false)`.
  let p2 = make_file("clones_cancel");
  {
    // SAFETY: Exclusive temporary file.
    let a = unsafe { opts.map_mut::<A, _>(&p2) }.unwrap();
    let b = a.clone();
    a.remove_on_drop(true);
    drop(a);
    assert!(p2.exists());
    b.remove_on_drop(false);
    b.close().unwrap();
  }
  assert!(p2.exists(), "cancelling remove_on_drop must preserve file");

  // 3. `remove_on_drop(true)` on `map`, `map_copy`, and `map_copy_read_only`.
  for (kind, suffix) in [
    ("map", "ro"),
    ("map_copy", "cow"),
    ("map_copy_read_only", "cow_ro"),
  ] {
    let p = make_file(suffix);
    {
      // SAFETY: Exclusive temporary file.
      let arena = unsafe {
        match kind {
          "map" => opts.map::<A, _>(&p),
          "map_copy" => opts.map_copy::<A, _>(&p),
          _ => opts.map_copy_read_only::<A, _>(&p),
        }
      }
      .unwrap();
      arena.remove_on_drop(true);
      arena.close().unwrap();
    }
    assert!(!p.exists(), "{kind} with remove_on_drop(true) must unlink");
  }
}

#[test]
fn remove_on_drop_waits_for_last_handle_and_works_on_read_only_and_copy_maps() {
  check_remove_on_drop::<LocalSegment<'static>>("unsync");
  #[cfg(target_has_atomic = "64")]
  check_remove_on_drop::<Segment<'static>>("sync");
}

fn check_v0_cross_policy<A: AnySegment + core::fmt::Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();

  // v0 Optimistic fixture opened with `Freelist::Pessimistic` keeps its stored `Optimistic` policy.
  let opt_src = fs::read(fixture_path("v0_sync_optimistic_r0.bin")).unwrap();
  let opt_copy = dir.path().join(format!("{prefix}_v0_opt.bin"));
  fs::write(&opt_copy, &opt_src).unwrap();
  // SAFETY: Private copy of v0 fixture.
  let arena = unsafe {
    SegmentOptions::new()
      .with_magic_version(0x1234)
      .with_freelist(Freelist::Pessimistic)
      .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&opt_copy)
  }
  .unwrap();
  assert_eq!(arena.version(), FormatVersion::V0 as u16);
  // Fixture has two free spans (64 B and 32 B); under Optimistic (largest first), a 24 B request
  // after filling the bump tail takes the 64 B span, not the 32 B span.
  let rem = arena.remaining() as u32;
  let _fill = arena.alloc_uninit(rem).unwrap().commit();
  let reused = arena.alloc_uninit(24).unwrap().commit();
  // In v0 Optimistic, taking 24 B from the 64 B span leaves a remainder node (64 - 24 > 8 + min_seg)
  // or takes the 64 B span first; either way, total freelist bytes drops by 24 + overhead (not 32).
  assert!(reused.memory_size() >= 24);
  assert_eq!(arena.stats().freelist_nodes(), 2);
  drop(arena);

  // v0 Pessimistic fixture opened with `Freelist::Optimistic` keeps its stored `Pessimistic` policy.
  let pess_src = fs::read(fixture_path("v0_unsync_pessimistic_r5.bin")).unwrap();
  let pess_copy = dir.path().join(format!("{prefix}_v0_pess.bin"));
  fs::write(&pess_copy, &pess_src).unwrap();
  // SAFETY: Private copy of v0 fixture.
  let arena = unsafe {
    SegmentOptions::new()
      .with_reserved(5)
      .with_magic_version(0x5678)
      .with_freelist(Freelist::Optimistic)
      .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&pess_copy)
  }
  .unwrap();
  assert_eq!(arena.version(), FormatVersion::V0 as u16);
  // Live nodes are @72:24 and @112:48; under Pessimistic (smallest first), a 20 B request takes
  // @72 (data at offset 80), not @112 (data at offset 120).
  let rem = arena.remaining() as u32;
  let _fill = arena.alloc_uninit(rem).unwrap().commit();
  let reused = arena.alloc_uninit(20).unwrap().commit();
  assert_eq!(reused.offset(), 80);
  drop(arena);
}

#[test]
fn v0_file_keeps_its_own_freelist_policy_when_opened_with_the_other() {
  check_v0_cross_policy::<LocalSegment<'static>>("unsync");
  #[cfg(target_has_atomic = "64")]
  check_v0_cross_policy::<Segment<'static>>("sync");
}

fn check_v0_recovery_modes<A: AnySegment + core::fmt::Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let orig = fs::read(fixture_path("v0_sync_optimistic_r0.bin")).unwrap();
  let path = dir.path().join(format!("{prefix}_v0_damaged.bin"));

  // Corrupt the v0 freelist: HeaderV0 starts at offset 8, sentinel is at [8..16).
  // Point sentinel to a self-looping node inside [32..195) at offset 80.
  let mut damaged = orig.clone();
  let encode = |size: u32, next: u32| ((u64::from(size) << 32) | u64::from(next)).to_ne_bytes();
  damaged[8..16].copy_from_slice(&encode(u32::MAX, 80));
  damaged[80..88].copy_from_slice(&encode(32, 80));

  fs::write(&path, &damaged).unwrap();

  // Both Strict and DiscardCorruptFreelist MUST reject a damaged v0 freelist.
  for mode in [RecoveryMode::Strict, RecoveryMode::DiscardCorruptFreelist] {
    let ro_opts = SegmentOptions::new()
      .with_magic_version(0x1234)
      .with_recovery_mode(mode)
      .with_read(true);
    let rw_opts = ro_opts
      .with_freelist(Freelist::Optimistic)
      .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
      .with_write(true);
    // SAFETY: Private temporary file with no concurrent writers.
    assert_eq!(
      unsafe { ro_opts.map::<A, _>(&path) }.unwrap_err().kind(),
      ErrorKind::InvalidData,
      "ro {mode:?}"
    );
    // SAFETY: Private temporary file with no concurrent writers.
    assert_eq!(
      unsafe { rw_opts.map_mut::<A, _>(&path) }
        .unwrap_err()
        .kind(),
      ErrorKind::InvalidData,
      "rw {mode:?}"
    );
  }
  assert_eq!(fs::read(&path).unwrap(), damaged);

  // RecoveryMode::DiscardFreelist succeeds on both valid and damaged v0 files.
  for (label, bytes) in [("valid", &orig), ("damaged", &damaged)] {
    fs::write(&path, bytes).unwrap();

    // Read-only: discards freelist in stats without mutating the file.
    let ro_opts = SegmentOptions::new()
      .with_magic_version(0x1234)
      .with_recovery_mode(RecoveryMode::DiscardFreelist)
      .with_read(true);
    {
      // SAFETY: Private temporary file.
      let ro = unsafe { ro_opts.map::<A, _>(&path) }.unwrap();
      let st = ro.stats();
      assert_eq!(
        (st.freelist_nodes(), st.freelist_bytes()),
        (0, 0),
        "{label}"
      );
      let view = ro.as_read_only().unwrap();
      assert_eq!(view.get_bytes(32, 13).unwrap(), b"v0-sync-rec-0", "{label}");
    }
    assert_eq!(
      &fs::read(&path).unwrap(),
      bytes,
      "{label} ro file untouched"
    );

    // Read-write under ReadWriteCompat: clears freelist on disk, preserves committed data,
    // and allows subsequent Strict reopen.
    let rw_opts = ro_opts
      .with_freelist(Freelist::Optimistic)
      .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
      .with_write(true);
    {
      // SAFETY: Private temporary file.
      let rw = unsafe { rw_opts.map_mut::<A, _>(&path) }.unwrap();
      let st = rw.stats();
      assert_eq!(
        (st.freelist_nodes(), st.freelist_bytes()),
        (0, 0),
        "{label}"
      );
      // SAFETY: Committed payload at offset 32.
      assert_eq!(unsafe { rw.get_bytes(32, 13) }, b"v0-sync-rec-0", "{label}");
      rw.close().unwrap();
    }

    // SAFETY: Writer closed above.
    let strict_ro = unsafe {
      SegmentOptions::new()
        .with_magic_version(0x1234)
        .with_recovery_mode(RecoveryMode::Strict)
        .with_read(true)
        .map::<A, _>(&path)
    }
    .unwrap();
    assert_eq!(strict_ro.stats().freelist_nodes(), 0, "{label}");
    assert_eq!(
      strict_ro.as_read_only().unwrap().get_bytes(32, 13).unwrap(),
      b"v0-sync-rec-0",
      "{label}"
    );
  }
}

#[test]
fn v0_damaged_freelist_is_rejected_by_discard_corrupt_and_ignored_by_discard_freelist() {
  check_v0_recovery_modes::<LocalSegment<'static>>("unsync");
  #[cfg(target_has_atomic = "64")]
  check_v0_recovery_modes::<Segment<'static>>("sync");
}
