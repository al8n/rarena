//! Writing a file-backed `Segment`, closing it cleanly, and reopening it.
//!
//! Run with:
//! `cargo run -p rarena --features segment,memmap --example file_reopen`

use std::{env, fs, io};

use rarena::{Segment, SegmentOptions, segment::AnySegment};

fn main() -> io::Result<()> {
  let path = env::temp_dir().join(format!(
    "rarena-example-file-reopen-{}.bin",
    std::process::id()
  ));
  let _ = fs::remove_file(&path);

  let first_msg = b"hello world";
  let second_msg = b"persisted across reopen";

  let (first_off, second_off) = {
    // SAFETY: This example owns the freshly created temporary file exclusively.
    let segment = unsafe {
      SegmentOptions::new()
        .with_capacity(64 * 1024)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<Segment<'static>, _>(&path)?
    };

    let mut first = segment
      .alloc_uninit(first_msg.len() as u32)
      .expect("reserve space for first record");
    first.put_slice(first_msg).expect("write first record");
    let first_off = first.commit().offset() as usize;

    let mut second = segment
      .alloc_uninit(second_msg.len() as u32)
      .expect("reserve space for second record");
    second.put_slice(second_msg).expect("write second record");
    let second_off = second.commit().offset() as usize;

    // `close` flushes all data and header metadata to disk and returns any I/O error.
    segment.close()?;
    (first_off, second_off)
  };

  // Reopen the file read-only and read records through a safe `ReadOnlyView`.
  {
    // SAFETY: No other process modifies this temporary file while it is mapped.
    let reopened = unsafe {
      SegmentOptions::new()
        .with_read(true)
        .map::<Segment<'static>, _>(&path)?
    };

    let view = reopened
      .as_read_only()
      .expect("read-only mapping produces a ReadOnlyView");
    let first = view
      .get_bytes(first_off, first_msg.len())
      .expect("read first record");
    let second = view
      .get_bytes(second_off, second_msg.len())
      .expect("read second record");

    assert_eq!(first, first_msg);
    assert_eq!(second, second_msg);

    println!(
      "reopened {}: first={:?} (@{first_off}), second={:?} (@{second_off})",
      path.display(),
      core::str::from_utf8(first).expect("valid utf-8"),
      core::str::from_utf8(second).expect("valid utf-8"),
    );
  }

  fs::remove_file(&path)?;
  Ok(())
}
