#[cfg(all(not(all(loom, test)), feature = "std"))]
use super::*;

#[cfg(all(not(all(loom, test)), feature = "std"))]
use crate::segment::tests::{everywhere, run};

#[cfg(all(not(all(loom, test)), feature = "std"))]
const OPTIONS: SegmentOptions = SegmentOptions::new()
  .with_capacity(1024)
  .with_freelist(Freelist::Pessimistic);

#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_pessimistic_concurrent_create_segments_vec() {
  everywhere(|place| {
    let options = place.options().with_freelist(Freelist::Pessimistic);
    allocate_slow_path_concurrent_create_segments(options.alloc_in(place).unwrap());
  });
}

#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_pessimistic_concurrent_create_segments_vec_unify() {
  run(|| {
    allocate_slow_path_concurrent_create_segments(OPTIONS.with_unify(true).alloc().unwrap());
  });
}

#[test]
#[cfg_attr(miri, ignore)]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_create_segments_mmap() {
  run(|| unsafe {
    let dir = tempfile::tempdir().unwrap();
    let p = dir
      .path()
      .join("test_allocate_slow_path_pessimistic_concurrent_create_segments_mmap");
    let arena = OPTIONS
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut(p)
      .unwrap();
    allocate_slow_path_concurrent_create_segments(arena);
  });
}

#[test]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_create_segments_mmap_anon() {
  run(|| {
    allocate_slow_path_concurrent_create_segments(OPTIONS.map_anon().unwrap());
  });
}

#[test]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_create_segments_mmap_anon_unify() {
  run(|| {
    allocate_slow_path_concurrent_create_segments(OPTIONS.with_unify(true).map_anon().unwrap());
  });
}

#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_pessimistic_concurrent_acquire_from_segment_vec() {
  everywhere(|place| {
    let options = place.options().with_freelist(Freelist::Pessimistic);
    allocate_slow_path_concurrent_acquire_from_segment(options.alloc_in(place).unwrap());
  });
}

#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_pessimistic_concurrent_acquire_from_segment_vec_unify() {
  run(|| {
    allocate_slow_path_concurrent_acquire_from_segment(OPTIONS.with_unify(true).alloc().unwrap());
  });
}

#[test]
#[cfg_attr(miri, ignore)]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_acquire_from_segment_mmap() {
  run(|| unsafe {
    let dir = tempfile::tempdir().unwrap();
    let p = dir
      .path()
      .join("test_allocate_slow_path_pessimistic_concurrent_acquire_from_segment_mmap");
    let arena = OPTIONS
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut(p)
      .unwrap();
    allocate_slow_path_concurrent_acquire_from_segment(arena);
  });
}

#[test]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_acquire_from_segment_mmap_anon() {
  run(|| {
    allocate_slow_path_concurrent_acquire_from_segment(OPTIONS.map_anon().unwrap());
  });
}

#[test]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_acquire_from_segment_mmap_anon_unify() {
  run(|| {
    allocate_slow_path_concurrent_acquire_from_segment(
      OPTIONS.with_unify(true).map_anon().unwrap(),
    );
  });
}

#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_pessimistic_concurrent_create_segment_and_acquire_from_segment_vec() {
  everywhere(|place| {
    let options = place.options().with_freelist(Freelist::Pessimistic);
    allocate_slow_path_concurrent_create_segment_and_acquire_from_segment(
      options.alloc_in(place).unwrap(),
    );
  });
}

#[test]
#[cfg(all(not(all(loom, test)), feature = "std"))]
fn allocate_slow_path_pessimistic_concurrent_create_segment_and_acquire_from_segment_vec_unify() {
  run(|| {
    allocate_slow_path_concurrent_create_segment_and_acquire_from_segment(
      OPTIONS.with_unify(true).alloc().unwrap(),
    );
  });
}

#[test]
#[cfg_attr(miri, ignore)]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_create_segment_and_acquire_from_segment_mmap() {
  run(|| unsafe {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path().join(
      "test_allocate_slow_path_pessimistic_concurrent_create_segment_and_acquire_from_segment_mmap",
    );
    let arena = OPTIONS
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut(p)
      .unwrap();
    allocate_slow_path_concurrent_create_segment_and_acquire_from_segment(arena);
  });
}

#[test]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_create_segment_and_acquire_from_segment_mmap_anon() {
  run(|| {
    allocate_slow_path_concurrent_create_segment_and_acquire_from_segment(
      OPTIONS.map_anon().unwrap(),
    );
  });
}

#[test]
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn allocate_slow_path_pessimistic_concurrent_create_segment_and_acquire_from_segment_mmap_anon_unify()
 {
  run(|| {
    allocate_slow_path_concurrent_create_segment_and_acquire_from_segment(
      OPTIONS.with_unify(true).map_anon().unwrap(),
    );
  });
}
