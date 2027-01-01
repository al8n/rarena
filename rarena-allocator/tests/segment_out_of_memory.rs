#![cfg(all(feature = "segment", any(feature = "std", feature = "alloc")))]

//! Arenas that there is no memory for.

use std::{
  alloc::{GlobalAlloc, Layout, System},
  cell::Cell,
  fmt::Debug,
  ptr,
};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{AnySegment, Error, FormatVersion, LocalSegment, SegmentOptions};

const KIB: u32 = 1 << 10;
const MIB: u32 = 1 << 20;

thread_local! {
  /// The largest block that the global allocator has for this thread.
  static LARGEST: Cell<usize> = const { Cell::new(usize::MAX) };
}

struct Scarce;

impl Scarce {
  fn has(layout: Layout) -> bool {
    layout.size() <= LARGEST.try_with(Cell::get).unwrap_or(usize::MAX)
  }
}

// SAFETY: Every block comes from `System` and goes back to it with the same layout.
unsafe impl GlobalAlloc for Scarce {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    if !Self::has(layout) {
      return ptr::null_mut();
    }
    // SAFETY: The caller keeps the contract of `alloc`.
    unsafe { System.alloc(layout) }
  }

  unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
    if !Self::has(layout) {
      return ptr::null_mut();
    }
    // SAFETY: The caller keeps the contract of `alloc_zeroed`.
    unsafe { System.alloc_zeroed(layout) }
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    // SAFETY: `ptr` came from `System` with `layout`.
    unsafe { System.dealloc(ptr, layout) }
  }
}

#[global_allocator]
static GLOBAL: Scarce = Scarce;

/// Runs `f` while this thread gets no block above 64 KiB.
fn with_little_memory<R>(f: impl FnOnce() -> R) -> R {
  LARGEST.set(64 * KIB as usize);
  let result = f();
  LARGEST.set(usize::MAX);
  result
}

fn no_memory_is_an_error<A: AnySegment + Debug>() {
  for version in [FormatVersion::V0, FormatVersion::V1] {
    for unify in [false, true] {
      for zeroed in [false, true] {
        let options = SegmentOptions::new()
          .with_format_version(version)
          .with_unify(unify)
          .with_zeroed(zeroed)
          .with_capacity(MIB);
        let refused = with_little_memory(|| options.alloc::<A>());
        assert_eq!(refused.unwrap_err(), Error::OutOfMemory { requested: MIB });
        assert_eq!(options.alloc::<A>().unwrap().capacity(), MIB as usize);
      }
    }
  }
}

fn an_alignment_beyond_every_address_is_an_error<A: AnySegment + Debug>() {
  let options = SegmentOptions::new()
    .with_capacity(KIB)
    .with_maximum_alignment(1 << (usize::BITS - 1));
  assert_eq!(
    options.alloc::<A>().unwrap_err(),
    Error::OutOfMemory { requested: KIB }
  );
}

fn a_capacity_of_zero_is_an_error<A: AnySegment + Debug>() {
  for unify in [false, true] {
    let unset = SegmentOptions::new().with_unify(unify);
    for options in [unset, unset.with_capacity(0)] {
      assert!(matches!(
        options.alloc::<A>().unwrap_err(),
        Error::InsufficientSpace { available: 0, .. }
      ));
      #[cfg(all(
        feature = "memmap",
        feature = "std",
        not(target_family = "wasm"),
        not(miri)
      ))]
      assert_eq!(
        options.map_anon::<A>().unwrap_err().kind(),
        std::io::ErrorKind::InvalidInput
      );
    }
  }
}

#[test]
fn no_memory_is_an_error_unsync() {
  no_memory_is_an_error::<LocalSegment<'static>>();
}

#[cfg(target_has_atomic = "64")]
#[test]
fn no_memory_is_an_error_sync() {
  no_memory_is_an_error::<Segment<'static>>();
}

#[test]
fn an_alignment_beyond_every_address_is_an_error_unsync() {
  an_alignment_beyond_every_address_is_an_error::<LocalSegment<'static>>();
}

#[cfg(target_has_atomic = "64")]
#[test]
fn an_alignment_beyond_every_address_is_an_error_sync() {
  an_alignment_beyond_every_address_is_an_error::<Segment<'static>>();
}

#[test]
fn a_capacity_of_zero_is_an_error_unsync() {
  a_capacity_of_zero_is_an_error::<LocalSegment<'static>>();
}

#[cfg(target_has_atomic = "64")]
#[test]
fn a_capacity_of_zero_is_an_error_sync() {
  a_capacity_of_zero_is_an_error::<Segment<'static>>();
}

#[test]
fn a_refused_growth_leaves_the_arena_as_it_was() {
  const TEXT: &[u8] = b"written before the growth";

  for unify in [false, true] {
    for zeroed in [false, true] {
      let mut arena = SegmentOptions::new()
        .with_capacity(4 * KIB)
        .with_unify(unify)
        .with_zeroed(zeroed)
        .alloc::<LocalSegment<'static>>()
        .unwrap();
      let mut span = arena.alloc_uninit(TEXT.len() as u32).unwrap();
      span.put_slice(TEXT).unwrap();
      let offset = span.commit().offset() as usize;

      let refused = with_little_memory(|| arena.try_truncate(MIB as usize));
      assert_eq!(refused, Err(Error::OutOfMemory { requested: MIB }));
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      {
        let refused = with_little_memory(|| arena.truncate(MIB as usize));
        assert_eq!(refused.unwrap_err().kind(), std::io::ErrorKind::OutOfMemory);
      }
      assert_eq!(arena.capacity(), 4 * KIB as usize);
      // SAFETY: `TEXT` was written there, and nobody writes to it.
      assert_eq!(unsafe { arena.get_bytes(offset, TEXT.len()) }, TEXT);

      arena.try_truncate(MIB as usize).unwrap();
      assert_eq!(arena.capacity(), MIB as usize);
      // SAFETY: As above.
      assert_eq!(unsafe { arena.get_bytes(offset, TEXT.len()) }, TEXT);
    }
  }
}
