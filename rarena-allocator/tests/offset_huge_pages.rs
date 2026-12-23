#![cfg(all(
  feature = "offset",
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri)
))]

//! Anonymous maps over huge pages.

use std::{fmt::Debug, io::ErrorKind};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::offset::sync;
use rarena_allocator::offset::{Allocator, Options, unsync};

const MIB: u32 = 1 << 20;

fn an_impossible_page_is_refused<A: Allocator + Debug>() {
  let options = Options::new().with_capacity(4 * MIB);
  // 85 has the six low bits of 21, and 0 stands for a size that only the system knows.
  for bits in [0, 1, 8, 11, 32, 63, 64, 85, u8::MAX] {
    let err = options.with_huge(Some(bits)).map_anon::<A>().unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
    assert!(err.to_string().contains(&format!("2^{bits} ")), "{err}");
  }
}

/// Such a capacity does not fit into 32 bits once it is rounded up to whole pages.
#[cfg(target_os = "linux")]
fn a_capacity_without_whole_pages_is_refused<A: Allocator + Debug>() {
  for bits in [12, 21, 30, 31] {
    let err = Options::new()
      .with_capacity(u32::MAX)
      .with_huge(Some(bits))
      .map_anon::<A>()
      .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
  }
}

#[test]
fn an_impossible_page_is_refused_unsync() {
  an_impossible_page_is_refused::<unsync::Arena>();
}

#[cfg(target_has_atomic = "64")]
#[test]
fn an_impossible_page_is_refused_sync() {
  an_impossible_page_is_refused::<sync::Arena>();
}

#[cfg(target_os = "linux")]
#[test]
fn a_capacity_without_whole_pages_is_refused_unsync() {
  a_capacity_without_whole_pages_is_refused::<unsync::Arena>();
}

#[cfg(all(target_os = "linux", target_has_atomic = "64"))]
#[test]
fn a_capacity_without_whole_pages_is_refused_sync() {
  a_capacity_without_whole_pages_is_refused::<sync::Arena>();
}

/// These tests need pages that are set aside, so they run only when they are asked for. They fail if
/// the pages are not there:
///
/// ```text
/// sudo sysctl vm.nr_hugepages=16
/// cargo test --all-features --test offset_huge_pages -- --ignored --test-threads=1
/// ```
#[cfg(target_os = "linux")]
mod set_aside {
  use super::*;

  /// The pages of 2 MiB that the system has set aside.
  #[derive(Debug, Clone, Copy, PartialEq, Eq)]
  struct Pool {
    /// Pages that no map has touched.
    free: u64,
    /// Those of the free pages that are promised to a map.
    reserved: u64,
  }

  impl Pool {
    fn now() -> Self {
      let read = |name: &str| -> u64 {
        let path = format!("/sys/kernel/mm/hugepages/hugepages-2048kB/{name}");
        let text = std::fs::read_to_string(&path).unwrap_or_else(|err| panic!("{path}: {err}"));
        text.trim().parse().unwrap()
      };
      Self {
        free: read("free_hugepages"),
        reserved: read("resv_hugepages"),
      }
    }

    /// The pool, if there is room in it for the maps of one test.
    fn with_room() -> Self {
      let pool = Self::now();
      assert!(
        pool.free >= pool.reserved + 5,
        "too few huge pages are set aside, run `sysctl vm.nr_hugepages=16`: {pool:?}"
      );
      pool
    }
  }

  fn options(capacity: u32) -> Options {
    Options::new().with_capacity(capacity).with_huge(Some(21))
  }

  fn a_dropped_map_gives_its_pages_back<A: Allocator + Debug>() {
    for unify in [false, true] {
      for capacity in [5 * MIB + 1, 6 * MIB, 1] {
        let before = Pool::with_room();
        let arena = options(capacity).with_unify(unify).map_anon::<A>().unwrap();
        assert_ne!(Pool::now(), before);

        let whole = arena.capacity();
        let rest = arena.remaining();
        let mut span = arena.alloc_uninit_aligned(rest as u32, 1).unwrap();
        span.fill_zero(rest).unwrap();
        drop(span);
        drop(arena);
        assert_eq!(Pool::now(), before, "{capacity} bytes were mapped");
        assert_eq!(whole, (capacity as usize).next_multiple_of(2 << 20));
      }
    }
  }

  fn a_refused_map_takes_no_page<A: Allocator + Debug>() {
    let before = Pool::with_room();
    let err = Options::new()
      .with_huge(Some(21))
      .map_anon::<A>()
      .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
    assert_eq!(Pool::now(), before);
  }

  #[test]
  #[ignore = "needs huge pages that are set aside"]
  fn a_dropped_map_gives_its_pages_back_unsync() {
    a_dropped_map_gives_its_pages_back::<unsync::Arena>();
  }

  #[cfg(target_has_atomic = "64")]
  #[test]
  #[ignore = "needs huge pages that are set aside"]
  fn a_dropped_map_gives_its_pages_back_sync() {
    a_dropped_map_gives_its_pages_back::<sync::Arena>();
  }

  #[test]
  #[ignore = "needs huge pages that are set aside"]
  fn a_grown_map_gives_its_pages_back() {
    let before = Pool::with_room();
    let mut arena = options(2 * MIB).map_anon::<unsync::Arena>().unwrap();
    arena.truncate(3 * MIB as usize).unwrap();
    let grown = arena.capacity();
    arena.truncate(MIB as usize).unwrap();
    let shrunk = arena.capacity();
    drop(arena);
    assert_eq!(Pool::now(), before);
    assert_eq!((grown, shrunk), (4 << 20, 2 << 20));
  }

  #[test]
  #[ignore = "needs huge pages that are set aside"]
  fn a_refused_map_takes_no_page_unsync() {
    a_refused_map_takes_no_page::<unsync::Arena>();
  }

  #[cfg(target_has_atomic = "64")]
  #[test]
  #[ignore = "needs huge pages that are set aside"]
  fn a_refused_map_takes_no_page_sync() {
    a_refused_map_takes_no_page::<sync::Arena>();
  }
}
