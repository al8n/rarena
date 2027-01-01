#![cfg(all(
  feature = "segment",
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri)
))]

//! The pages of an arena: huge ones, and those that are in RAM beforehand.

use std::{fmt::Debug, io::ErrorKind, path::Path};

use rarena_allocator::segment::{
  AnySegment, Error, HugePageFallback, HugePagePolicy, LocalSegment, PreFault, SegmentOptions,
};

const KIB: u32 = 1 << 10;
const MIB: u32 = 1 << 20;

/// Runs each function as a test for both arenas.
macro_rules! test_both {
  ($($(#[$attr:meta])* $name:ident),+ $(,)?) => {
    mod unsync_arena {
      $(
        #[test]
        $(#[$attr])*
        fn $name() {
          super::$name::<rarena_allocator::segment::LocalSegment<'static>>();
        }
      )+
    }

    #[cfg(target_has_atomic = "64")]
    mod sync_arena {
      $(
        #[test]
        $(#[$attr])*
        fn $name() {
          super::$name::<rarena_allocator::segment::Segment<'static>>();
        }
      )+
    }
  };
}

test_both!(
  an_impossible_page_is_refused,
  the_fallback_decides_without_huge_pages,
  a_transparent_arena_begins_at_a_huge_page,
  an_arena_works_with_its_pages_in_ram,
  a_lock_holds_or_is_an_error,
);

/// Writes to every byte that is left, and reads them back.
fn fill<A: AnySegment + Debug>(arena: &A) {
  let bytes = vec![0xA5; arena.remaining()];
  let mut span = arena.alloc_uninit_aligned(bytes.len() as u32, 1).unwrap();
  span.put_slice(&bytes).unwrap();
  let offset = span.commit().offset() as usize;
  // SAFETY: The bytes were written above, and nobody writes to them.
  assert!(unsafe { arena.get_bytes(offset, bytes.len()) } == bytes);
}

/// Whether a transparent huge page has 2 MiB here. It has on Linux with ordinary pages of 4 KiB.
fn has_pages_of_2_mib() -> bool {
  std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/hpage_pmd_size")
    .is_ok_and(|size| size.trim() == "2097152")
}

/// Creates an arena in a new file.
fn create<A: AnySegment>(options: SegmentOptions, path: &Path) -> std::io::Result<A> {
  let options = options
    .with_create_new(true)
    .with_read(true)
    .with_write(true);
  // SAFETY: Nobody else knows the file.
  unsafe { options.map_mut::<A, _>(path) }
}

fn an_impossible_page_is_refused<A: AnySegment + Debug>() {
  // 85 has the six low bits of 21, which is all that the system would see.
  for shift in [0, 1, 8, 11, 32, 63, 64, 85, u8::MAX] {
    for fallback in [HugePageFallback::Regular, HugePageFallback::Error] {
      let err = SegmentOptions::new()
        .with_capacity(4 * MIB)
        .with_huge_pages(HugePagePolicy::ExplicitShift(shift))
        .with_huge_page_fallback(fallback)
        .map_anon::<A>()
        .unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidInput);
      assert!(err.to_string().contains(&format!("2^{shift} ")), "{err}");
    }
  }
}

fn the_fallback_decides_without_huge_pages<A: AnySegment + Debug>() {
  // No system has pages of 128 MiB.
  let regular = SegmentOptions::new()
    .with_capacity(4 * MIB)
    .with_huge_pages(HugePagePolicy::ExplicitShift(27));
  let dir = tempfile::tempdir().unwrap();
  for arena in [
    regular.alloc::<A>().unwrap(),
    regular.map_anon::<A>().unwrap(),
    create::<A>(regular, &dir.path().join("arena")).unwrap(),
  ] {
    assert_eq!(arena.capacity(), 4 << 20);
    assert_eq!(arena.huge_pages(), HugePagePolicy::None);
  }

  let none = regular.with_huge_page_fallback(HugePageFallback::Error);
  let kind = if cfg!(target_os = "linux") {
    ErrorKind::InvalidInput
  } else {
    ErrorKind::Unsupported
  };
  assert_eq!(none.map_anon::<A>().unwrap_err().kind(), kind);
  assert_eq!(
    none.alloc::<A>().unwrap_err(),
    Error::Io(ErrorKind::Unsupported)
  );
  let path = dir.path().join("refused");
  let err = create::<A>(none, &path).unwrap_err();
  assert_eq!(err.kind(), ErrorKind::Unsupported);
  assert!(!path.exists());
}

/// Such a capacity does not fit into 32 bits once it is rounded up to whole pages.
#[cfg(target_os = "linux")]
#[test]
fn a_capacity_without_whole_pages_is_refused() {
  for shift in [12, 21, 30, 31] {
    let err = SegmentOptions::new()
      .with_capacity(u32::MAX)
      .with_huge_pages(HugePagePolicy::ExplicitShift(shift))
      .with_huge_page_fallback(HugePageFallback::Error)
      .map_anon::<LocalSegment<'static>>()
      .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
  }
}

fn a_transparent_arena_begins_at_a_huge_page<A: AnySegment + Debug>() {
  for (unify, stack) in [(false, false), (true, false), (true, true)] {
    // All of them at once, so that not each can lie there by chance.
    let arenas = [2 * MIB, 2 * MIB + 1, 3 * MIB, 5 * MIB - 1].map(|capacity| {
      let arena = SegmentOptions::new()
        .with_unify(unify)
        .with_stack(stack)
        .with_capacity(capacity)
        .with_huge_pages(HugePagePolicy::Transparent)
        .map_anon::<A>()
        .unwrap();
      assert_eq!(arena.capacity(), capacity as usize);
      arena
    });
    for arena in &arenas {
      if has_pages_of_2_mib() {
        assert_eq!(arena.raw_ptr().addr() % (2 << 20), 0);
      } else {
        assert_eq!(arena.huge_pages(), HugePagePolicy::None);
      }
      fill(arena);
    }
  }

  let small = SegmentOptions::new()
    .with_capacity(2 * MIB - 1)
    .with_huge_pages(HugePagePolicy::Transparent)
    .map_anon::<A>()
    .unwrap();
  assert_eq!(small.huge_pages(), HugePagePolicy::None);
}

fn an_arena_works_with_its_pages_in_ram<A: AnySegment + Debug>() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("arena");
  for prefault in [
    PreFault::None,
    PreFault::Bytes(0),
    PreFault::Bytes(1),
    PreFault::Bytes(50_000),
    PreFault::Bytes(usize::MAX),
    PreFault::All,
  ] {
    let options = SegmentOptions::new()
      .with_capacity(100_000)
      .with_prefault(prefault);
    fill(&options.alloc::<A>().unwrap());
    fill(&options.with_zeroed(true).alloc::<A>().unwrap());
    fill(&options.map_anon::<A>().unwrap());

    // The arena of a file can begin inside a page.
    for offset in [0, 8] {
      let options = options.with_offset(offset);
      let arena = create::<A>(options, &path).unwrap();
      fill(&arena);
      drop(arena);
      let written = std::fs::read(&path).unwrap();

      // SAFETY: Nobody writes to the file.
      let arenas = unsafe {
        [
          options.map::<A, _>(&path).unwrap(),
          options.map_copy::<A, _>(&path).unwrap(),
          options.map_copy_read_only::<A, _>(&path).unwrap(),
        ]
      };
      for arena in &arenas {
        let data = offset as usize + arena.data_offset();
        // SAFETY: Every byte was written, and nobody writes to it.
        assert!(unsafe { arena.data() } == &written[data..]);
      }
      drop(arenas);
      std::fs::remove_file(&path).unwrap();
    }
  }
}

fn a_lock_holds_or_is_an_error<A: AnySegment + Debug>() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("arena");
  // Small, because every process can lock that much.
  let options = SegmentOptions::new()
    .with_capacity(16 * KIB)
    .with_mlock(true);
  assert_eq!(
    options.alloc::<A>().unwrap_err(),
    Error::Io(ErrorKind::Unsupported)
  );
  let anonymous = options.map_anon::<A>();
  // The arena of the file begins inside a page.
  let options = options.with_offset(8);
  let file = create::<A>(options, &path);
  if cfg!(windows) {
    assert_eq!(anonymous.unwrap_err().kind(), ErrorKind::Unsupported);
    assert_eq!(file.unwrap_err().kind(), ErrorKind::Unsupported);
    assert!(!path.exists());
    return;
  }
  fill(&anonymous.unwrap());
  fill(&file.unwrap());
  // SAFETY: No other arena is open.
  drop(unsafe { options.map::<A, _>(&path) }.unwrap());
}

#[test]
fn an_arena_keeps_its_settings_when_it_gets_another_capacity() {
  const TEXT: &[u8] = b"written before the growth";

  let dir = tempfile::tempdir().unwrap();
  let options = SegmentOptions::new()
    .with_capacity(MIB)
    .with_huge_pages(HugePagePolicy::Transparent)
    .with_prefault(PreFault::All);
  for mut arena in [
    options.alloc::<LocalSegment<'static>>().unwrap(),
    options.map_anon::<LocalSegment<'static>>().unwrap(),
    create::<LocalSegment<'static>>(options, &dir.path().join("arena")).unwrap(),
  ] {
    let mut span = arena.alloc_uninit(TEXT.len() as u32).unwrap();
    span.put_slice(TEXT).unwrap();
    let offset = span.commit().offset() as usize;
    for capacity in [3 * MIB, 4 * MIB + 1, MIB + 1, 2 * MIB] {
      arena.truncate(capacity as usize).unwrap();
      assert_eq!(arena.capacity(), capacity as usize);
      if has_pages_of_2_mib() && arena.is_map_anon() && capacity >= 2 * MIB {
        assert_eq!(arena.raw_ptr().addr() % (2 << 20), 0);
      }
      // SAFETY: `TEXT` was written there, and nobody writes to it.
      assert_eq!(unsafe { arena.get_bytes(offset, TEXT.len()) }, TEXT);
    }
    fill(&arena);
  }
}

/// What the system says about the pages of an arena.
///
/// These tests run only when they are asked for, one after another, because they need huge pages that
/// are set aside and a limit for locked memory. They fail if a system has none:
///
/// ```text
/// sudo sysctl vm.nr_hugepages=16
/// ulimit -l 8192
/// cargo test --all-features --test offset_pages -- --ignored --test-threads=1
/// ```
#[cfg(target_os = "linux")]
mod system {
  use std::{
    fs::{self, File},
    io::{Read, Seek, SeekFrom},
  };

  use super::*;

  test_both!(
    #[ignore = "asks the system"]
    a_dropped_map_gives_its_pages_back,
    #[ignore = "asks the system"]
    a_refused_map_takes_no_page,
    #[ignore = "asks the system"]
    explicit_pages_need_no_lock,
    #[ignore = "asks the system"]
    transparent_pages_are_huge,
    #[ignore = "asks the system"]
    the_pages_are_there_beforehand,
    #[ignore = "asks the system"]
    a_lock_ends_with_the_arena,
    #[ignore = "asks the system"]
    a_lock_beyond_the_limit_is_an_error,
  );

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
        let text = fs::read_to_string(&path).unwrap_or_else(|err| panic!("{path}: {err}"));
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

  fn explicit(capacity: u32) -> SegmentOptions {
    SegmentOptions::new()
      .with_capacity(capacity)
      .with_huge_pages(HugePagePolicy::Explicit2MiB)
      .with_huge_page_fallback(HugePageFallback::Error)
  }

  /// How much memory the process can lock.
  fn lock_limit() -> u32 {
    let limits = fs::read_to_string("/proc/self/limits").unwrap();
    let limit = limits
      .lines()
      .find_map(|line| line.strip_prefix("Max locked memory"))
      .and_then(|limits| limits.split_whitespace().next())
      .unwrap();
    limit
      .parse()
      .unwrap_or_else(|_| panic!("the limit is {limit}, run `ulimit -l 8192`"))
  }

  /// How much memory the process has locked.
  fn locked() -> usize {
    let status = fs::read_to_string("/proc/self/status").unwrap();
    let kib = status
      .lines()
      .find_map(|line| line.strip_prefix("VmLck:"))
      .and_then(|kib| kib.split_whitespace().next())
      .unwrap();
    kib.parse::<usize>().unwrap() << 10
  }

  /// How many pages the arena has a part of, and how many of them are in RAM.
  fn pages<A: AnySegment>(arena: &A) -> (usize, usize) {
    let page = arena.page_size();
    let start = arena.raw_ptr().addr();
    let first = start / page;
    let count = (start + arena.capacity()).div_ceil(page) - first;

    let mut map = File::open("/proc/self/pagemap").unwrap();
    map.seek(SeekFrom::Start(8 * first as u64)).unwrap();
    let mut entries = vec![0; 8 * count];
    map.read_exact(&mut entries).unwrap();
    let present = entries
      .as_chunks::<8>()
      .0
      .iter()
      .filter(|entry| u64::from_ne_bytes(**entry) >> 63 == 1)
      .count();
    (count, present)
  }

  /// How much of the arena lies in transparent huge pages.
  fn in_huge_pages<A: AnySegment>(arena: &A) -> usize {
    let start = arena.raw_ptr().addr();
    let end = start + arena.capacity();
    let mut inside = false;
    let mut kib = 0;
    for line in fs::read_to_string("/proc/self/smaps").unwrap().lines() {
      let (name, value) = line.split_once(' ').unwrap();
      if let Some((from, to)) = name.split_once('-') {
        let address = |hex| usize::from_str_radix(hex, 16).unwrap();
        inside = address(from) < end && start < address(to);
      } else if inside && name == "AnonHugePages:" {
        let value = value.trim().strip_suffix(" kB").unwrap();
        kib += value.parse::<usize>().unwrap();
      }
    }
    kib << 10
  }

  fn a_dropped_map_gives_its_pages_back<A: AnySegment + Debug>() {
    for unify in [false, true] {
      for capacity in [5 * MIB + 1, 6 * MIB, 1024] {
        for prefault in [PreFault::None, PreFault::All] {
          let before = Pool::with_room();
          let arena = explicit(capacity)
            .with_unify(unify)
            .with_prefault(prefault)
            .map_anon::<A>()
            .unwrap();
          let whole = arena.capacity();
          assert_eq!(whole, (capacity as usize).next_multiple_of(2 << 20));
          assert_eq!(arena.huge_pages(), HugePagePolicy::Explicit2MiB);

          let now = Pool::now();
          assert_ne!(now, before);
          if prefault == PreFault::All {
            assert_eq!(before.free - now.free, (whole >> 21) as u64);
          }
          fill(&arena);
          drop(arena);
          assert_eq!(Pool::now(), before, "{capacity} bytes were mapped");
        }
      }
    }
  }

  #[test]
  #[ignore = "asks the system"]
  fn a_grown_map_gives_its_pages_back() {
    let before = Pool::with_room();
    let mut arena = explicit(2 * MIB)
      .map_anon::<LocalSegment<'static>>()
      .unwrap();
    arena.truncate(3 * MIB as usize).unwrap();
    assert_eq!(arena.capacity(), 4 << 20);
    arena.truncate(MIB as usize).unwrap();
    assert_eq!(arena.capacity(), 2 << 20);
    drop(arena);
    assert_eq!(Pool::now(), before);
  }

  fn a_refused_map_takes_no_page<A: AnySegment + Debug>() {
    let before = Pool::with_room();
    let err = explicit(0).map_anon::<A>().unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);

    // Nobody has set that many aside.
    let err = explicit(3 << 30).map_anon::<A>().unwrap_err();
    assert_eq!(err.kind(), ErrorKind::OutOfMemory);
    assert_eq!(Pool::now(), before);
  }

  fn explicit_pages_need_no_lock<A: AnySegment + Debug>() {
    let before = Pool::with_room();
    let capacity = 10 * MIB;
    assert!(lock_limit() < capacity);
    let arena = explicit(capacity).with_mlock(true).map_anon::<A>().unwrap();
    assert_eq!(before.free - Pool::now().free, 5);
    fill(&arena);
  }

  fn transparent_pages_are_huge<A: AnySegment + Debug>() {
    assert!(has_pages_of_2_mib());
    let setting = fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled").unwrap();
    let given = !setting.contains("[never]");
    let options = SegmentOptions::new()
      .with_capacity(6 * MIB)
      .with_huge_pages(HugePagePolicy::Transparent);
    let touched = options.with_prefault(PreFault::All);
    // From Linux 6.7 on, `MAP_STACK` alone keeps huge pages away.
    for options in [touched, touched.with_stack(true), options.with_mlock(true)] {
      let arena = options.map_anon::<A>().unwrap();
      let huge = in_huge_pages(&arena);
      if given {
        assert_eq!(arena.huge_pages(), HugePagePolicy::Transparent);
        assert_ne!(huge, 0);
      } else {
        assert_eq!(arena.huge_pages(), HugePagePolicy::None);
        assert_eq!(huge, 0);
      }
      let (count, present) = pages(&arena);
      assert_eq!(present, count);
      fill(&arena);
    }
  }

  fn the_pages_are_there_beforehand<A: AnySegment + Debug>() {
    let dir = tempfile::tempdir().unwrap();
    let options = SegmentOptions::new().with_capacity(MIB).with_unify(true);

    let all = options.with_prefault(PreFault::All);
    let part = options.with_prefault(PreFault::Bytes(100_000));
    for arena in [
      all.alloc::<A>().unwrap(),
      all.map_anon::<A>().unwrap(),
      create::<A>(all, &dir.path().join("arena")).unwrap(),
      options.with_mlock(true).map_anon::<A>().unwrap(),
      part.with_mlock(true).map_anon::<A>().unwrap(),
    ] {
      let (count, present) = pages(&arena);
      assert_eq!(present, count);
    }

    // Only the page of the metadata.
    let arena = options.map_anon::<A>().unwrap();
    assert_eq!(pages(&arena).1, 1);

    let arena = part.map_anon::<A>().unwrap();
    let bytes = arena.data_offset() + 100_000;
    assert_eq!(pages(&arena).1, bytes.div_ceil(arena.page_size()));
  }

  fn a_lock_ends_with_the_arena<A: AnySegment + Debug>() {
    let dir = tempfile::tempdir().unwrap();
    let before = locked();
    let options = SegmentOptions::new().with_capacity(MIB).with_unify(true);
    let whole = options.with_mlock(true).with_prefault(PreFault::Bytes(1));

    let arena = whole.map_anon::<A>().unwrap();
    assert_eq!(locked() - before, 1 << 20);
    drop(arena);
    assert_eq!(locked(), before);

    let arena = create::<A>(whole, &dir.path().join("arena")).unwrap();
    assert_eq!(locked() - before, 1 << 20);
    drop(arena);
    assert_eq!(locked(), before);

    let arena = options.with_lock_meta(true).map_anon::<A>().unwrap();
    assert_eq!(locked() - before, arena.page_size());
    drop(arena);
    assert_eq!(locked(), before);

    // A part that begins inside a page and ends in the next one.
    let arena = options.map_anon::<A>().unwrap();
    let page = arena.page_size();
    // SAFETY: The range lies in the arena.
    unsafe { arena.mlock(page + 100, page) }.unwrap();
    assert_eq!(locked() - before, 2 * page);
    // SAFETY: As above.
    unsafe { arena.munlock(page + 100, page) }.unwrap();
    assert_eq!(locked(), before);
  }

  #[test]
  #[ignore = "asks the system"]
  fn a_grown_arena_is_locked() {
    let before = locked();
    let mut arena = SegmentOptions::new()
      .with_capacity(MIB)
      .with_mlock(true)
      .map_anon::<LocalSegment<'static>>()
      .unwrap();
    arena.truncate(2 * MIB as usize).unwrap();
    assert_eq!(locked() - before, 2 << 20);

    // The old and the new memory together are above the limit.
    let too_much = (lock_limit() - MIB) as usize;
    assert_eq!(
      arena.try_truncate(too_much),
      Err(Error::Io(ErrorKind::QuotaExceeded))
    );
    assert_eq!(arena.capacity(), 2 << 20);
    assert_eq!(locked() - before, 2 << 20);
    fill(&arena);
    drop(arena);
    assert_eq!(locked(), before);
  }

  fn a_lock_beyond_the_limit_is_an_error<A: AnySegment + Debug>() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("arena");
    let before = locked();
    let limit = lock_limit();
    let options = SegmentOptions::new()
      .with_capacity(limit + 1)
      .with_mlock(true);
    for err in [
      options.map_anon::<A>().unwrap_err(),
      create::<A>(options, &path).unwrap_err(),
    ] {
      assert_eq!(err.kind(), ErrorKind::QuotaExceeded);
      assert!(
        err.to_string().contains(&format!(" {limit} bytes")),
        "{err}"
      );
    }
    assert_eq!(locked(), before);
    assert!(!path.exists());
  }
}
