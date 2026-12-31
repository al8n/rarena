#![cfg(all(feature = "arena", feature = "std", target_os = "linux", not(miri)))]

//! What the system says about the pages of an arena.
//!
//! These tests run only when they are asked for, one after another, because they need huge pages that
//! are set aside and a limit for locked memory. They fail if a system has none:
//!
//! ```text
//! sudo sysctl vm.nr_hugepages=16
//! ulimit -l 8192
//! cargo test --all-features --test mem_pages -- --ignored --test-threads=1
//! ```

use std::{
  alloc::{Allocator, Layout},
  fs,
  ptr::NonNull,
};

use rarena_allocator::arena::{
  ArenaOptions, ArenaStats, HugePageFallback, HugePagePolicy, HybridArena, InitError,
  LocalHybridArena, MemoryOptions, PreFault,
};

const MIB: usize = 1 << 20;

/// Runs each function as a test for a local and for a shared arena.
macro_rules! test_both {
  ($($name:ident),+ $(,)?) => {
    mod local {
      $(
        #[test]
        #[ignore = "asks the system"]
        fn $name() {
          super::$name(<super::LocalHybridArena<'_>>::try_new, |arena| arena.stats());
        }
      )+
    }

    mod shared {
      $(
        #[test]
        #[ignore = "asks the system"]
        fn $name() {
          super::$name(<super::HybridArena<'_>>::try_new, |arena| arena.stats());
        }
      )+
    }
  };
}

test_both!(
  explicit_pages_need_no_lock,
  transparent_pages_are_huge,
  a_lock_beyond_the_limit_is_an_error,
);

fn number_in(path: &str) -> usize {
  let text = fs::read_to_string(path).unwrap_or_else(|err| panic!("{path}: {err}"));
  text.trim().parse().unwrap()
}

/// How many pages of 2 MiB no map has touched.
fn free_huge_pages() -> usize {
  number_in("/sys/kernel/mm/hugepages/hugepages-2048kB/free_hugepages")
}

/// How much memory the process can lock.
fn lock_limit() -> usize {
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

/// The value of `name` for the map that `block` lies in.
fn of_its_map(block: NonNull<[u8]>, name: &str) -> usize {
  let addr = block.cast::<u8>().addr().get();
  let mut inside = false;
  for line in fs::read_to_string("/proc/self/smaps").unwrap().lines() {
    let (first, rest) = line.split_once(' ').unwrap();
    if let Some((from, to)) = first.split_once('-') {
      let address = |hex| usize::from_str_radix(hex, 16).unwrap();
      inside = (address(from)..address(to)).contains(&addr);
    } else if inside && first == name {
      let kib = rest.trim().strip_suffix(" kB").unwrap();
      return kib.parse::<usize>().unwrap() << 10;
    }
  }
  panic!("no map holds {addr:#x}");
}

/// Writes to a block of each size, from every engine, and gives them back.
fn with_blocks<A: Allocator>(arena: &A, check: impl Fn(NonNull<[u8]>)) {
  for size in [64, 20_000, 3 * MIB] {
    let layout = Layout::from_size_align(size, 8).unwrap();
    let block = arena.allocate(layout).unwrap();
    // SAFETY: The block has `size` bytes, and nobody else knows it.
    unsafe { block.cast::<u8>().as_ptr().write_bytes(0xA5, size) };
    check(block);
    // SAFETY: The block was allocated with this layout, and is not used again.
    unsafe { arena.deallocate(block.cast(), layout) };
  }
}

fn explicit_pages_need_no_lock<A: Allocator>(
  try_new: fn(ArenaOptions) -> Result<A, InitError>,
  stats: fn(&A) -> ArenaStats,
) {
  let capacity = 10 * MIB;
  assert!(lock_limit() < capacity);
  let before = free_huge_pages();
  assert!(before >= 5, "run `sysctl vm.nr_hugepages=16`");
  let memory = MemoryOptions::new()
    .with_virtual_capacity(capacity)
    .with_huge_pages(HugePagePolicy::Explicit2MiB)
    .with_huge_page_fallback(HugePageFallback::Error)
    .with_mlock(true);
  let arena = try_new(ArenaOptions::new().with_memory(memory)).unwrap();

  assert_eq!(before - free_huge_pages(), 5);
  assert_eq!(stats(&arena).pool().usable_bytes(), capacity);
  assert_eq!(stats(&arena).pool().locked_bytes(), capacity);
  with_blocks(&arena, |block| {
    assert_eq!(of_its_map(block, "KernelPageSize:"), 2 * MIB)
  });
  drop(arena);
  assert_eq!(free_huge_pages(), before);

  // A lock is one of the whole region, even if only a part is to be there from the start.
  let part = memory.with_prefault(PreFault::Bytes(3 * MIB));
  let arena = try_new(ArenaOptions::new().with_memory(part)).unwrap();
  assert_eq!(before - free_huge_pages(), 5);
  assert_eq!(stats(&arena).pool().locked_bytes(), capacity);
  drop(arena);

  // Without a lock, the page that the part ends in is there as well.
  let arena = try_new(ArenaOptions::new().with_memory(part.with_mlock(false))).unwrap();
  assert_eq!(before - free_huge_pages(), 2);
  assert_eq!(stats(&arena).pool().locked_bytes(), 0);
}

fn transparent_pages_are_huge<A: Allocator>(
  try_new: fn(ArenaOptions) -> Result<A, InitError>,
  _stats: fn(&A) -> ArenaStats,
) {
  assert_eq!(
    number_in("/sys/kernel/mm/transparent_hugepage/hpage_pmd_size"),
    2 * MIB
  );
  let setting = fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled").unwrap();
  let given = !setting.contains("[never]");
  let memory = MemoryOptions::new()
    .with_virtual_capacity(8 * MIB)
    .with_huge_pages(HugePagePolicy::Transparent)
    .with_prefault(PreFault::All);
  let arena = try_new(ArenaOptions::new().with_memory(memory)).unwrap();
  with_blocks(&arena, |block| {
    assert_eq!(of_its_map(block, "AnonHugePages:") != 0, given);
  });
}

fn a_lock_beyond_the_limit_is_an_error<A: Allocator>(
  try_new: fn(ArenaOptions) -> Result<A, InitError>,
  _stats: fn(&A) -> ArenaStats,
) {
  let memory = MemoryOptions::new()
    .with_virtual_capacity(lock_limit() + 4 * MIB)
    .with_mlock(true);
  let err = try_new(ArenaOptions::new().with_memory(memory)).err();
  let Some(InitError::MlockFailed(reason)) = err else {
    panic!("{err:?}");
  };
  // ENOMEM, or EPERM if the limit is zero.
  assert!(matches!(reason.raw(), Some(12 | 1)), "{reason}");
}
