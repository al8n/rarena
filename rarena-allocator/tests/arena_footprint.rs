#![cfg(all(
  feature = "arena",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! What an arena takes, what a strict one promises, and how one begins again.

use core::{alloc::Allocator, alloc::Layout, ptr::NonNull};

use rarena_allocator::arena::{
  Arena as SharedArena, ArenaOptions, ArenaStats, BackingKind, Config, Epoch, EpochOptions,
  Footprint, Hybrid, InitError, LocalArena, MemoryOptions, PreFault, Slab, SlabEpoch, SlabTlsf,
  SyncOptions, Tlsf, TlsfEpoch, TlsfOptions,
};

mod support;

use support::{
  bad_option,
  config::{Detailed, Fallback, Pages4K},
};

fn options(capacity: usize) -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(capacity),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(16 << 10))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(32 << 10)
        .with_huge_direct_threshold(64 << 10),
    )
    .with_sync(SyncOptions::new().with_max_shards(3))
}

/// Both arenas, for one test that is written once.
trait Arena: Allocator + Sized {
  const SHARED: bool;
  fn try_new(opts: ArenaOptions) -> Result<Self, InitError>;
  fn footprint(opts: &ArenaOptions) -> Result<Footprint, InitError>;
  fn stats(&self) -> ArenaStats;
  fn reset(&mut self);
  fn len(&self) -> usize;
}

macro_rules! arena {
  ($name:ident, $shared:literal) => {
    impl<C: Config> Arena for $name<'static, C> {
      const SHARED: bool = $shared;
      fn try_new(opts: ArenaOptions) -> Result<Self, InitError> {
        $name::try_new(opts)
      }
      fn footprint(opts: &ArenaOptions) -> Result<Footprint, InitError> {
        $name::<C>::footprint(opts)
      }
      fn stats(&self) -> ArenaStats {
        $name::stats(self)
      }
      fn reset(&mut self) {
        $name::reset(self);
      }
      fn len(&self) -> usize {
        self.bounds().len()
      }
    }
  };
}

arena!(LocalArena, false);
arena!(SharedArena, true);

/// Runs a test for both arenas with each of the seven combinations of engines.
macro_rules! for_all {
  ($test:ident, $with:ident) => {
    for_all!(@ $test $with Slab Tlsf Epoch SlabTlsf TlsfEpoch SlabEpoch Hybrid);
  };
  (@ $test:ident $with:ident $($engines:ident)*) => {$(
    $test::<LocalArena<'static, $with<$engines>>>();
    $test::<SharedArena<'static, $with<$engines>>>();
  )*};
}

#[test]
fn a_footprint_is_what_the_arena_takes() {
  fn check<A: Arena>() {
    for (capacity, backing) in
      [1, 100_000, 1 << 20, (1 << 20) + 1]
        .into_iter()
        .flat_map(|capacity| {
          [BackingKind::AlignedHeap, BackingKind::AnonymousMmap].map(|b| (capacity, b))
        })
    {
      let opts = options(capacity);
      let opts = opts.with_memory(opts.memory().with_backing(backing));
      let arena = match (A::footprint(&opts), A::try_new(opts)) {
        (Ok(_), Ok(arena)) => arena,
        (Err(planned), Err(real)) => {
          assert_eq!(planned, real, "{capacity} bytes, {backing:?}");
          continue;
        }
        (planned, real) => panic!("{planned:?}, but {:?}", real.err()),
      };
      let footprint = A::footprint(&opts).unwrap();
      let pool = arena.stats().pool();
      assert_eq!(footprint.reserved_bytes(), pool.reserved_bytes());
      assert_eq!(footprint.usable_bytes(), pool.usable_bytes());
      assert_eq!(footprint.usable_bytes(), arena.len());
      assert_eq!(footprint.metadata_bytes(), pool.metadata_bytes());
      assert_eq!(footprint.descriptor_bytes(), pool.descriptor_bytes());
      assert_eq!(footprint.data_bytes(), pool.data_bytes());
      // The arena that is one TLSF span has no granules.
      if pool.granules() != 0 {
        assert_eq!(footprint.data_bytes(), pool.granules() as usize * 4096);
      }
      assert_eq!((footprint.locked_bytes(), pool.locked_bytes()), (0, 0));
      assert_eq!(footprint.control_bytes(), size_of::<A>());
      assert_eq!(footprint.heap_bytes() != 0, A::SHARED);
      assert_eq!(
        footprint.metadata_bytes() + footprint.descriptor_bytes() + footprint.data_bytes(),
        footprint.usable_bytes()
      );
      assert_eq!(
        footprint.total_bytes(),
        footprint.reserved_bytes() + footprint.control_bytes() + footprint.heap_bytes()
      );
    }
  }
  for_all!(check, Pages4K);
}

#[test]
fn a_footprint_finds_the_mistakes_too() {
  type Arena = LocalArena<'static, Pages4K<Hybrid>>;
  let no_chunk = options(1 << 20).with_epoch(EpochOptions::new().with_chunk_size(0));
  assert_eq!(bad_option(Arena::footprint(&no_chunk)), "epoch.chunk_size");
  let no_shard = options(1 << 20).with_sync(SyncOptions::new().with_max_shards(0));
  assert_eq!(
    bad_option(SharedArena::<Pages4K<Hybrid>>::footprint(&no_shard)),
    "sync.max_shards"
  );
  assert_eq!(
    Arena::footprint(&options(16 << 10)),
    Err(InitError::CapacityTooSmall)
  );
}

#[test]
fn a_strict_arena_is_there_from_the_start() {
  let opts = ArenaOptions::strict(1 << 20);
  assert_eq!(opts.memory().virtual_capacity(), 1 << 20);
  assert_eq!(opts.memory().prefault(), PreFault::All);
  assert!(opts.memory().mlock());

  // Memory from the global allocator cannot be locked, and strict options do not look away.
  let heap = opts.with_memory(opts.memory().with_backing(BackingKind::AlignedHeap));
  assert_eq!(
    bad_option(LocalArena::<Slab>::try_new(heap)),
    "memory.mlock"
  );

  #[cfg(all(feature = "std", not(target_family = "wasm"), not(miri)))]
  {
    let footprint = LocalArena::<Slab>::footprint(&opts).unwrap();
    assert_eq!(footprint.locked_bytes(), footprint.usable_bytes());
    match LocalArena::<Slab>::try_new(opts) {
      Ok(arena) => assert_eq!(
        arena.stats().pool().locked_bytes(),
        footprint.locked_bytes()
      ),
      // The limit for locked memory can be lower than a megabyte.
      Err(err) => assert!(matches!(err, InitError::MlockFailed(_)), "{err}"),
    }
  }
}

fn layout(size: usize) -> Layout {
  Layout::from_size_align(size, 8).unwrap()
}

/// A few blocks of many sizes, and then of one size until the arena is full.
fn fill<A: Arena>(arena: &A) -> Vec<(NonNull<u8>, usize)> {
  let mut blocks = Vec::new();
  for (size, most) in [
    (24, 4),
    (64, 4),
    (1000, 4),
    (70_000, 1),
    (40_000, 1),
    (5000, 2),
    (2048, usize::MAX),
  ] {
    for _ in 0..most {
      let Ok(block) = arena.allocate_zeroed(layout(size)) else {
        break;
      };
      // SAFETY: The block is new and has this size.
      unsafe { block.cast::<u8>().write_bytes(0xA5, size) };
      blocks.push((block.cast(), size));
    }
  }
  blocks
}

#[test]
fn an_arena_begins_again() {
  fn check<A: Arena>() {
    let mut arena = A::try_new(options(256 << 10)).unwrap();
    let fresh = arena.stats();
    let first = fill(&arena);
    assert!(!first.is_empty());
    // Some blocks go back before, and the others are forgotten.
    for &(block, size) in first.iter().step_by(3) {
      // SAFETY: Each block is freed once, with its layout.
      unsafe { arena.deallocate(block, layout(size)) };
    }

    arena.reset();
    let stats = arena.stats();
    assert_eq!(stats.region_live_allocs(), 0);
    assert_eq!(stats.pool().free_granules(), fresh.pool().free_granules());
    assert_eq!(stats.metrics().unwrap().live_returned_bytes(), 0);

    // Everything can be had once more, zeroed bytes too.
    let zeroed = arena.allocate_zeroed(layout(64)).unwrap();
    // SAFETY: The block is live and has at least 64 bytes.
    let bytes = unsafe { core::slice::from_raw_parts(zeroed.cast::<u8>().as_ptr(), 64) };
    assert!(bytes.iter().all(|&byte| byte == 0));
    arena.reset();
    assert_eq!(fill(&arena).len(), first.len());
    arena.reset();
  }

  type Counted<E> = Detailed<Pages4K<E>>;
  for_all!(check, Counted);
}

#[test]
fn a_reset_overwrites_forgotten_blocks() {
  fn check<A: Arena>() {
    let opts = options(256 << 10);
    let memory = opts.memory().with_zero_on_free(true);
    let mut arena = A::try_new(opts.with_memory(memory)).unwrap();
    assert!(!fill(&arena).is_empty());
    arena.reset();
    let mut blocks = 0;
    while let Ok(block) = arena.allocate(layout(1024)) {
      // SAFETY: The block is live, and the reset has written all of its bytes.
      let bytes = unsafe { core::slice::from_raw_parts(block.cast::<u8>().as_ptr(), 1024) };
      assert!(bytes.chunks(128).all(|line| line[64..80] != [0xA5; 16]));
      blocks += 1;
    }
    assert!(blocks > 0);
    // Dropped with a live block, the arena would keep its memory for ever.
    arena.reset();
  }
  for_all!(check, Pages4K);
}

#[test]
fn blocks_of_the_global_allocator_survive_a_reset() {
  fn check<A: Arena>() {
    let mut arena = A::try_new(options(256 << 10)).unwrap();
    let large = Layout::from_size_align(1 << 20, 8).unwrap();
    let block = arena.allocate(large).unwrap().cast::<u8>();
    arena.reset();
    let stats = arena.stats();
    assert_eq!(
      (stats.region_live_allocs(), stats.fallback_live_allocs()),
      (0, 1)
    );
    // SAFETY: The block came from the global allocator, and it is still live.
    unsafe {
      block.write_bytes(1, large.size());
      arena.deallocate(block, large);
    }
    assert_eq!(arena.stats().total_live_allocs(), 0);
  }

  type Small<E> = Fallback<Pages4K<E>>;
  for_all!(check, Small);
}
