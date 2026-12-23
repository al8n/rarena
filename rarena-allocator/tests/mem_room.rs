#![cfg(all(
  feature = "mem",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! A request is refused only if neither the engines of the caller nor the pool can hold it.

use core::{
  alloc::{Allocator, Layout},
  ptr::NonNull,
};

use rarena_allocator::mem::{
  ArenaStats, BackingKind, EpochOptions, InitError, LocalHybridArena, LocalSlabTlsfArena,
  LocalTlsfEpochArena, MemoryOptions, Options, PoolStats, PurgeMode, SyncHybridArena,
  SyncSlabTlsfArena, SyncTlsfArena, SyncTlsfEpochArena, TlsfOptions,
};

const KIB: usize = 1 << 10;
const MIB: usize = 1 << 20;
const GRANULE: usize = 64 * KIB;
const CAPACITY: usize = if cfg!(miri) { 8 * MIB } else { 64 * MIB };

/// What the tests need of an arena, local or shared.
trait Arena: Allocator + Sized {
  fn try_new(opts: Options) -> Result<Self, InitError>;
  fn stats(&self) -> ArenaStats;
  fn purge(&self);

  fn pool(&self) -> PoolStats {
    self.stats().pool()
  }

  fn alloc(&self, size: usize) -> Option<Block> {
    allocate_from(self, size)
  }

  /// Allocates blocks of `size` bytes until one is refused, and returns them in the order of their
  /// addresses.
  fn fill(&self, size: usize) -> Vec<Block> {
    let mut blocks: Vec<Block> = std::iter::from_fn(|| self.alloc(size)).collect();
    blocks.sort_by_key(|block| block.ptr);
    blocks
  }

  fn free(&self, block: Block) {
    // SAFETY: The block came from this arena, and a `Block` can be given away only once.
    unsafe { self.deallocate(block.ptr, block.layout) };
  }

  /// Frees all blocks but each `n`th, and returns the rest.
  fn free_all_but_each(&self, n: usize, blocks: Vec<Block>) -> Vec<Block> {
    let mut kept = Vec::new();
    for (i, block) in blocks.into_iter().enumerate() {
      if i.is_multiple_of(n) {
        kept.push(block);
      } else {
        self.free(block);
      }
    }
    kept
  }
}

/// The arenas with an epoch engine.
trait EpochArena: Arena {
  /// Allocates through the epoch view.
  fn alloc_in_epoch(&self, size: usize) -> Option<Block>;
}

struct Block {
  ptr: NonNull<u8>,
  layout: Layout,
}

fn allocate_from(allocator: &impl Allocator, size: usize) -> Option<Block> {
  let layout = Layout::from_size_align(size, 8).unwrap();
  let block = allocator.allocate(layout).ok()?.cast::<u8>();
  // SAFETY: The block has `size` bytes, and nobody else knows it.
  unsafe { block.as_ptr().write_bytes(0x5A, size.min(64)) };
  Some(Block { ptr: block, layout })
}

macro_rules! fallible {
  ($call:expr) => {
    $call.unwrap()
  };
}

macro_rules! infallible {
  ($call:expr) => {
    $call
  };
}

macro_rules! impl_arena {
  ($($name:ident => $unwrap:ident),+ $(,)?) => {$(
    impl Arena for $name<'static> {
      fn try_new(opts: Options) -> Result<Self, InitError> {
        $name::try_new(opts)
      }

      fn stats(&self) -> ArenaStats {
        $unwrap!($name::stats(self))
      }

      fn purge(&self) {
        $unwrap!($name::purge(self, PurgeMode::ToPool));
      }
    }
  )+};
}

macro_rules! impl_epoch_arena {
  ($($name:ident),+ $(,)?) => {$(
    impl EpochArena for $name<'static> {
      fn alloc_in_epoch(&self, size: usize) -> Option<Block> {
        allocate_from(&$name::epoch(self), size)
      }
    }
  )+};
}

impl_arena!(
  LocalSlabTlsfArena => fallible,
  LocalTlsfEpochArena => fallible,
  LocalHybridArena => fallible,
  SyncTlsfArena => infallible,
  SyncSlabTlsfArena => infallible,
  SyncTlsfEpochArena => infallible,
  SyncHybridArena => infallible,
);

impl_epoch_arena!(LocalTlsfEpochArena, LocalHybridArena);

/// Runs a function as a test for each arena that is named after it.
macro_rules! test_for {
  ($($test:ident: $($name:ident $arena:ident),+;)+) => {$(
    mod $test {$(
      #[test]
      fn $name() {
        super::$test::<super::$arena<'static>>();
      }
    )+}
  )+};
}

test_for!(
  descriptors_never_split_the_pool:
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  composite_serves_beside_survivors:
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena;
  epoch_view_serves_from_single_granules:
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena;
);

fn options(capacity: usize) -> Options {
  Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(capacity),
  )
}

/// The first small block comes when large ones fill the pool. Its engine has had its descriptors since
/// the arena was made, so none of them is left in the middle.
fn descriptors_never_split_the_pool<A: Arena>() {
  for capacity in [CAPACITY, 4 * CAPACITY] {
    let arena = A::try_new(options(capacity)).unwrap();
    let large = arena.alloc(capacity / 2 - 2 * MIB).unwrap();
    let small = arena.alloc(64).unwrap();
    arena.free(large);
    arena.free(small);
    arena.purge();

    let pool = arena.pool();
    assert_eq!(pool.largest_free_span_granules(), pool.free_granules());
    let engines = [
      arena.stats().slab().is_some(),
      arena.stats().tlsf().is_some(),
      arena.stats().epoch().is_some(),
    ];
    let engines = engines.into_iter().filter(|&there| there).count();
    assert_eq!(
      pool.internal_meta_active_bytes(),
      engines * capacity.div_ceil(64 * MIB) * GRANULE
    );

    let most = arena.alloc(capacity / 8 * 5).unwrap();
    arena.free(most);
  }
}

/// An arena is filled, and a few blocks stay. No run of the pool is as long as a span then, although
/// most of the arena is free.
fn composite_serves_beside_survivors<A: Arena>() {
  let span = CAPACITY / 16;
  let tlsf = TlsfOptions::new()
    .with_span_size(span)
    .with_huge_direct_threshold(span / 4);
  // Eight of the small ones share a granule. The large ones have granules of their own.
  for filler in [8 * KIB, span / 4] {
    let arena = A::try_new(options(CAPACITY).with_tlsf(tlsf)).unwrap();
    if filler < span / 4 && arena.stats().slab().is_none() {
      continue;
    }
    let survivors = arena.free_all_but_each(span / filler, arena.fill(filler));
    arena.purge();
    let pool = arena.pool();
    assert!(pool.free_granules() * 10 > pool.total_data_granules() * 6);
    assert!((pool.largest_free_span_granules() as usize) < span / GRANULE);

    let count = CAPACITY / GRANULE;
    let buffers: Vec<Block> = (0..count)
      .map(|i| {
        arena
          .alloc(10 * KIB)
          .unwrap_or_else(|| panic!("the {i}th, {filler}"))
      })
      .collect();
    // Six of them share a granule.
    let short = arena.stats().tlsf().unwrap().short_spans();
    assert_eq!(short, count.div_ceil(6), "{filler}");

    for block in buffers.into_iter().chain(survivors) {
      arena.free(block);
    }
    assert_eq!(arena.stats().tlsf().unwrap().short_spans(), 0);
    arena.purge();
    let pool = arena.pool();
    assert_eq!(pool.largest_free_span_granules(), pool.free_granules());
  }
}

/// Every second granule of the pool is taken, so no chunk can have its full length.
fn epoch_view_serves_from_single_granules<A: EpochArena>() {
  let tlsf = TlsfOptions::new()
    .with_span_size(GRANULE)
    .with_huge_direct_threshold(GRANULE);
  for max_chunks in [None, Some(2)] {
    let epoch = EpochOptions::new()
      .with_initial_chunks(0)
      .with_max_chunks(max_chunks);
    let opts = options(CAPACITY / 4).with_tlsf(tlsf).with_epoch(epoch);
    let arena = A::try_new(opts).unwrap();
    let kept = arena.free_all_but_each(2, arena.fill(GRANULE));
    assert_eq!(arena.pool().largest_free_span_granules(), 1);

    let count = CAPACITY / 6_400;
    let blocks: Vec<Block> = (0..count)
      .map(|i| {
        arena
          .alloc_in_epoch(64)
          .unwrap_or_else(|| panic!("the {i}th"))
      })
      .collect();
    let chunks = (count * 64).div_ceil(GRANULE);
    assert!(chunks > 1);
    let epoch = arena.stats().epoch().unwrap();
    assert_eq!(epoch.short_chunks(), chunks);
    assert_eq!(epoch.owned_ordinary_chunks(), chunks);

    for block in blocks.into_iter().chain(kept) {
      arena.free(block);
    }
    assert_eq!(arena.stats().total_live_allocs(), 0);
    // The active one stays.
    assert_eq!(arena.stats().epoch().unwrap().short_chunks(), 1);
  }
}
