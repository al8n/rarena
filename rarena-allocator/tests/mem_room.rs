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
use std::{sync::Barrier, thread};

use rarena_allocator::mem::{
  ArenaStats, BackingKind, DiagnosticsSnapshot, EpochOptions, InitError, LocalEpochArena,
  LocalHybridArena, LocalSlabArena, LocalSlabEpochArena, LocalSlabTlsfArena, LocalTlsfEpochArena,
  MemoryOptions, Options, PoolStats, PurgeMode, SyncHybridArena, SyncSlabArena, SyncSlabEpochArena,
  SyncSlabTlsfArena, SyncTlsfArena, SyncTlsfEpochArena, TlsfOptions,
};

const KIB: usize = 1 << 10;
const MIB: usize = 1 << 20;
const GRANULE: usize = 64 * KIB;
const CAPACITY: usize = if cfg!(miri) { 8 * MIB } else { 64 * MIB };

/// What the tests need of an arena, local or shared.
trait Arena: Allocator + Sized {
  /// How often a refused allocation looks for free memory if there is none. A local arena knows that. A
  /// shared one has to look into every shard.
  const PASSES_IN_VAIN: u64;

  fn try_new(opts: Options) -> Result<Self, InitError>;
  fn stats(&self) -> ArenaStats;
  fn take_diagnostics(&self) -> DiagnosticsSnapshot;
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
  ($unwrap:ident, $passes:literal: $($name:ident),+ $(,)?) => {$(
    impl Arena for $name<'static> {
      const PASSES_IN_VAIN: u64 = $passes;

      fn try_new(opts: Options) -> Result<Self, InitError> {
        $name::try_new(opts)
      }

      fn stats(&self) -> ArenaStats {
        $unwrap!($name::stats(self))
      }

      fn take_diagnostics(&self) -> DiagnosticsSnapshot {
        $unwrap!($name::take_diagnostics(self))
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
  fallible, 0:
  LocalSlabArena,
  LocalEpochArena,
  LocalSlabEpochArena,
  LocalSlabTlsfArena,
  LocalTlsfEpochArena,
  LocalHybridArena,
);

impl_arena!(
  infallible, 1:
  SyncSlabArena,
  SyncTlsfArena,
  SyncSlabEpochArena,
  SyncSlabTlsfArena,
  SyncTlsfEpochArena,
  SyncHybridArena,
);

impl_epoch_arena!(
  LocalSlabEpochArena,
  LocalTlsfEpochArena,
  LocalHybridArena,
  SyncTlsfEpochArena,
  SyncHybridArena,
);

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
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  epoch_view_serves_from_single_granules:
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  size_between_span_and_threshold:
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  every_thread_gets_a_block:
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  empty_arena_serves_half_of_itself:
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_cached_page_serves_another_size:
    local_slab LocalSlabArena,
    local_slab_tlsf LocalSlabTlsfArena,
    local_slab_epoch LocalSlabEpochArena,
    local_hybrid LocalHybridArena,
    shared_slab SyncSlabArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_slab_epoch SyncSlabEpochArena,
    shared_hybrid SyncHybridArena;
  an_empty_chunk_serves_another_size:
    local_epoch LocalEpochArena,
    local_slab_epoch LocalSlabEpochArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena;
  the_last_search_looks_at_every_run:
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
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

/// Too large for a span, and too small to go to the pool at once.
fn size_between_span_and_threshold<A: Arena>() {
  let tlsf = TlsfOptions::new()
    .with_span_size(4 * GRANULE)
    .with_huge_direct_threshold(16 * GRANULE);
  let epoch = EpochOptions::new().with_chunk_size(GRANULE);
  let opts = options(CAPACITY / 4).with_tlsf(tlsf).with_epoch(epoch);
  let arena = A::try_new(opts).unwrap();
  for size in [4 * GRANULE, 8 * GRANULE, 16 * GRANULE - 1] {
    let block = arena.alloc(size).unwrap();
    assert_eq!(arena.stats().tlsf().unwrap().active_spans(), 0);
    arena.free(block);
  }
  // Nothing had to go back for them.
  assert_eq!(arena.take_diagnostics().scavenge_calls(), 0);
}

/// The arena has fewer whole spans than there are threads.
fn every_thread_gets_a_block<A: Arena + Sync>() {
  let counts = if cfg!(miri) { [2, 4] } else { [16, 40] };
  for threads in counts {
    let arena = A::try_new(options(CAPACITY)).unwrap();
    let barrier = Barrier::new(threads);
    let refused = thread::scope(|scope| {
      let one = || {
        barrier.wait();
        let block = arena.alloc(10 * KIB);
        // Nobody frees before all have asked.
        barrier.wait();
        let refused = block.is_none();
        if let Some(block) = block {
          arena.free(block);
        }
        refused
      };
      let all: Vec<_> = (0..threads).map(|_| scope.spawn(one)).collect();
      let refused = all.into_iter().map(|thread| thread.join().unwrap());
      refused.filter(|&refused| refused).count()
    });
    assert_eq!(refused, 0, "of {threads} threads");
  }
}

/// Three spans are filled and emptied. Two of them stay with their engine until something else needs
/// the memory.
fn empty_arena_serves_half_of_itself<A: Arena>() {
  let capacity = CAPACITY / 4;
  let span = capacity / 4;
  let tlsf = TlsfOptions::new()
    .with_span_size(span)
    .with_huge_direct_threshold(span / 4);
  let epoch = EpochOptions::new().with_chunk_size(span / 4);
  let opts = options(capacity).with_tlsf(tlsf).with_epoch(epoch);
  let arena = A::try_new(opts).unwrap();
  let blocks: Vec<Block> = (0..12)
    .map(|_| arena.alloc(span / 4 - 48).unwrap())
    .collect();
  for block in blocks {
    arena.free(block);
  }
  assert_eq!(arena.stats().tlsf().unwrap().empty_cached_spans(), 2);

  // More than the arena has. The spans stay where they are.
  assert!(arena.alloc(capacity).is_none());
  assert_eq!(arena.stats().tlsf().unwrap().empty_cached_spans(), 2);
  assert_eq!(arena.take_diagnostics().scavenge_calls(), 0);

  let half = arena.alloc(capacity / 2).unwrap();
  let diagnostics = arena.take_diagnostics();
  assert_eq!(diagnostics.scavenge_calls(), 1);
  assert_eq!(diagnostics.purge_calls(), 0);
  assert_eq!(diagnostics.oom_events(), 0);
  arena.free(half);
}

/// The pool is empty, and the last page has just lost its blocks.
fn a_cached_page_serves_another_size<A: Arena>() {
  let tlsf = TlsfOptions::new()
    .with_span_size(GRANULE)
    .with_huge_direct_threshold(GRANULE);
  let epoch = EpochOptions::new().with_chunk_size(GRANULE);
  let opts = options(CAPACITY / 16).with_tlsf(tlsf).with_epoch(epoch);
  let arena = A::try_new(opts).unwrap();
  let mut blocks = arena.fill(8 * KIB);
  assert_eq!(arena.pool().free_granules(), 0);
  let _ = arena.take_diagnostics();
  for block in blocks.drain(..8) {
    arena.free(block);
  }
  assert_eq!(arena.stats().slab().unwrap().empty_cached_pages(), 1);

  let other = arena.alloc(64).unwrap();
  assert_eq!(arena.take_diagnostics().scavenge_calls(), 1);
  // Nothing is cached any more, and the arena is full.
  assert!(arena.alloc(8 * KIB).is_none());
  let diagnostics = arena.take_diagnostics();
  assert_eq!(diagnostics.scavenge_calls(), A::PASSES_IN_VAIN);
  assert_eq!(diagnostics.oom_events(), 1);
  for block in blocks.into_iter().chain([other]) {
    arena.free(block);
  }
}

/// The first chunk of the epoch engine takes a part of the arena, but it is no reserve.
fn an_empty_chunk_serves_another_size<A: Arena>() {
  let tlsf = TlsfOptions::new()
    .with_span_size(GRANULE)
    .with_huge_direct_threshold(GRANULE);
  let epoch = EpochOptions::new().with_chunk_size(2 * GRANULE);
  let opts = options(CAPACITY / 16).with_tlsf(tlsf).with_epoch(epoch);
  let arena = A::try_new(opts).unwrap();
  assert_eq!(arena.stats().epoch().unwrap().owned_ordinary_chunks(), 1);
  let free = arena.pool().free_granules() as usize;

  // The slab arena has no larger blocks. An epoch arena has no other engine that could need them.
  let size = if arena.stats().tlsf().is_some() || arena.stats().slab().is_none() {
    (free + 1) * GRANULE
  } else {
    8 * KIB
  };
  let blocks = arena.fill(size);
  assert_eq!(
    blocks.len(),
    if size > GRANULE { 1 } else { (free + 2) * 8 }
  );
  assert_eq!(arena.take_diagnostics().scavenge_calls(), 1);
  let live = arena.stats().epoch().unwrap().epoch_region_live_allocs();
  assert_eq!(arena.stats().epoch().unwrap().owned_ordinary_chunks(), 0);
  assert_eq!(arena.stats().epoch().unwrap().owned_oversize_chunks(), live);
  for block in blocks {
    arena.free(block);
  }
}

/// Runs of 16 and of 17 granules share a bin. The only one of 17 is the last in it.
fn the_last_search_looks_at_every_run<A: Arena>() {
  const OTHERS: usize = 65;
  let tlsf = TlsfOptions::new()
    .with_span_size(GRANULE)
    .with_huge_direct_threshold(GRANULE);
  let epoch = EpochOptions::new().with_chunk_size(GRANULE);
  let capacity = (OTHERS + 2) * 18 * GRANULE;
  let opts = options(capacity).with_tlsf(tlsf).with_epoch(epoch);
  let arena = A::try_new(opts).unwrap();
  let mut runs = Vec::new();
  let mut guards = Vec::new();
  for i in 0..=OTHERS {
    let granules = if i == 0 { 17 } else { 16 };
    runs.push(arena.alloc(granules * GRANULE).unwrap());
    guards.push(arena.alloc(GRANULE).unwrap());
  }
  // Nothing else is long enough.
  guards.extend(arena.fill(GRANULE));
  for run in runs {
    arena.free(run);
  }

  let last = arena.alloc(17 * GRANULE).unwrap();
  assert!(arena.alloc(17 * GRANULE).is_none());
  for block in guards.into_iter().chain([last]) {
    arena.free(block);
  }
}
