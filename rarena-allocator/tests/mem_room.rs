#![cfg(all(
  feature = "mem",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! A request is refused only if neither the engines of the caller nor the pool can hold it.

use core::{
  alloc::{Allocator, Layout},
  ops::Range,
  ptr::NonNull,
};
use std::{
  collections::{BTreeMap, BTreeSet},
  sync::{Barrier, mpsc},
  thread::{self, Scope},
};

use rarena_allocator::mem::{
  ArenaStats, BackingKind, DiagnosticsSnapshot, EpochOptions, Hybrid, InitError, LocalArena,
  LocalEpochArena, LocalHybridArena, LocalSlabArena, LocalSlabEpochArena, LocalSlabTlsfArena,
  LocalTlsfArena, LocalTlsfEpochArena, MemoryOptions, Options, PoolStats, PurgeMode, SyncArena,
  SyncEpochArena, SyncHybridArena, SyncOptions, SyncSlabArena, SyncSlabEpochArena,
  SyncSlabTlsfArena, SyncTlsfArena, SyncTlsfEpochArena, TlsfOptions,
};

mod support;

use support::config::{Detailed, Fallback};

/// These count everything, and what they cannot serve comes from the global allocator.
type LocalFallbackArena<'a> = LocalArena<'a, Fallback<Detailed<Hybrid>>>;
type SyncFallbackArena<'a> = SyncArena<'a, Fallback<Detailed<Hybrid>>>;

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
  /// The addresses of its memory.
  fn region(&self) -> Range<usize>;
  fn stats(&self) -> ArenaStats;
  fn take_diagnostics(&self) -> DiagnosticsSnapshot;
  fn purge(&self);

  fn pool(&self) -> PoolStats {
    self.stats().pool()
  }

  fn alloc(&self, size: usize) -> Option<Block> {
    allocate_from(self, size)
  }

  fn alloc_aligned(&self, size: usize, align: usize) -> Option<Block> {
    allocate_layout(self, Layout::from_size_align(size, align).unwrap())
  }

  /// Gives a block another layout. If the arena refuses, the block comes back as it was.
  fn resize(&self, block: Block, layout: Layout) -> Result<Block, Block> {
    resize_in(self, block, layout)
  }

  /// Makes a block larger. If the arena refuses, the block comes back as it was.
  fn enlarge(&self, block: Block, size: usize) -> Result<Block, Block> {
    let layout = Layout::from_size_align(size, block.layout.align()).unwrap();
    self.resize(block, layout)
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
  /// The epoch view.
  fn view(&self) -> impl Allocator;

  /// Allocates through the epoch view.
  fn alloc_layout_in_epoch(&self, layout: Layout) -> Option<Block> {
    allocate_layout(&self.view(), layout)
  }

  fn alloc_in_epoch(&self, size: usize) -> Option<Block> {
    self.alloc_layout_in_epoch(Layout::from_size_align(size, 8).unwrap())
  }

  /// `resize` through the epoch view, which takes the blocks of every engine.
  fn resize_in_epoch(&self, block: Block, layout: Layout) -> Result<Block, Block> {
    resize_in(&self.view(), block, layout)
  }

  /// Allocates blocks of `size` bytes through the epoch view until one is refused.
  fn fill_epoch(&self, size: usize) -> Vec<Block> {
    std::iter::from_fn(|| self.alloc_in_epoch(size)).collect()
  }
}

struct Block {
  ptr: NonNull<u8>,
  layout: Layout,
  /// What the arena has returned, which can be more than it was asked for.
  len: usize,
}

// SAFETY: The memory of a block belongs to whoever has the block.
unsafe impl Send for Block {}

impl Block {
  fn addr(&self) -> usize {
    self.ptr.addr().get()
  }

  /// The bytes at both ends of a block, as `mark` leaves them.
  fn ends(&self, size: usize) -> [NonNull<u8>; 2] {
    // SAFETY: The block has at least `size` bytes.
    [self.ptr, unsafe { self.ptr.add(size - 1) }]
  }

  fn mark(&self) {
    self.mark_first(self.layout.size());
  }

  /// Marks the first `size` bytes as if they were the block.
  fn mark_first(&self, size: usize) {
    for end in self.ends(size) {
      // SAFETY: The byte lies in this live block.
      unsafe { end.write(0xA5) };
    }
  }

  /// Whether the first `size` bytes still have their marks.
  fn is_marked(&self, size: usize) -> bool {
    self
      .ends(size)
      .into_iter()
      // SAFETY: The byte lies in this live block, and `mark` has written it.
      .all(|end| unsafe { end.read() } == 0xA5)
  }
}

fn allocate_from(allocator: &impl Allocator, size: usize) -> Option<Block> {
  allocate_layout(allocator, Layout::from_size_align(size, 8).unwrap())
}

fn allocate_layout(allocator: &impl Allocator, layout: Layout) -> Option<Block> {
  let block = allocator.allocate(layout).ok()?;
  let (ptr, len) = (block.cast::<u8>(), block.len());
  // SAFETY: The block has that many bytes, and nobody else knows it.
  unsafe { ptr.as_ptr().write_bytes(0x5A, layout.size().min(64)) };
  Some(Block { ptr, layout, len })
}

fn resize_in(allocator: &impl Allocator, block: Block, layout: Layout) -> Result<Block, Block> {
  let (ptr, old) = (block.ptr, block.layout);
  // SAFETY: The block came from the arena of this allocator, and the sizes are in the order that each method wants.
  let resized = unsafe {
    if layout.size() < old.size() {
      allocator.shrink(ptr, old, layout)
    } else {
      allocator.grow(ptr, old, layout)
    }
  };
  match resized {
    Ok(block) => Ok(Block {
      ptr: block.cast(),
      layout,
      len: block.len(),
    }),
    Err(_) => Err(block),
  }
}

/// `resize` in a thread that has allocated nothing in the arena.
fn resize_elsewhere<A: Arena + Sync>(
  arena: &A,
  block: Block,
  layout: Layout,
) -> Result<Block, Block> {
  thread::scope(|scope| {
    let other = scope.spawn(|| arena.resize(block, layout));
    other.join().unwrap()
  })
}

macro_rules! impl_arena {
  ($passes:literal: $($name:ident),+ $(,)?) => {$(
    impl Arena for $name<'static> {
      const PASSES_IN_VAIN: u64 = $passes;

      fn try_new(opts: Options) -> Result<Self, InitError> {
        $name::try_new(opts)
      }

      fn region(&self) -> Range<usize> {
        $name::bounds(self)
      }

      fn stats(&self) -> ArenaStats {
        $name::stats(self)
      }

      fn take_diagnostics(&self) -> DiagnosticsSnapshot {
        $name::take_diagnostics(self)
      }

      fn purge(&self) {
        $name::purge(self, PurgeMode::ToPool);
      }
    }
  )+};
}

macro_rules! impl_epoch_arena {
  ($($name:ident),+ $(,)?) => {$(
    impl EpochArena for $name<'static> {
      fn view(&self) -> impl Allocator {
        $name::epoch(self)
      }
    }
  )+};
}

impl_arena!(
  0:
  LocalSlabArena,
  LocalTlsfArena,
  LocalEpochArena,
  LocalSlabEpochArena,
  LocalSlabTlsfArena,
  LocalTlsfEpochArena,
  LocalHybridArena,
  LocalFallbackArena,
);

impl_arena!(
  1:
  SyncSlabArena,
  SyncEpochArena,
  SyncTlsfArena,
  SyncSlabEpochArena,
  SyncSlabTlsfArena,
  SyncTlsfEpochArena,
  SyncHybridArena,
  SyncFallbackArena,
);

impl_epoch_arena!(
  LocalEpochArena,
  LocalSlabEpochArena,
  LocalTlsfEpochArena,
  LocalHybridArena,
  LocalFallbackArena,
  SyncEpochArena,
  SyncSlabEpochArena,
  SyncTlsfEpochArena,
  SyncHybridArena,
  SyncFallbackArena,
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
  the_only_aligned_place_is_found:
    local_epoch LocalEpochArena,
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_epoch SyncEpochArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_block_grows_into_what_an_engine_keeps:
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_block_grows_into_what_another_thread_has_freed:
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_block_of_another_thread_grows_where_it_is:
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_block_that_can_grow_does_not_leave_the_arena:
    local LocalFallbackArena,
    shared SyncFallbackArena;
  a_block_in_a_chunk_becomes_shorter_where_it_is:
    local_epoch LocalEpochArena,
    local_slab_epoch LocalSlabEpochArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_epoch SyncEpochArena,
    shared_slab_epoch SyncSlabEpochArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_block_in_the_chunk_of_another_thread_becomes_shorter_there:
    shared_epoch SyncEpochArena,
    shared_slab_epoch SyncSlabEpochArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_block_that_becomes_shorter_does_not_leave_the_arena:
    local LocalFallbackArena,
    shared SyncFallbackArena;
  a_long_vector_leaves_its_chunk_if_it_can:
    local_epoch LocalEpochArena,
    local_slab_epoch LocalSlabEpochArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    local_fallback LocalFallbackArena,
    shared_epoch SyncEpochArena,
    shared_slab_epoch SyncSlabEpochArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena,
    shared_fallback SyncFallbackArena;
  a_long_block_leaves_the_chunk_of_another_thread_if_it_can:
    shared_epoch SyncEpochArena,
    shared_slab_epoch SyncSlabEpochArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena,
    shared_fallback SyncFallbackArena;
  a_vector_in_a_chunk_shrinks_to_fit:
    local_epoch LocalEpochArena,
    local_slab_epoch LocalSlabEpochArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_epoch SyncEpochArena,
    shared_slab_epoch SyncSlabEpochArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_pass_that_makes_room_behind_a_block_has_helped:
    shared SyncFallbackArena;
  a_short_chunk_begins_where_its_block_can:
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  the_only_aligned_place_is_in_the_active_chunk:
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  the_last_search_looks_at_every_block_of_a_bin:
    local_tlsf LocalTlsfArena,
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  the_last_search_looks_at_every_bin_for_an_alignment:
    local_tlsf LocalTlsfArena,
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_model_agrees_with_every_refusal:
    local_tlsf LocalTlsfArena,
    local_epoch LocalEpochArena,
    local_slab_tlsf LocalSlabTlsfArena,
    shared_epoch SyncEpochArena,
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena;
  a_model_agrees_through_the_epoch_view:
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_model_agrees_with_two_threads:
    shared_tlsf SyncTlsfArena,
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_tlsf_epoch SyncTlsfEpochArena,
    shared_hybrid SyncHybridArena;
  a_model_agrees_beside_a_thread_that_sleeps:
    shared_slab_tlsf SyncSlabTlsfArena,
    shared_hybrid SyncHybridArena;
);

fn options(capacity: usize) -> Options {
  support::leave_low_addresses();
  Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(capacity),
  )
}

/// Every block of whole granules has granules of its own, and an engine takes no more than one granule at once.
/// There are few shards, because each refusal looks into all of them.
fn single_granules(capacity: usize) -> Options {
  let tlsf = TlsfOptions::new()
    .with_span_size(GRANULE)
    .with_huge_direct_threshold(GRANULE);
  let epoch = EpochOptions::new()
    .with_chunk_size(GRANULE)
    .with_initial_chunks(0);
  options(capacity)
    .with_tlsf(tlsf)
    .with_epoch(epoch)
    .with_sync(SyncOptions::new().with_max_shards(2))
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
    assert_eq!(pool.longest_free_run(), pool.free_granules());
    let engines = [
      arena.stats().slab().is_some(),
      arena.stats().tlsf().is_some(),
      arena.stats().epoch().is_some(),
    ];
    let engines = engines.into_iter().filter(|&there| there).count();
    assert_eq!(
      pool.descriptor_bytes(),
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
    assert!(pool.free_granules() * 10 > pool.granules() * 6);
    assert!((pool.longest_free_run() as usize) < span / GRANULE);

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
    assert_eq!(pool.longest_free_run(), pool.free_granules());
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
    assert_eq!(arena.pool().longest_free_run(), 1);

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

/// Of all free runs one alone begins where the block can begin, and it is as long as the block. The one beside it
/// lacks a granule.
fn the_only_aligned_place_is_found<A: Arena>() {
  const SIZE: usize = if cfg!(miri) { MIB / 2 } else { 2 * MIB };
  const COUNT: usize = SIZE / GRANULE;
  let arena = A::try_new(single_granules(4 * SIZE)).unwrap();
  let blocks = arena.fill(GRANULE);
  let place = blocks
    .iter()
    .position(|block| block.addr().is_multiple_of(SIZE))
    .unwrap();
  let addr = blocks[place].addr();
  let mut kept = Vec::new();
  for (i, block) in blocks.into_iter().enumerate() {
    let behind = i.wrapping_sub(place);
    if behind < 2 * COUNT && behind != COUNT {
      arena.free(block);
    } else {
      kept.push(block);
    }
  }

  let block = arena.alloc_aligned(SIZE, SIZE).expect("there is a place");
  assert_eq!(block.addr(), addr);
  assert!(arena.alloc_aligned(SIZE, SIZE).is_none());
  // The other run is as good as any for a smaller alignment.
  let other = arena.alloc(SIZE - GRANULE).unwrap();
  assert_eq!(other.addr(), addr + SIZE + GRANULE);
  for block in kept.into_iter().chain([block, other]) {
    arena.free(block);
  }
}

/// Fills an arena, and has the engine for small blocks take the second granule. Returns the block in the first one,
/// so many small blocks behind it, and the rest.
fn small_blocks_behind_a_large_one<A: Arena>(
  arena: &A,
  count: usize,
) -> (Block, Vec<Block>, Vec<Block>) {
  let mut rest = arena.fill(GRANULE);
  let (large, second) = (rest.remove(0), rest.remove(0));
  let behind = second.addr();
  assert_eq!(behind, large.addr() + GRANULE);
  arena.free(second);
  let small: Vec<Block> = (0..count).map(|_| arena.alloc(64).unwrap()).collect();
  assert!(small.iter().all(|block| block.addr() - behind < GRANULE));
  assert_eq!(arena.pool().free_granules(), 0);
  large.mark();
  (large, small, rest)
}

/// Nothing is free, but the granule behind a block is one that its engine keeps without need. To give it back does
/// not make a new place for the block, which can only grow where it is.
fn a_block_grows_into_what_an_engine_keeps<A: Arena>() {
  for in_use in [false, true] {
    let arena = A::try_new(single_granules(MIB)).unwrap();
    let (block, mut small, mut rest) = small_blocks_behind_a_large_one(&arena, 2);
    if in_use {
      rest.extend(small.pop());
    }
    for block in small {
      arena.free(block);
    }
    assert_eq!(arena.pool().free_granules(), 0);
    let _ = arena.take_diagnostics();

    let addr = block.addr();
    let grown = arena.enlarge(block, 2 * GRANULE);
    let diagnostics = arena.take_diagnostics();
    assert_eq!(grown.is_err(), in_use);
    assert_eq!(diagnostics.oom_events(), u64::from(in_use));
    let (Ok(block) | Err(block)) = grown;
    assert_eq!(block.addr(), addr);
    assert!(block.is_marked(GRANULE));
    if !in_use {
      assert_eq!(diagnostics.scavenge_calls(), 1);
      block.mark();
    }
    for block in rest.into_iter().chain([block]) {
      arena.free(block);
    }
    assert_eq!(arena.stats().total_live_allocs(), 0);
  }
}

/// The block behind another one is free, but only the pass over all shards finds that out.
fn a_block_grows_into_what_another_thread_has_freed<A: Arena + Sync>() {
  const SIZE: usize = 10 * KIB;
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let mut blocks = arena.fill(SIZE);
  let (block, behind) = (blocks.remove(0), blocks.remove(0));
  assert!(behind.addr() - block.addr() < SIZE + 64);
  block.mark();
  let addr = block.addr();
  thread::scope(|scope| scope.spawn(|| arena.free(behind)).join().unwrap());

  let grown = arena.enlarge(block, 2 * SIZE);
  let Ok(block) = grown else {
    panic!("the free block behind it is long enough");
  };
  assert_eq!(block.addr(), addr);
  assert!(block.is_marked(SIZE));
  for block in blocks.into_iter().chain([block]) {
    arena.free(block);
  }
}

/// A growth goes to the global allocator only if the block cannot stay where it is.
fn a_block_that_can_grow_does_not_leave_the_arena<A: Arena>() {
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let granules = arena.pool().free_granules() as usize;
  let mut rest: Vec<Block> = (0..granules)
    .map(|_| arena.alloc(GRANULE).unwrap())
    .collect();
  rest.sort_by_key(|block| block.ptr);
  let (block, second) = (rest.remove(0), rest.remove(0));
  arena.free(second);
  let small = arena.alloc(64).unwrap();
  assert_eq!(arena.pool().free_granules(), 0);
  arena.free(small);
  block.mark();
  let before = arena.stats().metrics().unwrap();

  let addr = block.addr();
  let grown = arena.enlarge(block, 2 * GRANULE).ok().unwrap();
  assert_eq!(grown.addr(), addr);
  assert!(grown.is_marked(GRANULE));
  let stats = arena.stats();
  assert_eq!(stats.fallback_live_allocs(), 0);
  let after = stats.metrics().unwrap();
  assert_eq!(after.in_place_grow_hits(), before.in_place_grow_hits() + 1);
  assert_eq!(after.realloc_count(), before.realloc_count() + 1);
  assert_eq!(
    after.live_returned_bytes(),
    before.live_returned_bytes() + GRANULE
  );

  // Its new neighbour is in use.
  let moved = arena.enlarge(grown, 3 * GRANULE).ok().unwrap();
  assert!(moved.is_marked(GRANULE));
  let stats = arena.stats();
  assert_eq!(stats.fallback_live_allocs(), 1);
  assert_eq!(
    stats.metrics().unwrap().in_place_grow_hits(),
    after.in_place_grow_hits()
  );
  for block in rest.into_iter().chain([moved]) {
    arena.free(block);
  }
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

/// An arena is full of blocks in chunks, and the first one has a chunk of its own. Each becomes shorter where it is,
/// at every alignment that its address suits. In the end nothing is left of any of them.
fn a_block_in_a_chunk_becomes_shorter_where_it_is<A: EpochArena>() {
  const SIZE: usize = 16 * KIB;
  const SHORT: usize = 1000;
  let epoch = EpochOptions::new()
    .with_chunk_size(2 * GRANULE)
    .with_initial_chunks(0);
  let opts = single_granules(MIB).with_epoch(epoch);
  let memory = opts.memory().with_zero_on_free(true);
  let arena = A::try_new(opts.with_memory(memory)).unwrap();
  let all = arena.pool().free_granules() as usize * GRANULE;
  let mut blocks = vec![arena.alloc_in_epoch(3 * GRANULE).unwrap()];
  blocks.extend(arena.fill_epoch(SIZE));
  assert_eq!(blocks.iter().map(|block| block.len).sum::<usize>(), all);

  let shorten = |(i, block): (usize, Block)| {
    // SAFETY: The block has that many bytes.
    unsafe { block.ptr.write_bytes(0xA5, block.len) };
    let addr = block.addr();
    let align = 1_usize << addr.trailing_zeros();
    // At twice this alignment it would need another place.
    let elsewhere = Layout::from_size_align(SHORT, 2 * align).unwrap();
    let Err(mut block) = arena.resize(block, elsewhere) else {
      panic!("the arena is full");
    };
    for size in [SIZE - 1, SHORT, SHORT] {
      let layout = Layout::from_size_align(size, align).unwrap();
      // Both views come to the same block.
      let resized = if i % 2 == 0 {
        arena.resize(block, layout)
      } else {
        arena.resize_in_epoch(block, layout)
      };
      block = resized.ok().expect("a shorter block fits where it is");
      assert_eq!((block.addr(), block.len), (addr, size));
    }
    // SAFETY: These bytes were written above.
    let bytes = unsafe { core::slice::from_raw_parts(block.ptr.as_ptr(), SHORT) };
    assert!(bytes.iter().all(|&byte| byte == 0xA5));
    block
  };
  let mut blocks: Vec<Block> = blocks.into_iter().enumerate().map(shorten).collect();
  // Nothing lies behind the last one, so what it has given up is free at once.
  blocks.push(arena.alloc_in_epoch(SIZE - SHORT).unwrap());

  for block in blocks {
    arena.free(block);
  }
  assert_eq!(arena.stats().total_live_allocs(), 0);
  let whole = arena.alloc_in_epoch(all).unwrap();
  // SAFETY: The blocks have covered the whole arena, and every byte of them was written.
  let bytes = unsafe { core::slice::from_raw_parts(whole.ptr.as_ptr(), all) };
  // The first 64 have been written again.
  let mut chunks = bytes[64..].chunks(KIB);
  assert!(chunks.all(|chunk| chunk == &[0_u8; KIB][..chunk.len()]));
  arena.free(whole);
}

/// The thread that makes a block shorter is not the one whose shard has its chunk. First there is room elsewhere, and
/// then the arena is full.
fn a_block_in_the_chunk_of_another_thread_becomes_shorter_there<A: EpochArena + Sync>() {
  const SIZE: usize = 16 * KIB;
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let all = arena.pool().free_granules() as usize * GRANULE;
  let shorten = |block: Block| {
    let addr = block.addr();
    block.mark_first(1000);
    let layout = Layout::from_size_align(1000, 8).unwrap();
    let block = resize_elsewhere(&arena, block, layout);
    let block = block.ok().expect("a shorter block fits where it is");
    assert_eq!(block.addr(), addr);
    assert!(block.is_marked(1000));
    block
  };
  let first = shorten(arena.alloc_in_epoch(SIZE).unwrap());
  let others: Vec<Block> = arena.fill_epoch(SIZE).into_iter().map(shorten).collect();
  assert_eq!((others.len() + 1) * SIZE, all);

  // The other thread frees them, too.
  let blocks = others.into_iter().chain([first]);
  thread::scope(|scope| {
    let other = scope.spawn(|| blocks.for_each(|block| arena.free(block)));
    other.join().unwrap();
  });
  assert_eq!(arena.stats().total_live_allocs(), 0);
  let whole = arena.alloc_in_epoch(all).unwrap();
  arena.free(whole);
}

/// A block that becomes shorter does not go to the global allocator, and it is counted as what it is. Only the last
/// one in the active chunk takes the cursor along.
fn a_block_that_becomes_shorter_does_not_leave_the_arena<A: EpochArena>() {
  const SIZE: usize = GRANULE / 2;
  const SHORT: usize = 1000;
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let granules = arena.pool().free_granules() as usize;
  let mut blocks: Vec<Block> = (0..2 * granules)
    .map(|_| arena.alloc_in_epoch(SIZE).unwrap())
    .collect();
  assert_eq!(arena.pool().free_granules(), 0);

  let last = blocks.len() - 1;
  for i in [0, last - 1, last] {
    let before = arena.stats().metrics().unwrap();
    let block = blocks.swap_remove(i);
    let addr = block.addr();
    let layout = Layout::from_size_align(SHORT, 8).unwrap();
    let block = arena.resize(block, layout).ok().unwrap();
    assert_eq!(block.addr(), addr);
    blocks.push(block);
    blocks.swap(i, last);

    let stats = arena.stats();
    assert_eq!(stats.fallback_live_allocs(), 0);
    let after = stats.metrics().unwrap();
    let returned = before.live_returned_bytes() - (SIZE - SHORT);
    assert_eq!(after.live_returned_bytes(), returned);
    assert_eq!(after.realloc_count(), before.realloc_count() + 1);
    assert_eq!(after.in_place_grow_hits(), before.in_place_grow_hits());
    let hits = before.tail_lifo_hits() + u64::from(i == last);
    assert_eq!(after.tail_lifo_hits(), hits);
  }
  for block in blocks {
    arena.free(block);
  }
  let stats = arena.stats();
  assert_eq!(stats.total_live_allocs(), 0);
  assert_eq!(stats.metrics().unwrap().live_returned_bytes(), 0);
}

/// Shrinks a vector of `0..len` to fit, and says whether it is still where it was.
fn stays(numbers: &mut Vec<u64, impl Allocator>) -> bool {
  let (before, len) = (numbers.as_ptr(), numbers.len());
  numbers.shrink_to_fit();
  assert_eq!(numbers.capacity(), len);
  assert!(numbers.iter().copied().eq(0..len as u64));
  numbers.as_ptr() == before
}

/// A vector is as long as eight ordinary chunks, and has one to itself. When it needs less than half of that, it
/// moves, and its chunk goes back at once. It stays only if nothing else has room for it.
fn a_long_vector_leaves_its_chunk_if_it_can<A: EpochArena>() {
  const LONG: usize = 8 * GRANULE / size_of::<u64>();
  let arena = A::try_new(single_granules(2 * MIB)).unwrap();
  let all = arena.pool().free_granules();
  let taken = || all - arena.pool().free_granules();
  let vector = |len: usize| {
    let mut numbers: Vec<u64, _> = Vec::with_capacity_in(LONG, arena.view());
    numbers.extend(0..len as u64);
    numbers
  };

  let mut half = vector(LONG / 2);
  assert!(stays(&mut half));
  assert_eq!(taken(), 8);
  drop(half);
  let mut less = vector(LONG / 2 - 1);
  assert!(!stays(&mut less));
  assert_eq!(taken(), 4);
  drop(less);
  let mut few = vector(3);
  assert!(!stays(&mut few));
  assert_eq!(taken(), 1);
  drop(few);

  let mut few = vector(3);
  let rest: Vec<Block> = (8..all)
    .map(|_| arena.alloc_in_epoch(GRANULE).unwrap())
    .collect();
  assert_eq!(taken(), all);
  assert!(stays(&mut few));
  assert_eq!(arena.stats().fallback_live_allocs(), 0);
  drop(few);
  for block in rest {
    arena.free(block);
  }
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

/// As before, but another thread makes the block shorter.
fn a_long_block_leaves_the_chunk_of_another_thread_if_it_can<A: EpochArena + Sync>() {
  const LONG: usize = 8 * GRANULE;
  let arena = A::try_new(single_granules(2 * MIB)).unwrap();
  let all = arena.pool().free_granules();
  let long = || arena.alloc_in_epoch(LONG).unwrap();
  let shorten = |block: Block, size: usize| {
    let addr = block.addr();
    block.mark_first(size);
    let layout = Layout::from_size_align(size, 8).unwrap();
    let block = resize_elsewhere(&arena, block, layout).ok().unwrap();
    assert!(block.is_marked(size));
    (block.addr() == addr, block)
  };

  let (stays, half) = shorten(long(), LONG / 2);
  assert!(stays);
  let (stays, short) = shorten(long(), 1000);
  assert!(!stays);
  // The shard gives the chunk back when it hears of that.
  arena.purge();
  assert_eq!(arena.pool().free_granules(), all - 8 - 1);
  arena.free(half);
  arena.free(short);
  arena.purge();

  let block = long();
  let rest: Vec<Block> = (8..all)
    .map(|_| arena.alloc_in_epoch(GRANULE).unwrap())
    .collect();
  let (stays, block) = shorten(block, 1000);
  assert!(stays);
  assert_eq!(arena.stats().fallback_live_allocs(), 0);
  for block in rest.into_iter().chain([block]) {
    arena.free(block);
  }
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

/// `Vec` has no way to report that it cannot become shorter. It ends the process.
fn a_vector_in_a_chunk_shrinks_to_fit<A: EpochArena>() {
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let mut numbers: Vec<u64, _> = Vec::with_capacity_in(1000, arena.view());
  numbers.extend(0..500);
  let mut rest = arena.fill_epoch(8 * KIB);
  rest.extend(arena.fill_epoch(KIB));

  numbers.shrink_to_fit();
  assert_eq!(numbers.capacity(), 500);
  assert!(numbers.iter().copied().eq(0..500));
  drop(numbers);
  for block in rest {
    arena.free(block);
  }
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

/// A block lies in the shard of one thread, and another one makes it larger. Only the memory behind it is free, or
/// the rest of its own slot.
fn a_block_of_another_thread_grows_where_it_is<A: Arena + Sync>() {
  const SIZE: usize = 10 * KIB;
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let small = arena.alloc(17).unwrap();
  let mut blocks = arena.fill(SIZE);
  let (block, behind) = (blocks.remove(0), blocks.remove(0));
  assert!(behind.addr() - block.addr() < SIZE + 64);
  arena.free(behind);
  for (block, size) in [(small, 20), (block, 2 * SIZE)] {
    let (addr, old) = (block.addr(), block.layout.size());
    block.mark();
    let layout = Layout::from_size_align(size, 8).unwrap();
    let Ok(block) = resize_elsewhere(&arena, block, layout) else {
      panic!("there is room for {size} bytes");
    };
    assert_eq!(block.addr(), addr);
    assert!(block.is_marked(old));
    block.mark();
    blocks.push(block);
  }
  for block in blocks {
    arena.free(block);
  }
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

/// Two blocks grow, one after the other, and each needs a pass that makes room behind it. The first pass has found
/// no new place, but it was not in vain, so the second block gets one as well.
fn a_pass_that_makes_room_behind_a_block_has_helped<A: Arena>() {
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let granules = arena.pool().free_granules() as usize;
  let mut blocks: Vec<Block> = (0..granules)
    .map(|_| arena.alloc(GRANULE).unwrap())
    .collect();
  blocks.sort_by_key(|block| block.ptr);
  let mut grown = Vec::new();
  let _ = arena.take_diagnostics();
  for _ in 0..2 {
    let (block, behind) = (blocks.remove(0), blocks.remove(0));
    arena.free(behind);
    arena.free(arena.alloc(64).unwrap());
    assert_eq!(arena.pool().free_granules(), 0);
    let addr = block.addr();
    let block = arena.enlarge(block, 2 * GRANULE).ok().unwrap();
    assert_eq!(arena.take_diagnostics().scavenge_calls(), 1);
    assert_eq!(block.addr(), addr);
    grown.push(block);
  }
  assert_eq!(arena.stats().fallback_live_allocs(), 0);
  for block in blocks.into_iter().chain(grown) {
    arena.free(block);
  }
}

/// One granule is free, at a place where the block can begin. A chunk that holds the block wherever the chunk begins
/// takes two.
fn a_short_chunk_begins_where_its_block_can<A: EpochArena>() {
  const ALIGN: usize = 2 * GRANULE;
  let epoch = EpochOptions::new()
    .with_chunk_size(4 * GRANULE)
    .with_initial_chunks(0);
  let arena = A::try_new(single_granules(MIB).with_epoch(epoch)).unwrap();
  let mut blocks = arena.fill(GRANULE);
  let place = blocks
    .iter()
    .position(|block| block.addr().is_multiple_of(ALIGN))
    .unwrap();
  let addr = blocks[place].addr();
  arena.free(blocks.remove(place));

  let layout = Layout::from_size_align(GRANULE, ALIGN).unwrap();
  let block = arena
    .alloc_layout_in_epoch(layout)
    .expect("the block fits into a chunk of one granule");
  assert_eq!(block.addr(), addr);
  assert_eq!(arena.stats().epoch().unwrap().short_chunks(), 1);
  assert!(arena.alloc_layout_in_epoch(layout).is_none());
  for block in blocks.into_iter().chain([block]) {
    arena.free(block);
  }
}

/// A chunk of the usual length need not have a place for the block, so it would get a chunk of its own. But the only
/// place that is left lies in the active chunk.
fn the_only_aligned_place_is_in_the_active_chunk<A: EpochArena>() {
  let layout = Layout::from_size_align(GRANULE, 2 * CHUNK).unwrap();
  assert!(is_oversize(layout));
  let epoch = EpochOptions::new()
    .with_chunk_size(CHUNK)
    .with_initial_chunks(0);
  let arena = A::try_new(single_granules(2 * MIB).with_epoch(epoch)).unwrap();
  let mut blocks = arena.fill(GRANULE);
  let place = (1..blocks.len() - 2)
    .find(|&i| blocks[i].addr().is_multiple_of(layout.align()))
    .unwrap();
  let addr = blocks[place].addr();
  let chunk = place - 1..place - 1 + CHUNK / GRANULE;
  blocks.drain(chunk).for_each(|block| arena.free(block));
  let first = arena.alloc_in_epoch(64).unwrap();
  assert_eq!(first.addr(), addr - GRANULE);
  assert_eq!(arena.pool().free_granules(), 0);

  let block = arena
    .alloc_layout_in_epoch(layout)
    .expect("there is a place behind the first block");
  assert_eq!(block.addr(), addr);
  assert_eq!(arena.stats().epoch().unwrap().owned_oversize_chunks(), 0);
  assert!(arena.alloc_layout_in_epoch(layout).is_none());
  for block in blocks.into_iter().chain([first, block]) {
    arena.free(block);
  }
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

/// Fills an arena with blocks that are a little too long for a slab class. After the first two, which are `first`
/// and one of 12 KiB at a multiple of 4 KiB, they are all alike. Returns these two, the others in the order of their
/// addresses, and what fills the gaps between them.
fn spans_of_blocks<A: Arena>(arena: &A, first: usize) -> (Block, Block, Vec<Block>, Vec<Block>) {
  let first = arena.alloc(first).unwrap();
  let aligned = arena.alloc_aligned(12 * KIB, 4 * KIB).unwrap();
  let others = arena.fill(8200);
  let gaps = [4 * KIB, KIB, 256, 64, 8].map(|size| arena.fill(size));
  (first, aligned, others, gaps.into_iter().flatten().collect())
}

/// More free blocks share a bin than the quick search looks at. The only one that is long enough is the last of
/// them.
fn the_last_search_looks_at_every_block_of_a_bin<A: Arena>() {
  const SIZE: usize = 8390;
  let arena = A::try_new(single_granules(2 * MIB)).unwrap();
  let (first, aligned, others, mut rest) = spans_of_blocks(&arena, SIZE);
  let addr = first.addr();
  arena.free(first);
  let mut free = 0;
  for (i, block) in others.into_iter().enumerate() {
    // No two of these are neighbours, and none is one of the first two blocks.
    if i % 2 == 1 {
      arena.free(block);
      free += 1;
    } else {
      rest.push(block);
    }
  }
  assert!(free > 64);

  let block = arena.alloc(SIZE).expect("one block is long enough");
  assert_eq!(block.addr(), addr);
  assert!(arena.alloc(SIZE).is_none());
  for block in rest.into_iter().chain([aligned, block]) {
    arena.free(block);
  }
}

/// A free block of 12 KiB would be too short for 9 KiB at this alignment if it began anywhere else. Its bin lies
/// between the two at which the quick search looks.
fn the_last_search_looks_at_every_bin_for_an_alignment<A: Arena>() {
  let arena = A::try_new(single_granules(MIB)).unwrap();
  let (first, aligned, others, rest) = spans_of_blocks(&arena, 8200);
  let addr = aligned.addr();
  arena.free(aligned);
  let block = arena
    .alloc_aligned(9 * KIB, 4 * KIB)
    .expect("the free block begins in the right place");
  assert_eq!(block.addr(), addr);
  for block in others.into_iter().chain(rest).chain([first, block]) {
    arena.free(block);
  }
}

struct Rng(u64);

impl Rng {
  fn next(&mut self) -> usize {
    self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = self.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    (z ^ (z >> 31)) as usize
  }
}

/// A TLSF block begins with a word, is a multiple of two words long, and has at least four.
const WORD: usize = size_of::<usize>();
const UNIT: usize = 2 * WORD;
const LEAST: usize = 4 * WORD;

/// The length of the TLSF block for so many bytes.
fn tlsf_len(size: usize) -> usize {
  (WORD + size).next_multiple_of(UNIT).max(LEAST)
}

/// Whether a free TLSF block has room for another one.
fn fits(gap: &Range<usize>, layout: Layout) -> bool {
  let first = gap.start + WORD;
  let mut addr = first.next_multiple_of(layout.align());
  // What is left in front of it has to be a block as well.
  if addr != first && addr - first < LEAST {
    addr = (first + LEAST).next_multiple_of(layout.align());
  }
  addr - WORD + tlsf_len(layout.size()) <= gap.end
}

/// The chunks of the epoch engine in the model: longer than a granule, so that there are short ones too, and shorter
/// than many a block.
const CHUNK: usize = 2 * GRANULE;

/// Whether a block gets a chunk of its own, because an ordinary one need not hold it.
fn is_oversize(layout: Layout) -> bool {
  layout.size() + layout.align().max(GRANULE) - GRANULE > CHUNK
}

/// Whether a block is so long that it has a chunk to itself, and would use less than half of it.
fn should_leave_chunk(old: Layout, size: usize) -> bool {
  old.size() > CHUNK && size < old.size() / 2
}

#[derive(Clone, Copy, PartialEq)]
enum Home {
  /// Granules of its own.
  Granules,
  /// A slot of a slab page.
  Page,
  /// A TLSF span, with other blocks.
  Span,
  /// A chunk of the epoch engine.
  Chunk,
}

struct Entry {
  block: Block,
  home: Home,
  /// Whether it lies in the shard of the other thread.
  elsewhere: bool,
  /// The granules that nobody else gets as long as the block is live.
  granules: Range<usize>,
}

/// What lies where in an arena. What an engine keeps without need counts as free.
struct Model {
  /// The address of the first granule.
  base: usize,
  /// How many blocks hold each granule.
  users: Vec<usize>,
  /// By the addresses of the blocks.
  entries: BTreeMap<usize, Entry>,
  /// The region, if it is one TLSF span without granules.
  span: Option<Range<usize>>,
  /// The granules of the active chunk, and where its last block ends. An engine can give up a chunk without a block.
  chunk: Option<(Range<usize>, usize)>,
  /// The granules in which another thread has blocks at hand.
  held: BTreeSet<usize>,
}

impl Model {
  fn new<A: Arena>(arena: &A) -> Self {
    let has_granules = arena.pool().granules() != 0;
    let all = if has_granules {
      arena.fill(GRANULE)
    } else {
      Vec::new()
    };
    let base = all.first().map_or(0, Block::addr);
    for (i, block) in all.iter().enumerate() {
      assert_eq!(block.addr(), base + i * GRANULE);
    }
    let users = vec![0; all.len()];
    for block in all {
      arena.free(block);
    }
    Self {
      base,
      users,
      entries: BTreeMap::new(),
      span: (!has_granules).then(|| arena.region()),
      chunk: None,
      held: BTreeSet::new(),
    }
  }

  fn is_free(&self, start: usize, count: usize) -> bool {
    let granules = self.users.get(start..start + count);
    granules.is_some_and(|granules| granules.iter().all(|&users| users == 0))
      && self.held.range(start..start + count).next().is_none()
  }

  /// Whether there are granules for a block alone. Tries every one of them by hand.
  fn has_run(&self, layout: Layout) -> bool {
    let count = layout.size().div_ceil(GRANULE);
    (0..self.users.len()).any(|start| {
      (self.base + start * GRANULE).is_multiple_of(layout.align()) && self.is_free(start, count)
    })
  }

  fn span_of(&self, addr: usize) -> Range<usize> {
    self.span.clone().unwrap_or_else(|| {
      let start = addr - (addr - self.base) % GRANULE;
      start..start + GRANULE
    })
  }

  /// The free blocks in the TLSF spans of one thread, which is what lies between its blocks there.
  fn gaps(&self, elsewhere: bool) -> Vec<Range<usize>> {
    let open = |span: Range<usize>| (span.start + UNIT - WORD, span.end - WORD);
    let mut gaps = Vec::new();
    let mut rest = self.span.clone().map(open);
    let of_the_thread = |entry: &&Entry| entry.home == Home::Span && entry.elsewhere == elsewhere;
    for entry in self.entries.values().filter(of_the_thread) {
      let addr = entry.block.addr();
      let (start, end) = match rest {
        Some((start, end)) if addr < end => (start, end),
        _ => {
          gaps.extend(rest.map(|(start, end)| start..end));
          open(self.span_of(addr))
        }
      };
      gaps.push(start..addr - WORD);
      rest = Some((addr + entry.block.len, end));
    }
    gaps.extend(rest.map(|(start, end)| start..end));
    gaps
  }

  /// Whether the pool or the TLSF engine of one thread has a place for a block.
  fn has_place(&self, layout: Layout, elsewhere: bool) -> bool {
    self.has_run(layout) || self.gaps(elsewhere).iter().any(|gap| fits(gap, layout))
  }

  /// Whether the pool or the active chunk has a place for a block.
  fn has_place_in_epoch(&self, layout: Layout) -> bool {
    let fits_into_chunk = self.chunk.as_ref().is_some_and(|(granules, end)| {
      end.next_multiple_of(layout.align()) + layout.size() <= self.base + granules.end * GRANULE
    });
    fits_into_chunk || self.has_run(layout)
  }

  /// Whether a block has room for more bytes where it is. Of one in a chunk, the model does not know.
  fn can_stay(&self, entry: &Entry, size: usize) -> bool {
    let addr = entry.block.addr();
    match entry.home {
      Home::Granules => {
        let more = size.div_ceil(GRANULE) - entry.granules.len();
        self.is_free(entry.granules.end, more)
      }
      Home::Page => size <= entry.block.len,
      Home::Span => {
        let next = self.entries.range(addr + 1..).next();
        let end = next.map_or(usize::MAX, |(&next, _)| next);
        addr + tlsf_len(size) <= end.min(self.span_of(addr).end)
      }
      Home::Chunk => false,
    }
  }

  fn insert(&mut self, entry: Entry) {
    let addr = entry.block.addr();
    let before = self.entries.range(..addr + entry.block.len).next_back();
    assert!(before.is_none_or(|(&before, entry)| before + entry.block.len <= addr));
    assert!(addr.is_multiple_of(entry.block.layout.align()));
    let granules = entry.granules.clone();
    assert!(entry.home != Home::Granules || self.is_free(granules.start, granules.len()));
    for users in &mut self.users[granules] {
      *users += 1;
    }
    entry.block.mark();
    self.entries.insert(addr, entry);
  }

  /// Enters a block that has a new place. If another one has lost its place for that, `forget_chunk` has to follow.
  fn add<A: Arena>(&mut self, arena: &A, block: Block, in_epoch: bool, elsewhere: bool) {
    let (addr, end) = (block.addr(), block.addr() + block.len);
    let in_active_chunk = self
      .chunk
      .as_ref()
      .is_some_and(|(granules, _)| granules.contains(&((addr - self.base) / GRANULE)));
    // The length of a slot is a multiple of two words, but for the shortest ones.
    let in_span = block.len % UNIT == WORD && block.len >= LEAST - WORD;
    let home = match block.len {
      _ if in_epoch => Home::Chunk,
      _ if self.span.is_some() || in_span => Home::Span,
      GRANULE.. => Home::Granules,
      _ => Home::Page,
    };
    let granules = if self.span.is_some() {
      0..0
    } else if in_epoch && (in_active_chunk || !is_oversize(block.layout)) {
      let epoch = arena.stats().epoch().unwrap();
      let start = end - epoch.active_cursor_bytes() - self.base;
      assert!(start.is_multiple_of(GRANULE));
      let granules = start / GRANULE..(start + epoch.active_capacity_bytes()) / GRANULE;
      self.chunk = Some((granules.clone(), end));
      granules
    } else {
      (addr - self.base) / GRANULE..(end - self.base).div_ceil(GRANULE)
    };
    self.insert(Entry {
      block,
      home,
      elsewhere,
      granules,
    });
  }

  /// Enters a block again that is where it was, with whatever length.
  fn put_back(&mut self, mut entry: Entry) {
    let len = entry.block.len;
    match (&entry.home, &mut self.chunk) {
      (Home::Granules, _) => entry.granules.end = entry.granules.start + len / GRANULE,
      (Home::Chunk, Some((granules, end))) if *granules == entry.granules => {
        *end = (*end).max(entry.block.addr() + len);
      }
      _ => {}
    }
    self.insert(entry);
  }

  /// Takes a block out. It may come back with `put_back`, and otherwise `forget_chunk` has to follow.
  fn take(&mut self, addr: usize) -> Entry {
    let entry = self.entries.remove(&addr).unwrap();
    assert!(entry.block.is_marked(entry.block.layout.size()));
    for users in &mut self.users[entry.granules.clone()] {
      *users -= 1;
    }
    // The cursor goes back with the last block of the chunk.
    if let Some((_, end)) = &mut self.chunk
      && *end == addr + entry.block.len
    {
      *end = addr;
    }
    entry
  }

  /// Forgets the active chunk if it has lost its last block.
  fn forget_chunk(&mut self) {
    let users = &self.users;
    self
      .chunk
      .take_if(|(granules, _)| users[granules.start] == 0);
  }

  /// The longest block in a chunk.
  fn longest_in_chunk(&self) -> Option<usize> {
    let in_chunks = self
      .entries
      .iter()
      .filter(|(_, entry)| entry.home == Home::Chunk);
    let longest = in_chunks.max_by_key(|(_, entry)| entry.block.len);
    longest.map(|(&addr, _)| addr)
  }

  fn pick(&self, n: usize) -> usize {
    *self.entries.keys().nth(n % self.entries.len()).unwrap()
  }
}

type Allocate<A> = fn(&A, Layout) -> Option<Block>;
type Resize<A> = fn(&A, Block, Layout) -> Result<Block, Block>;

/// What the thread of a [`Sleeper`] is asked for.
enum Ask {
  /// To allocate and free blocks of all small sizes, and to return those that stay live.
  Burst(u64),
  /// For the addresses of the blocks that it has at hand.
  AtHand,
}

/// A second thread, which sleeps until it is asked for something. The blocks that it has at hand then hold their pages.
struct Sleeper {
  asks: mpsc::Sender<Ask>,
  live: mpsc::Receiver<Vec<Block>>,
  at_hand: mpsc::Receiver<Vec<usize>>,
}

impl Sleeper {
  fn new<'scope, A: Arena + Sync>(scope: &'scope Scope<'scope, '_>, arena: &'scope A) -> Self {
    let (asks, asked) = mpsc::channel();
    let (send_live, live) = mpsc::channel();
    let (send_at_hand, at_hand) = mpsc::channel();
    scope.spawn(move || {
      let mut hand = Hand(BTreeMap::new());
      for ask in asked {
        match ask {
          Ask::Burst(seed) => send_live.send(hand.burst(arena, seed)).unwrap(),
          Ask::AtHand => send_at_hand.send(hand.look(arena)).unwrap(),
        }
      }
    });
    Self {
      asks,
      live,
      at_hand,
    }
  }

  fn burst(&self, seed: u64) -> Vec<Block> {
    self.asks.send(Ask::Burst(seed)).unwrap();
    self.live.recv().unwrap()
  }

  fn at_hand(&self) -> Vec<usize> {
    self.asks.send(Ask::AtHand).unwrap();
    self.at_hand.recv().unwrap()
  }
}

/// How many blocks of each size a thread has at hand. The arena tells only how many all threads have together, but
/// between two bursts nobody else changes that.
struct Hand(BTreeMap<usize, usize>);

/// How many blocks of a size the other thread allocates at once at most.
const BURST: usize = if cfg!(miri) { 20 } else { 80 };

impl Hand {
  fn of_all<A: Arena>(arena: &A) -> usize {
    arena.stats().slab().unwrap().cached_slots()
  }

  fn bytes_of_all<A: Arena>(arena: &A) -> usize {
    arena.stats().slab().unwrap().cached_slot_bytes()
  }

  fn burst<A: Arena>(&mut self, arena: &A, seed: u64) -> Vec<Block> {
    // Somebody can have asked for the blocks meanwhile. Then the first empty drawer would give all of them back.
    arena.purge();
    self.0.clear();
    let (slots, bytes) = (Self::of_all(arena), Self::bytes_of_all(arena));
    let mut rng = Rng(seed);
    let mut live = Vec::new();
    for size in [64, 256, 1024, 4096] {
      let mut taken: Vec<Block> = (0..rng.next() % BURST)
        .map_while(|_| arena.alloc(size))
        .collect();
      if rng.next().is_multiple_of(2) {
        taken.reverse();
      }
      for block in taken {
        if rng.next().is_multiple_of(60) {
          live.push(block);
        } else {
          arena.free(block);
        }
      }
      let count = Self::of_all(arena) - slots;
      // The other sizes are shorter. If there is nothing of them, a refused block has emptied their drawers.
      if Self::bytes_of_all(arena) - bytes == count * size {
        self.0.clear();
      }
      let of_others: usize = self.0.values().sum();
      self.0.insert(size, count - of_others);
    }
    live
  }

  /// Takes all blocks out, and puts them back in the same order. No drawer is found empty or full for that.
  fn look<A: Arena>(&self, arena: &A) -> Vec<usize> {
    let before = Self::of_all(arena);
    let sizes = self.0.iter();
    let taken: Vec<Block> = sizes
      .flat_map(|(&size, &count)| (0..count).map(move |_| arena.alloc(size).unwrap()))
      .collect();
    assert_eq!(Self::of_all(arena), before - taken.len());
    let at_hand = taken.iter().map(Block::addr).collect();
    taken.into_iter().rev().for_each(|block| arena.free(block));
    assert_eq!(Self::of_all(arena), before);
    at_hand
  }
}

/// Blocks of all kinds come, grow, become shorter and go at random. A model of the arena knows for each request whether
/// the pool or an engine of the caller has a place, at any alignment and with every cache empty.
///
/// `in_epoch` allocates through the epoch view, and makes blocks of all engines shorter there. `elsewhere` resizes a
/// block in another thread.
fn check_model<A: Arena>(in_epoch: Option<(Allocate<A>, Resize<A>)>, elsewhere: Option<Resize<A>>) {
  check_model_beside(in_epoch, elsewhere, |arena, check| check(arena, None));
}

/// Checks an arena, alone or beside another thread that has blocks at hand.
type Check<'a, A> = dyn FnMut(&A, Option<&Sleeper>) + 'a;

/// `beside` makes the check.
fn check_model_beside<A: Arena>(
  in_epoch: Option<(Allocate<A>, Resize<A>)>,
  elsewhere: Option<Resize<A>>,
  beside: fn(&A, &mut Check<'_, A>),
) {
  // In the smaller arena, most alignments ask for more granules than there are if a block may begin anywhere.
  let (lengths, states): (&[usize], usize) = if cfg!(miri) {
    (&[12], 40)
  } else {
    (&[12, 128], 50_000)
  };
  let epoch = EpochOptions::new()
    .with_chunk_size(CHUNK)
    .with_initial_chunks(0);
  for (seed, &length) in lengths.iter().enumerate() {
    let arena = A::try_new(single_granules(length * GRANULE).with_epoch(epoch)).unwrap();
    beside(&arena, &mut |arena, sleeper| {
      // The other thread shows what it has before each step, and that takes long.
      let states = if sleeper.is_some() {
        states / 5
      } else {
        states
      };
      run_model(
        arena,
        sleeper,
        in_epoch,
        elsewhere,
        length,
        states,
        seed as u64,
      );
    });
    assert_eq!(arena.stats().total_live_allocs(), 0);
  }
}

/// `check_model` for one arena.
fn run_model<A: Arena>(
  arena: &A,
  sleeper: Option<&Sleeper>,
  in_epoch: Option<(Allocate<A>, Resize<A>)>,
  elsewhere: Option<Resize<A>>,
  length: usize,
  states: usize,
  seed: u64,
) {
  let only_epoch = arena.stats().tlsf().is_none();
  let has_slab = arena.stats().slab().is_some();
  let mut model = Model::new(arena);
  // Without thread-locals, all threads share one shard.
  let sync = arena.stats().sync();
  let has_shards = sync.is_some_and(|sync| sync.active_shards() != 0);
  let mut rng = Rng(seed);
  let (mut refused, mut stayed, mut from_gaps) = (0, 0, 0);
  let (mut left, mut kept) = (0, 0);
  let (mut at_hand, mut held) = (0, 0);
  for state in 0..states {
    // The other thread sleeps from here on, and its pages are used. What it has at hand, it keeps for some requests.
    model.held.clear();
    if let Some(sleeper) = sleeper {
      if rng.next().is_multiple_of(4) {
        // Otherwise the arena is almost always full, and the other thread gets nothing.
        for _ in 0..model.entries.len().min(3) {
          let entry = model.take(model.pick(rng.next()));
          model.forget_chunk();
          arena.free(entry.block);
        }
        for block in sleeper.burst(rng.next() as u64) {
          model.add(arena, block, false, has_shards);
        }
      }
      for addr in sleeper.at_hand() {
        at_hand += 1;
        model.held.insert((addr - model.base) / GRANULE);
      }
      held += model.held.len();
    }
    let what = rng.next() % 16;
    if what < 10 {
      let (size, align) = match what {
        0..=4 => (
          (1 + rng.next() % (length / 3)) * GRANULE,
          GRANULE << (rng.next() % 6),
        ),
        5..=6 => (
          8 * KIB + 1 + rng.next() % (40 * KIB),
          8 << (rng.next() % 14),
        ),
        7 => (8 << (rng.next() % 10), 8),
        _ => (64 + rng.next() % (5 * GRANULE), 8 << (rng.next() % 17)),
      };
      let layout = Layout::from_size_align(size, align).unwrap();
      let view = in_epoch.filter(|_| what >= 8);
      let block = match view {
        Some((allocate, _)) => allocate(arena, layout),
        None => allocate_layout(arena, layout),
      };
      let through_epoch = view.is_some() || only_epoch;
      let has_place = if through_epoch {
        model.has_place_in_epoch(layout)
      } else {
        model.has_place(layout, false)
      };
      assert!(block.is_some() || !has_place, "{state}: {layout:?}");
      // A slab page can have a slot, and a chunk can have got room at its end. The model does not say.
      if !through_epoch && !(has_slab && size.max(align) <= 8 * KIB) {
        assert_eq!(block.is_some(), has_place, "{state}: {layout:?}");
        from_gaps += usize::from(has_place && !model.has_run(layout));
      }
      match block {
        Some(block) => model.add(arena, block, through_epoch, false),
        None => refused += 1,
      }
    } else if !model.entries.is_empty() {
      let addr = model.pick(rng.next());
      if what >= 13 {
        let entry = model.take(addr);
        model.forget_chunk();
        arena.free(entry.block);
        continue;
      }
      let shorter = rng.next().is_multiple_of(4);
      // Blocks that are longer than a chunk are rare in a full arena, and chance alone hardly ever finds one.
      let longest = model.longest_in_chunk();
      let longest = longest.filter(|_| shorter && rng.next().is_multiple_of(2));
      let addr = longest.unwrap_or(addr);
      let entry = &model.entries[&addr];
      let old = entry.block.layout;
      let size = match old.size() {
        size if shorter => match 1 + rng.next() % size {
          // Slots for other sizes can be as long as a TLSF block, and `add` could not tell them apart.
          size @ ..64 => 1_usize << size.ilog2(),
          size => size,
        },
        size if entry.home == Home::Granules => size + (1 + rng.next() % 3) * GRANULE,
        size @ ..=8192 => 2 * size,
        size => size + 1 + rng.next() % (16 * KIB),
      };
      let layout = Layout::from_size_align(size, old.align()).unwrap();
      let other = elsewhere.filter(|_| rng.next().is_multiple_of(2));
      let view = in_epoch.filter(|_| shorter && rng.next().is_multiple_of(2));
      let is_elsewhere = other.is_some() && has_shards;
      let can_stay = shorter || model.can_stay(entry, size);
      let through_epoch = view.is_some() || only_epoch;
      let has_place = if through_epoch {
        model.has_place_in_epoch(layout)
      } else {
        model.has_place(layout, is_elsewhere)
      };
      let mut entry = model.take(addr);
      let common = size.min(old.size());
      entry.block.mark_first(common);
      let resize = other.or(view.map(|(_, resize)| resize));
      let resized = resize.unwrap_or(A::resize)(arena, entry.block, layout);
      assert!(
        resized.is_ok() || !(can_stay || has_place),
        "{state}: {old:?} to {size}, {can_stay}, {has_place}"
      );
      refused += usize::from(resized.is_err());
      let (Ok(block) | Err(block)) = resized;
      assert!(block.is_marked(common));
      if shorter && entry.home == Home::Chunk {
        let moved = block.addr() != addr;
        let should_move = should_leave_chunk(old, size);
        assert!(!moved || should_move, "{state}: {old:?} to {size}");
        // The model does not know of every slot of a slab page, so it can have moved without a place as well.
        assert!(
          moved || !should_move || !has_place,
          "{state}: {old:?} to {size}"
        );
        left += usize::from(moved);
        kept += usize::from(should_move && !moved);
      }
      if block.addr() == addr {
        stayed += usize::from(!shorter && block.layout.size() == size);
        entry.block = block;
        model.put_back(entry);
      } else {
        model.add(arena, block, through_epoch, is_elsewhere);
        model.forget_chunk();
      }
    }
  }
  // Each of these has to happen now and then.
  assert!(cfg!(miri) || refused > states / 4);
  // Beside another thread, there is hardly ever room between two blocks when no granule is free.
  let (stayed, from_gaps) = match sleeper {
    Some(_) => (10 * stayed, usize::MAX),
    None => (stayed, from_gaps),
  };
  assert!(cfg!(miri) || only_epoch || stayed.min(from_gaps) > states / 100);
  assert!(cfg!(miri) || !only_epoch || left.min(kept) > 0);
  let sleeps = sleeper.is_some() && has_shards;
  assert!(
    !sleeps || at_hand.min(held) > states / 10,
    "{at_hand}, {held}"
  );
  for (_, entry) in model.entries {
    arena.free(entry.block);
  }
}

fn a_model_agrees_with_every_refusal<A: Arena>() {
  check_model::<A>(None, None);
}

fn a_model_agrees_through_the_epoch_view<A: EpochArena>() {
  check_model::<A>(Some((A::alloc_layout_in_epoch, A::resize_in_epoch)), None);
}

fn a_model_agrees_with_two_threads<A: Arena + Sync>() {
  check_model::<A>(None, Some(resize_elsewhere::<A>));
}

/// A shared arena refuses only what it cannot hold beside the blocks that other threads keep at hand, and the pages
/// that these blocks lie in.
fn a_model_agrees_beside_a_thread_that_sleeps<A: Arena + Sync>() {
  check_model_beside::<A>(None, None, |arena, check| {
    thread::scope(|scope| {
      let sleeper = Sleeper::new(scope, arena);
      check(arena, Some(&sleeper));
    });
  });
}
