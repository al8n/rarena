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

  /// Makes a block larger. If the arena refuses, the block comes back as it was.
  fn enlarge(&self, block: Block, size: usize) -> Result<Block, Block> {
    let layout = Layout::from_size_align(size, block.layout.align()).unwrap();
    // SAFETY: The block came from this arena, and `size` is no less than its own.
    match unsafe { self.grow(block.ptr, block.layout, layout) } {
      Ok(ptr) => Ok(Block {
        ptr: ptr.cast(),
        layout,
      }),
      Err(_) => Err(block),
    }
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
  fn alloc_layout_in_epoch(&self, layout: Layout) -> Option<Block>;

  fn alloc_in_epoch(&self, size: usize) -> Option<Block> {
    self.alloc_layout_in_epoch(Layout::from_size_align(size, 8).unwrap())
  }
}

struct Block {
  ptr: NonNull<u8>,
  layout: Layout,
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
    for end in self.ends(self.layout.size()) {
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
  let block = allocator.allocate(layout).ok()?.cast::<u8>();
  // SAFETY: The block has that many bytes, and nobody else knows it.
  unsafe { block.as_ptr().write_bytes(0x5A, layout.size().min(64)) };
  Some(Block { ptr: block, layout })
}

/// `enlarge` in a thread that has allocated nothing in the arena.
fn enlarge_elsewhere<A: Arena + Sync>(
  arena: &A,
  block: Block,
  size: usize,
) -> Result<Block, Block> {
  thread::scope(|scope| {
    let other = scope.spawn(|| arena.enlarge(block, size));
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
      fn alloc_layout_in_epoch(&self, layout: Layout) -> Option<Block> {
        allocate_layout(&$name::epoch(self), layout)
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
  a_pass_that_makes_room_behind_a_block_has_helped:
    shared SyncFallbackArena;
  a_short_chunk_begins_where_its_block_can:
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
    local_epoch LocalEpochArena,
    local_slab_tlsf LocalSlabTlsfArena,
    local_tlsf_epoch LocalTlsfEpochArena,
    local_hybrid LocalHybridArena,
    shared_epoch SyncEpochArena,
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
    let Ok(block) = enlarge_elsewhere(&arena, block, size) else {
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

/// How many blocks each granule has. What an engine keeps without a block counts as free.
struct Model {
  base: usize,
  users: Vec<usize>,
}

impl Model {
  /// The granules in which a block lies.
  fn granules(&mut self, block: &Block) -> &mut [usize] {
    let start = (block.addr() - self.base) / GRANULE;
    let end = (block.addr() + block.layout.size() - self.base).div_ceil(GRANULE);
    &mut self.users[start..end]
  }

  fn add(&mut self, block: &Block) {
    for users in self.granules(block) {
      *users += 1;
    }
  }

  fn remove(&mut self, block: &Block) {
    for users in self.granules(block) {
      *users -= 1;
    }
  }

  fn is_free(&self, start: usize, count: usize) -> bool {
    let granules = self.users.get(start..start + count);
    granules.is_some_and(|granules| granules.iter().all(|&users| users == 0))
  }

  /// Tries every granule by hand.
  fn has_place(&self, layout: Layout) -> bool {
    let count = layout.size() / GRANULE;
    (0..self.users.len()).any(|start| {
      (self.base + start * GRANULE).is_multiple_of(layout.align()) && self.is_free(start, count)
    })
  }
}

/// Blocks of whole granules and small ones come, grow and go at random. A model of the arena knows for each request
/// whether there is a place, at any alignment and with every cache empty.
fn a_model_agrees_with_every_refusal<A: Arena>() {
  // In the smallest arena, most alignments ask for more granules than there are if a block may begin anywhere.
  let (lengths, states) = if cfg!(miri) {
    ([10, 20], 40)
  } else {
    ([10, 128], 50_000)
  };
  for (seed, length) in lengths.into_iter().enumerate() {
    let arena = A::try_new(single_granules(length * GRANULE)).unwrap();
    let all = arena.fill(GRANULE);
    let mut model = Model {
      base: all[0].addr(),
      users: vec![0; all.len()],
    };
    assert_eq!(
      all.last().unwrap().addr(),
      model.base + (all.len() - 1) * GRANULE
    );
    for block in all {
      arena.free(block);
    }

    let has_tlsf = arena.stats().tlsf().is_some();
    let mut rng = Rng(seed as u64);
    let mut blocks: Vec<Block> = Vec::new();
    let (mut found, mut refused) = (0, 0);
    for state in 0..states {
      let what = rng.next() % 8;
      if what < 4 {
        let layout = Layout::from_size_align(
          (1 + rng.next() % (length / 3)) * GRANULE,
          GRANULE << (rng.next() % 6),
        )
        .unwrap();
        let block = allocate_layout(&arena, layout);
        assert_eq!(
          block.is_some(),
          model.has_place(layout),
          "{state}: {layout:?}"
        );
        if let Some(block) = block {
          assert!(block.addr().is_multiple_of(layout.align()));
          assert!(model.granules(&block).iter().all(|&users| users == 0));
          model.add(&block);
          blocks.push(block);
          found += 1;
        } else {
          refused += 1;
        }
      } else if what == 4 {
        match arena.alloc(1 << (3 + rng.next() % 12)) {
          Some(block) => {
            model.add(&block);
            blocks.push(block);
          }
          None => assert!(!model.has_place(Layout::from_size_align(GRANULE, 8).unwrap())),
        }
      } else if !blocks.is_empty() {
        let at = rng.next() % blocks.len();
        let block = blocks.swap_remove(at);
        let size = block.layout.size();
        if what == 5 && has_tlsf && size >= GRANULE {
          let more = 1 + rng.next() % 3;
          let layout =
            Layout::from_size_align(size + more * GRANULE, block.layout.align()).unwrap();
          let behind = (block.addr() + size - model.base) / GRANULE;
          let possible = model.is_free(behind, more) || model.has_place(layout);
          model.remove(&block);
          let grown = arena.enlarge(block, layout.size());
          assert_eq!(grown.is_ok(), possible, "{state}: to {layout:?}");
          let (Ok(block) | Err(block)) = grown;
          assert!(model.granules(&block).iter().all(|&users| users == 0));
          model.add(&block);
          blocks.push(block);
        } else {
          model.remove(&block);
          arena.free(block);
        }
      }
    }
    assert!(cfg!(miri) || (found > states / 50 && refused > states / 50));
    for block in blocks {
      arena.free(block);
    }
    assert_eq!(arena.stats().total_live_allocs(), 0);
  }
}
