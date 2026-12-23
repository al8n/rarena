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
  ArenaStats, BackingKind, InitError, LocalHybridArena, LocalSlabTlsfArena, LocalTlsfEpochArena,
  MemoryOptions, Options, PoolStats, PurgeMode, SyncHybridArena, SyncSlabTlsfArena, SyncTlsfArena,
  SyncTlsfEpochArena,
};

const KIB: usize = 1 << 10;
const MIB: usize = 1 << 20;
const GRANULE: usize = 64 * KIB;

/// What the tests need of an arena, local or shared.
trait Arena: Allocator + Sized {
  fn try_new(opts: Options) -> Result<Self, InitError>;
  fn stats(&self) -> ArenaStats;
  fn purge(&self);

  fn pool(&self) -> PoolStats {
    self.stats().pool()
  }

  fn alloc(&self, size: usize) -> Option<Block> {
    self.alloc_aligned(size, 8)
  }

  fn alloc_aligned(&self, size: usize, align: usize) -> Option<Block> {
    let layout = Layout::from_size_align(size, align).unwrap();
    let ptr = self.allocate(layout).ok()?.cast();
    Some(Block { ptr, layout })
  }

  fn free(&self, block: Block) {
    // SAFETY: `alloc` has allocated the block here, and a `Block` can be given away only once.
    unsafe { self.deallocate(block.ptr, block.layout) };
  }
}

struct Block {
  ptr: NonNull<u8>,
  layout: Layout,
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

impl_arena!(
  LocalSlabTlsfArena => fallible,
  LocalTlsfEpochArena => fallible,
  LocalHybridArena => fallible,
  SyncTlsfArena => infallible,
  SyncSlabTlsfArena => infallible,
  SyncTlsfEpochArena => infallible,
  SyncHybridArena => infallible,
);

/// Runs each function as a test for each of the arenas.
macro_rules! test_each {
  ([$($module:ident: $arena:ident),+ $(,)?] $tests:tt) => {
    $(test_each!(@ $module $arena $tests);)+
  };
  (@ $module:ident $arena:ident { $($(#[$attr:meta])* $test:ident),+ $(,)? }) => {
    mod $module {
      $(
        #[test]
        $(#[$attr])*
        fn $test() {
          super::$test::<super::$arena<'static>>();
        }
      )+
    }
  };
}

test_each!([
  local_slab_tlsf: LocalSlabTlsfArena,
  local_tlsf_epoch: LocalTlsfEpochArena,
  local_hybrid: LocalHybridArena,
  shared_tlsf: SyncTlsfArena,
  shared_slab_tlsf: SyncSlabTlsfArena,
  shared_tlsf_epoch: SyncTlsfEpochArena,
  shared_hybrid: SyncHybridArena,
] {
  #[cfg_attr(miri, ignore = "touches the metadata of 256 MiB")]
  descriptors_never_split_the_pool,
});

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
  for capacity in [64 * MIB, 256 * MIB] {
    let arena = A::try_new(options(capacity)).unwrap();
    let large = arena.alloc(capacity / 2 - 2 * MIB).unwrap();
    let small = arena.alloc(64).unwrap();
    arena.free(large);
    arena.free(small);
    arena.purge();

    let pool = arena.pool();
    assert_eq!(pool.largest_free_span_granules(), pool.free_granules());
    let descriptors = pool.internal_meta_active_bytes() / GRANULE;
    let engines = [
      arena.stats().slab().is_some(),
      arena.stats().tlsf().is_some(),
      arena.stats().epoch().is_some(),
    ];
    let engines = engines.into_iter().filter(|&there| there).count();
    assert_eq!(descriptors, engines * capacity.div_ceil(64 * MIB));

    let most = arena.alloc(capacity / 8 * 5).unwrap();
    arena.free(most);
  }
}
