#![cfg(all(
  feature = "arena",
  feature = "std",
  not(target_family = "wasm"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! Each thread of a shared arena keeps the blocks of small sizes that it has freed last at hand. The others see it in
//! the statistics, and in one more way: the pages of these blocks are not free for them.
//!
//! Where a thread has no shard of its own, because the target has no thread-local storage that the arena can use,
//! none keeps anything, and there is nothing to test.

use core::{
  alloc::{Allocator, Layout},
  cell::Cell,
  mem::MaybeUninit,
  ptr::NonNull,
  sync::atomic::{AtomicUsize, Ordering},
};
use std::{
  collections::BTreeSet,
  sync::{Arc, RwLock, mpsc},
  thread,
};

use rarena_allocator::arena::{
  Arena as SharedArena, ArenaOptions, BackingKind, Config, EpochOptions, Hybrid, MemoryOptions,
  PurgeMode, Slab, SlabStats, SlabTlsf, SyncOptions, TlsfOptions, losses,
};

mod support;

use support::config::{ClassList, Classes, Detailed, Pages4K};

type Arena<C> = SharedArena<'static, C>;

fn memory(capacity: usize) -> MemoryOptions {
  MemoryOptions::new()
    .with_backing(BackingKind::AlignedHeap)
    .with_virtual_capacity(capacity)
}

/// No engine takes memory of the pool before it needs some.
fn options(capacity: usize) -> ArenaOptions {
  support::leave_low_addresses();
  ArenaOptions::new()
    .with_memory(memory(capacity))
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(0),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(4096),
    )
    .with_sync(SyncOptions::new().with_max_shards(8))
}

fn layout(size: usize) -> Layout {
  Layout::from_size_align(size, 8).unwrap()
}

fn slab<C: Config>(arena: &Arena<C>) -> SlabStats {
  arena.stats().slab().unwrap()
}

/// Whether a thread of this target can have a shard.
fn has_shards() -> bool {
  static ANSWER: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
  *ANSWER.get_or_init(|| {
    let arena = Arena::<Pages4K<Slab>>::try_new(options(64 << 10)).unwrap();
    free(&arena, block(&arena, 64));
    arena.stats().sync().unwrap().active_shards() == 1
  })
}

/// A block that knows its length, and has a byte of its own at both ends.
#[derive(Debug, PartialEq)]
struct Block {
  ptr: NonNull<u8>,
  size: usize,
  tag: u8,
}

// SAFETY: The memory of a block belongs to whoever has the block.
unsafe impl Send for Block {}

impl Block {
  fn new(ptr: NonNull<u8>, size: usize, tag: u8) -> Self {
    // SAFETY: Each caller has just got the block, and it has this size.
    unsafe {
      ptr.write(tag);
      ptr.add(size - 1).write(tag);
    }
    Self { ptr, size, tag }
  }

  fn addr(&self) -> usize {
    self.ptr.addr().get()
  }

  fn check(&self) {
    // SAFETY: The block is live, and `new` has written both bytes.
    let ends = unsafe { [self.ptr.read(), self.ptr.add(self.size - 1).read()] };
    assert_eq!(ends, [self.tag; 2], "somebody else has written here");
  }
}

fn try_block(arena: &impl Allocator, size: usize) -> Option<Block> {
  let block = arena.allocate(layout(size)).ok()?;
  Some(Block::new(
    block.cast(),
    size,
    block.addr().get().count_ones() as u8,
  ))
}

fn block(arena: &impl Allocator, size: usize) -> Block {
  try_block(arena, size).unwrap()
}

fn blocks(arena: &impl Allocator, size: usize, count: usize) -> Vec<Block> {
  (0..count).map(|_| block(arena, size)).collect()
}

fn free(arena: &impl Allocator, block: Block) {
  block.check();
  // SAFETY: The block is live, and it goes with the call.
  unsafe { arena.deallocate(block.ptr, layout(block.size)) };
}

fn free_all(arena: &impl Allocator, blocks: impl IntoIterator<Item = Block>) {
  blocks.into_iter().for_each(|block| free(arena, block));
}

type Job<'scope> = Box<dyn FnOnce() + Send + 'scope>;

/// A thread that does what it is told, and sleeps in between.
struct Worker<'scope> {
  jobs: mpsc::Sender<Job<'scope>>,
  thread: thread::ScopedJoinHandle<'scope, ()>,
}

impl<'scope> Worker<'scope> {
  fn new(scope: &'scope thread::Scope<'scope, '_>) -> Self {
    let (jobs, todo) = mpsc::channel::<Job<'scope>>();
    let thread = scope.spawn(move || todo.into_iter().for_each(|job| job()));
    Self { jobs, thread }
  }

  /// Waits until the job is done.
  fn run<T: Send + 'scope>(&self, job: impl FnOnce() -> T + Send + 'scope) -> T {
    let (send, result) = mpsc::channel();
    let job = move || send.send(job()).unwrap();
    self.jobs.send(Box::new(job)).unwrap();
    result.recv().expect("the thread has panicked")
  }

  /// Ends the thread, and waits until all of its thread-local storage is gone.
  fn end(self) {
    drop(self.jobs);
    self.thread.join().unwrap();
  }
}

#[test]
fn a_thread_gets_the_block_that_it_has_freed_last() {
  struct UpTo16K;
  impl ClassList for UpTo16K {
    const SIZES: &'static [usize] = &[48, 64, 1024, 16_384];
  }

  fn check<C: Config>() {
    let arena = Arena::<C>::try_new(options(2 << 20)).unwrap();
    // One that needs no search for its class, one with a larger alignment, and one that is long.
    for (freed, asked) in [
      (layout(40), layout(48)),
      (Layout::from_size_align(60, 64).unwrap(), layout(50)),
      (layout(50), Layout::from_size_align(10, 64).unwrap()),
      (layout(16_000), layout(9_000)),
    ] {
      let [first, second] = [(); 2].map(|()| arena.allocate(freed).unwrap());
      let before = slab(&arena);
      assert_eq!((before.live_slots(), before.cached_slots()), (2, 0));
      // SAFETY: Both blocks are live with this layout.
      unsafe {
        arena.deallocate(first.cast(), freed);
        arena.deallocate(second.cast(), freed);
      }
      let after = slab(&arena);
      assert_eq!((after.live_slots(), after.live_slot_bytes()), (0, 0));
      assert_eq!(after.cached_slots(), 2);
      assert_eq!(after.cached_slot_bytes(), 2 * first.len());
      assert_eq!(arena.stats().region_live_allocs(), 0);

      let again = [(); 2].map(|()| arena.allocate(asked).unwrap());
      assert_eq!(again, [second, first]);
      for block in again {
        // SAFETY: As above.
        unsafe { arena.deallocate(block.cast(), asked) };
      }
      arena.purge(PurgeMode::ToPool);
      assert_eq!(slab(&arena).cached_slots(), 0);
    }
  }
  if has_shards() {
    check::<Classes<Slab, UpTo16K>>();
    check::<Classes<Hybrid, UpTo16K>>();
  }
}

#[test]
fn a_thread_that_ends_leaves_its_blocks_to_the_next_one() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<Slab>>::try_new(options(256 << 10)).unwrap();
  let arena = &arena;
  thread::scope(|scope| {
    let first = Worker::new(scope);
    let last = first.run(|| {
      let blocks = blocks(arena, 64, 10);
      let last = blocks.last().unwrap().addr();
      free_all(arena, blocks);
      last
    });
    let at_hand = slab(arena).cached_slots();
    assert!(at_hand >= 10);
    first.end();
    let sync = arena.stats().sync().unwrap();
    assert_eq!((sync.active_shards(), sync.abandoned_shards()), (0, 1));
    assert_eq!(slab(arena).cached_slots(), at_hand);

    let second = Worker::new(scope);
    let addr = second.run(|| {
      let block = block(arena, 64);
      let addr = block.addr();
      free(arena, block);
      addr
    });
    assert_eq!(addr, last);
    let sync = arena.stats().sync().unwrap();
    assert_eq!((sync.active_shards(), sync.abandoned_shards()), (1, 0));
    assert_eq!(slab(arena).cached_slots(), at_hand);
  });
}

/// A thread gives its shard up when its thread-local storage goes. What is dropped after that can still allocate, but
/// not out of the drawers. They can be those of the next thread already.
#[test]
fn a_thread_that_ends_can_still_allocate() {
  type Shared = Arc<Arena<Pages4K<Slab>>>;

  static AT_THE_END: AtomicUsize = AtomicUsize::new(0);

  struct AtTheEnd(Shared);

  impl Drop for AtTheEnd {
    fn drop(&mut self) {
      free_all(&*self.0, blocks(&*self.0, 64, 5));
      AT_THE_END.fetch_add(1, Ordering::Relaxed);
    }
  }

  // Nobody says in which order they go. So one of them is older than what the arena keeps there, and one is younger.
  thread_local! {
    static BEFORE: Cell<Option<AtTheEnd>> = const { Cell::new(None) };
    static AFTER: Cell<Option<AtTheEnd>> = const { Cell::new(None) };
  }

  let sync = SyncOptions::new().with_max_shards(1);
  let opts = options(256 << 10).with_sync(sync);
  let arena: Shared = Arc::new(Arena::try_new(opts).unwrap());
  let rounds = if cfg!(miri) { 5 } else { 100 };
  for _ in 0..rounds {
    let ends = Arc::clone(&arena);
    let ends = thread::spawn(move || {
      BEFORE.set(Some(AtTheEnd(Arc::clone(&ends))));
      free_all(&*ends, blocks(&*ends, 64, 5));
      AFTER.set(Some(AtTheEnd(ends)));
    });
    let next = Arc::clone(&arena);
    let next = thread::spawn(move || {
      for _ in 0..20 {
        free_all(&*next, blocks(&*next, 64, 5));
      }
    });
    ends.join().unwrap();
    next.join().unwrap();
  }
  assert_eq!(AT_THE_END.load(Ordering::Relaxed), 2 * rounds);
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// The blocks of this thread and of those that have ended go back at once. One that runs gives its own back when a
/// drawer of it is empty or full.
#[test]
fn a_purge_asks_the_other_threads() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<Slab>>::try_new(options(256 << 10)).unwrap();
  let fresh = arena.stats().pool().free_granules();
  let arena = &arena;
  let fill = move || {
    for size in [16, 64, 256] {
      free_all(arena, blocks(arena, size, 6));
    }
  };
  thread::scope(|scope| {
    let sleeps = Worker::new(scope);
    let ends = Worker::new(scope);
    sleeps.run(fill);
    let of_the_sleeper = slab(arena).cached_slots();
    assert!(of_the_sleeper >= 18);
    ends.run(fill);
    // This thread takes a shard of its own as long as the others have theirs.
    fill();
    ends.end();
    assert_eq!(slab(arena).cached_slots(), 3 * of_the_sleeper);

    arena.purge(PurgeMode::ToPool);
    assert_eq!(slab(arena).cached_slots(), of_the_sleeper);
    assert_eq!(arena.stats().pool().free_granules(), fresh - 3);
    // It finds blocks at hand, so it does not ask whether anybody wants them.
    sleeps.run(move || free(arena, block(arena, 64)));
    assert_eq!(slab(arena).cached_slots(), of_the_sleeper);
    // It has none of this size.
    sleeps.run(move || free(arena, block(arena, 1024)));
    assert_eq!(slab(arena).cached_slots(), 0);
    sleeps.end();
  });
  arena.purge(PurgeMode::ToPool);
  assert_eq!(arena.stats().pool().free_granules(), fresh);
}

/// How many blocks a drawer of `size`-byte slots holds at most.
const fn drawer_places(size: usize) -> usize {
  let max_by_bytes = 65536 / size;
  let target = 16384 / size;
  let desired = if target > 256 {
    256
  } else if target < 64 {
    64
  } else {
    target
  };
  if max_by_bytes < desired {
    max_by_bytes
  } else {
    desired
  }
}

/// How many blocks a 128-byte drawer holds at most.
const PLACES: usize = drawer_places(128);

/// Fills as many pages with blocks of 128 bytes as a drawer has places, and frees them so that each one that stays at
/// hand lies in a page of its own. Returns how many there are.
fn one_in_each_page<C: Config>(arena: &Arena<C>) -> usize {
  let before = slab(arena).cached_slots();
  let mut taken = blocks(arena, 128, PLACES * (4096 / 128));
  taken.sort_by_key(Block::addr);
  let (last, others): (Vec<_>, Vec<_>) = taken
    .into_iter()
    .partition(|block| block.addr().is_multiple_of(4096));
  assert_eq!(last.len(), PLACES);
  free_all(arena, others);
  // A full drawer gives its older half back. So at least half of these stay, and nothing else does.
  free_all(arena, last);
  let held = slab(arena).cached_slots() - before;
  assert!((PLACES / 2..=PLACES).contains(&held));
  held
}

/// A pass looks at one shard after the other. The blocks that an ended thread had at hand can belong to a shard in
/// front of its own.
#[test]
fn a_pass_finds_the_blocks_that_an_ended_thread_had_of_another() {
  let arena = Arena::<Pages4K<SlabTlsf>>::try_new(options(20 * 4096)).unwrap();
  let all = arena.stats().pool().free_granules() as usize;
  // This thread has a shard, so it does not take that of the one that ends.
  free(&arena, block(&arena, 1024));
  arena.purge(PurgeMode::ToPool);
  let arena = &arena;
  thread::scope(|scope| {
    let [first, second] = [(); 2].map(|()| Worker::new(scope));
    let taken = first.run(move || {
      let taken = blocks(arena, 128, 20);
      arena.purge(PurgeMode::ToPool);
      taken
    });
    second.run(move || {
      free(arena, block(arena, 1024));
      arena.purge(PurgeMode::ToPool);
      free_all(arena, taken);
    });
    if has_shards() {
      assert_eq!(slab(arena).cached_slots(), 20);
    }
    second.end();
    let filled: Vec<Block> = std::iter::from_fn(|| try_block(arena, 4096)).collect();
    assert_eq!(filled.len(), all);
    free_all(arena, filled);
  });
}

/// The worst that can be: each block at hand lies in a page of its own, and its thread sleeps. The arena refuses only
/// what it cannot hold beside these pages.
#[test]
fn an_arena_holds_all_but_the_pages_of_blocks_at_hand() {
  fn check<C: Config>(sleepers: usize) {
    let arena = Arena::<C>::try_new(options((sleepers + 2) * PLACES * 4096)).unwrap();
    let all = arena.stats().pool().free_granules();
    let arena = &arena;
    thread::scope(|scope| {
      let workers: Vec<_> = (0..sleepers).map(|_| Worker::new(scope)).collect();
      let held: usize = workers
        .iter()
        .map(|worker| worker.run(move || one_in_each_page(arena)))
        .sum();
      assert_eq!(slab(arena).cached_slots(), held);

      let fill = || std::iter::from_fn(|| try_block(arena, 4096)).collect::<Vec<_>>();
      let beside = fill();
      assert_eq!(beside.len(), all as usize - held);
      assert_eq!(slab(arena).cached_slots(), held);
      // One that wakes up and needs something gives everything back.
      for worker in workers {
        worker.run(move || {
          assert!(try_block(arena, 1024).is_none_or(|block| {
            free(arena, block);
            true
          }))
        });
        worker.end();
      }
      let rest = fill();
      assert_eq!(beside.len() + rest.len(), all as usize);
      free_all(arena, beside.into_iter().chain(rest));
    });
    assert_eq!(arena.stats().region_live_allocs(), 0);
  }
  if !has_shards() {
    return;
  }
  check::<Pages4K<SlabTlsf>>(2);
  if !cfg!(miri) {
    check::<Pages4K<Hybrid>>(3);
  }
}

/// Every page of the arena is held by blocks that another thread keeps at hand. A request is refused, and the thread
/// is asked for them. It gives them back when it needs a block that it does not have, and then keeps none for a
/// while.
#[test]
fn a_refused_request_asks_the_other_threads() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<SlabTlsf>>::try_new(options((PLACES + 10) * 4096)).unwrap();
  let all = arena.stats().pool().free_granules() as usize;
  let arena = &arena;
  thread::scope(|scope| {
    let worker = Worker::new(scope);
    let held = worker.run(move || one_in_each_page(arena));
    let rest = std::iter::from_fn(|| try_block(arena, 4096)).collect::<Vec<_>>();
    assert_eq!(
      (rest.len(), arena.stats().pool().free_granules()),
      (all - held, 0)
    );
    assert!(try_block(arena, 4096).is_none());
    assert_eq!(slab(arena).cached_slots(), held);

    worker.run(move || free(arena, block(arena, 1024)));
    assert_eq!(slab(arena).cached_slots(), 0);
    let block = try_block(arena, 4096).unwrap();
    // Its drawers rest for 64 allocations, the one above among them, and a purge does not end that.
    worker.run(move || {
      for i in 0..62 {
        free(arena, self::block(arena, 128));
        assert_eq!(slab(arena).cached_slots(), 0, "{i}");
        if i == 30 {
          arena.purge(PurgeMode::ToPool);
        }
      }
      free(arena, self::block(arena, 128));
      assert_ne!(slab(arena).cached_slots(), 0);
    });
    free_all(arena, rest.into_iter().chain([block]));
    worker.end();
  });
}

/// Before an arena refuses anything, this thread gives back what it has at hand itself. A full arena that did so with
/// every request would do little else. So the drawers stay closed for the next 64 allocations.
#[test]
fn an_arena_that_was_full_keeps_nothing_at_hand_for_a_while() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<SlabTlsf>>::try_new(options((PLACES + 10) * 4096)).unwrap();
  let all = arena.stats().pool().free_granules() as usize;
  let held = one_in_each_page(&arena);
  // The other pages come first, and the last one of these takes those with blocks at hand.
  let others: Vec<Block> = (0..=all - held).map(|_| block(&arena, 4096)).collect();
  assert_eq!(slab(&arena).cached_slots(), 0);
  for size in [128, 256].repeat(32).into_iter().skip(1) {
    free(&arena, block(&arena, size));
    assert_eq!(slab(&arena).cached_slots(), 0);
  }
  free(&arena, block(&arena, 128));
  assert_ne!(slab(&arena).cached_slots(), 0);
  free_all(&arena, others);
}

/// Nothing that is given back helps a block that is longer than the arena. So this thread keeps what it has.
#[test]
fn a_hopeless_request_leaves_the_blocks_at_hand_alone() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<Hybrid>>::try_new(options(256 << 10)).unwrap();
  free_all(&arena, blocks(&arena, 64, 10));
  let at_hand = slab(&arena).cached_slots();
  assert!(at_hand >= 10);
  for size in [256 << 10, 1 << 30] {
    assert!(try_block(&arena, size).is_none());
    assert_eq!(slab(&arena).cached_slots(), at_hand);
  }
}

/// The arena has no page for a class any more, and the TLSF engine serves its blocks. That is no reason to keep all
/// of them that come back: a full drawer gives half of them to their pages, as ever.
#[test]
fn a_full_drawer_gives_half_back_without_a_page_to_fill_it() {
  let places = drawer_places(64);
  let slots_per_page = 4096 / 64;
  let pages = places / slots_per_page + 1;
  let arena = Arena::<Pages4K<Hybrid>>::try_new(options(256 << 10)).unwrap();
  let free_granules = || arena.stats().pool().free_granules();
  let at_hand = || arena.stats().slab().unwrap().cached_slots();
  // Each of these leaves room for small blocks in its span.
  let large: Vec<_> =
    core::iter::from_fn(|| (free_granules() > pages as u32).then(|| block(&arena, 2100))).collect();
  // `pages` pages hold `pages * slots_per_page` slots.
  let mut small = blocks(&arena, 64, pages * slots_per_page);
  assert_eq!((free_granules(), at_hand()), (0, 0));
  let elsewhere = block(&arena, 64);
  assert_eq!(
    arena.stats().slab().unwrap().live_slot_bytes(),
    pages * slots_per_page * 64
  );

  free_all(&arena, small.drain(..places));
  assert_eq!(at_hand(), places);
  free_all(&arena, small.drain(..1));
  assert_eq!(at_hand(), places / 2 + 1);
  free_all(&arena, small.into_iter().chain(large).chain([elsewhere]));
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// Blocks that another thread frees stay at hand there. When it has too many, they go back to their shard, many at
/// once. Each one is counted once, whichever way it goes.
#[test]
fn blocks_of_another_thread_go_back_to_its_shard() {
  type Counting = Detailed<Pages4K<Hybrid>>;

  let count = if cfg!(miri) { 150 } else { 2000 };
  let arena = Arena::<Counting>::try_new(options(8 << 20)).unwrap();
  let fresh = arena.stats().pool().free_granules();
  let arena = &arena;
  thread::scope(|scope| {
    let workers = [(); 3].map(|()| Worker::new(scope));
    // Every shard has blocks of every size, and the last thread frees them all.
    let sizes = [16, 64, 200, 1024, 3000];
    let mut taken = Vec::new();
    for worker in &workers[..2] {
      taken.extend(worker.run(move || {
        (0..count)
          .map(|i| block(arena, sizes[i % 5]))
          .collect::<Vec<_>>()
      }));
    }
    let metrics = arena.stats().metrics().unwrap();
    assert_eq!(
      (metrics.alloc_count(), metrics.dealloc_count()),
      (2 * count as u64, 0)
    );
    let live = metrics.live_returned_bytes();
    assert_eq!(metrics.peak_live_returned_bytes(), live);
    assert_eq!(arena.stats().region_live_allocs(), 2 * count);

    let mut random = 1usize;
    for at in (1..taken.len()).rev() {
      random = random.wrapping_mul(0x5DEE_CE65).wrapping_add(11);
      taken.swap(at, (random >> 8) % (at + 1));
    }
    workers[2].run(move || free_all(arena, taken));
    let stats = arena.stats();
    assert_eq!(stats.region_live_allocs(), 0);
    assert_eq!(stats.slab().unwrap().cached_slots() != 0, has_shards());
    let metrics = stats.metrics().unwrap();
    assert_eq!(metrics.alloc_count(), 2 * count as u64);
    assert_eq!(metrics.dealloc_count(), 2 * count as u64);
    assert_eq!(metrics.live_returned_bytes(), 0);
    assert_eq!(metrics.peak_live_returned_bytes(), live);

    // Each thread gives back what it has, and then every page is free.
    for worker in workers {
      worker.run(move || arena.purge(PurgeMode::ToPool));
      worker.end();
    }
  });
  arena.purge(PurgeMode::ToPool);
  assert_eq!(slab(arena).cached_slots(), 0);
  assert_eq!(arena.stats().pool().free_granules(), fresh);
}

/// Whether the address sanitizer lets nobody touch these bytes.
#[cfg(rarena_asan_poison)]
fn is_poisoned(addr: usize, len: usize) -> bool {
  unsafe extern "C" {
    fn __asan_address_is_poisoned(addr: *const u8) -> core::ffi::c_int;
  }

  // SAFETY: This looks at the marks, and not at the memory.
  (addr..addr + len).all(|addr| unsafe { __asan_address_is_poisoned(addr as *const u8) } != 0)
}

/// A drawer sends up to 64 blocks to another shard at once. From 48 bytes on, the first ones name the others.
/// Whatever their size, each one comes back once, and nobody can touch it then.
#[test]
fn a_drawer_sends_the_blocks_of_every_size_home() {
  fn check<C: Config>() {
    let arena = Arena::<C>::try_new(options(8 << 20)).unwrap();
    let fresh = arena.stats().pool().free_granules();
    let arena = &arena;
    thread::scope(|scope| {
      let [owner, other] = [(); 2].map(|()| Worker::new(scope));
      let (step, counts) = if cfg!(miri) {
        (5, &[2, 33][..])
      } else {
        (1, &[2, 3, 13, 14, 32, 33, 64][..])
      };
      for &size in C::SIZE_CLASSES.iter().step_by(step) {
        for count in counts {
          // The others keep the pages in use.
          let taken = owner.run(move || blocks(arena, size, 2 * count));
          let (mut away, mut kept) = (Vec::new(), Vec::new());
          for (at, block) in taken.into_iter().enumerate() {
            if at % 2 == 0 {
              away.push(block);
            } else {
              kept.push(block);
            }
          }
          #[cfg(rarena_asan_poison)]
          let gone: Vec<usize> = away.iter().map(Block::addr).collect();
          other.run(move || {
            free_all(arena, away);
            arena.purge(PurgeMode::ToPool);
          });
          assert_eq!(
            arena.stats().region_live_allocs(),
            *count,
            "{size}, {count}"
          );
          #[cfg(rarena_asan_poison)]
          assert!(
            gone.iter().all(|&addr| is_poisoned(addr, size)),
            "{size}, {count}"
          );
          kept.iter().for_each(Block::check);
          owner.run(move || {
            free_all(arena, kept);
            arena.purge(PurgeMode::ToPool);
          });
          // A block that came back twice would have made a page empty too early, or never.
          let stats = arena.stats();
          assert_eq!(stats.slab().unwrap().cached_slots(), 0, "{size}, {count}");
          assert_eq!(stats.pool().free_granules(), fresh, "{size}, {count}");
        }
      }
    });
  }
  check::<Slab>();
  check::<Detailed<Hybrid>>();
}

/// A block stays where it is if its slot is long enough, and if the address suits the new alignment. The map says
/// whether it has a slot, and not its layout.
#[test]
fn a_block_that_is_no_slot_or_has_the_wrong_address_moves() {
  // A slot, and the bytes behind the old end are those of the block before.
  let arena = Arena::<Slab>::try_new(options(1 << 20)).unwrap();
  let mut dirty = block(&arena, 48);
  // SAFETY: The block has 48 bytes.
  unsafe { dirty.ptr.write_bytes(0xA5, 48) };
  dirty.tag = 0xA5;
  let addr = dirty.addr();
  free(&arena, dirty);
  let short = arena.allocate(layout(41)).unwrap().cast::<u8>();
  if has_shards() {
    assert_eq!(short.addr().get(), addr);
  }
  // SAFETY: The block is live with the old layout, and longer with the new one. It has `block.len()` bytes then.
  unsafe {
    short.write_bytes(0x5A, 41);
    let long = arena.grow_zeroed(short, layout(41), layout(47)).unwrap();
    assert_eq!(long.cast(), short);
    let bytes = long.as_ref();
    assert!(bytes[..41].iter().all(|&byte| byte == 0x5A));
    assert!(bytes[41..].iter().all(|&byte| byte == 0));
    arena.deallocate(short, layout(47));
  }

  // One of these lies at no multiple of 64, but the new layout asks for that.
  let small = blocks(&arena, 41, 4);
  let aligned = Layout::from_size_align(48, 64).unwrap();
  for old in small {
    let (addr, tag) = (old.addr(), old.tag);
    // SAFETY: The block is live with the old layout, and then with the new one.
    unsafe {
      let new = arena
        .grow(old.ptr, layout(41), aligned)
        .unwrap()
        .cast::<u8>();
      assert!(new.addr().get().is_multiple_of(64));
      assert_eq!(new.addr().get() == addr, addr.is_multiple_of(64));
      assert_eq!((new.read(), new.add(40).read()), (tag, tag));
      arena.deallocate(new, aligned);
    }
  }

  // No granule is free, so the TLSF engine serves small blocks as well. They lie side by side, and are as long as
  // they have to be.
  let arena = Arena::<Pages4K<SlabTlsf>>::try_new(options(12 * 4096)).unwrap();
  let first = block(&arena, 2500);
  let full: Vec<Block> = std::iter::from_fn(|| try_block(&arena, 4096)).collect();
  let mut small = blocks(&arena, 40, 10);
  small.sort_by_key(Block::addr);
  assert_eq!(slab(&arena).live_slots(), 0);
  let ends: Vec<usize> = small.iter().map(Block::addr).skip(1).collect();
  for (old, end) in small.iter_mut().zip(ends) {
    // A slot for 40 bytes has 64, and this block has less.
    assert!(old.addr() + 64 > end);
    // SAFETY: The block is live with this layout, and with the new one if it moves.
    let grown = unsafe { arena.grow(old.ptr, layout(40), layout(64)) };
    if let Ok(new) = grown {
      assert_ne!(new.addr().get(), old.addr());
      // SAFETY: The first 40 bytes have come along, and the block has 64.
      unsafe {
        assert_eq!(
          (new.cast::<u8>().read(), new.cast::<u8>().add(39).read()),
          (old.tag, old.tag)
        )
      };
      *old = Block::new(new.cast(), 64, old.tag);
    }
  }
  free_all(&arena, small.into_iter().chain(full).chain([first]));
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// A pointer to a `u8` may be used for one byte. What the arena hands out next is good for the whole slot, whoever
/// has freed it. With `zero_on_free`, the slot has nothing of what was in it, and nothing of what the way back needs.
#[test]
fn a_slot_comes_back_whole_and_empty() {
  /// Without a shard, the other thread sends each block home alone.
  fn check<C: Config>(size: usize, has_shard: bool) {
    let memory = memory(1 << 20).with_zero_on_free(true);
    let opts = options(1 << 20).with_memory(memory);
    let shards = if has_shard { 8 } else { 1 };
    let opts = opts.with_sync(opts.sync().with_max_shards(shards));
    let arena = Arena::<C>::try_new(opts).unwrap();
    let arena = &arena;
    thread::scope(|scope| {
      let other = Worker::new(scope);
      let count = if cfg!(miri) { 40 } else { 80 };
      let mut used = BTreeSet::new();
      // They are freed here, there, and by both in turn.
      for round in 0..4 {
        let mut dirty = Vec::new();
        for _ in 0..count {
          let block = arena.allocate(layout(size)).unwrap();
          // SAFETY: The block is new, and has so many bytes.
          unsafe {
            // Nobody says what is in memory that was never used.
            if !used.insert(block.cast::<u8>()) {
              assert!(
                block.as_ref().iter().all(|&byte| byte == 0),
                "{size}, {round}"
              );
            }
            block.cast::<u8>().write_bytes(0xA5, block.len());
          }
          dirty.push(Block {
            ptr: block.cast(),
            size,
            tag: 0xA5,
          });
        }
        // Nothing but the first byte of each block.
        let narrow = |block: Block| Block {
          ptr: NonNull::from(unsafe { block.ptr.cast::<[u8; 1]>().as_mut() }).cast(),
          ..block
        };
        let (here, there): (Vec<_>, Vec<_>) = dirty
          .into_iter()
          .map(narrow)
          .enumerate()
          .partition(|(at, _)| [true, false, at.is_multiple_of(2), at % 32 < 16][round]);
        let free_unchecked = move |blocks: Vec<(usize, Block)>| {
          for (_, block) in blocks {
            // SAFETY: The block is live, and nobody frees it twice.
            unsafe { arena.deallocate(block.ptr, layout(size)) };
          }
        };
        other.run(move || free_unchecked(there));
        free_unchecked(here);
        // If the other thread has blocks at hand, they come back here through the stack of this shard.
        other.run(move || arena.purge(PurgeMode::ToPool));
      }
      other.end();
    });
    assert_eq!(arena.stats().region_live_allocs(), 0);
  }
  // From 48 bytes on, a slot names others, as many as it can. Miri takes long for each byte.
  let (alone, together) = if cfg!(miri) {
    (&[56][..], &[8, 56, 160][..])
  } else {
    (&[8, 100, 1024][..], &[8, 48, 56, 64, 100, 160, 1024][..])
  };
  for (sizes, has_shard) in [(alone, false), (together, true)] {
    for &size in sizes {
      check::<Slab>(size, has_shard);
      check::<Detailed<Pages4K<Hybrid>>>(size, has_shard);
    }
  }
}

/// The next arena lies where the last one was. The thread remembers its shard in that one, and its drawers.
#[test]
fn an_arena_at_the_place_of_another_one_has_its_own_drawers() {
  #[derive(Clone, Copy)]
  #[repr(C, align(4096))]
  struct Page([MaybeUninit<u8>; 4096]);

  let mut memory = vec![Page([MaybeUninit::uninit(); 4096]); 64];
  let mut region = None;
  // More arenas than a thread remembers shards.
  for round in 0..if cfg!(miri) { 10 } else { 20 } {
    // SAFETY: A page is nothing but its bytes.
    let memory =
      unsafe { core::slice::from_raw_parts_mut(memory.as_mut_ptr().cast(), size_of_val(&*memory)) };
    let arena = SharedArena::<Pages4K<Slab>>::try_from_slice(memory, ArenaOptions::new()).unwrap();
    let bounds = arena.bounds();
    assert_eq!(*region.get_or_insert(bounds.clone()), bounds);
    assert_eq!(arena.stats().slab().unwrap().cached_slots(), 0);
    let mut taken = blocks(&arena, 64, 100);
    if has_shards() {
      assert_eq!(arena.stats().sync().unwrap().active_shards(), 1);
    }
    taken.sort_by_key(Block::addr);
    assert!(
      taken
        .windows(2)
        .all(|pair| pair[0].addr() + 64 <= pair[1].addr())
    );
    let left = if round % 2 == 0 { 0 } else { 10 };
    let kept = taken.split_off(100 - left);
    free_all(&arena, taken);
    kept.iter().for_each(Block::check);
    assert_eq!(arena.stats().region_live_allocs(), left);
    if left != 0 {
      // Whatever is live ends with the arena, and its memory comes back all the same.
      let mut arena = arena;
      arena.reset();
      assert_eq!(arena.stats().region_live_allocs(), 0);
    }
  }
}

/// After a reset, the threads still have their shards. What they had at hand is gone.
#[test]
fn a_reset_forgets_what_all_threads_have_at_hand() {
  let arena = Arena::<Pages4K<Hybrid>>::try_new(options(512 << 10)).unwrap();
  let fresh = arena.stats();
  let arena = &RwLock::new(arena);
  thread::scope(|scope| {
    let workers = [(); 3].map(|()| Worker::new(scope));
    for round in 0..3 {
      for worker in &workers {
        worker.run(move || {
          let arena = &*arena.read().unwrap();
          for size in [8, 64, 500] {
            free_all(arena, blocks(arena, size, 20));
          }
        });
      }
      if has_shards() {
        assert!(slab(&arena.read().unwrap()).cached_slots() >= 3 * 3 * 2);
      }
      arena.write().unwrap().reset();
      let stats = arena.read().unwrap().stats();
      assert_eq!((stats.slab(), stats.pool()), (fresh.slab(), fresh.pool()));

      // A pointer from before would be given out twice: by its drawer, and by the page that is there now.
      let mut taken = Vec::new();
      for _ in 0..2 {
        for worker in &workers {
          taken.extend(worker.run(move || {
            let arena = &*arena.read().unwrap();
            [8, 64, 500]
              .map(|size| blocks(arena, size, 10))
              .into_iter()
              .flatten()
              .collect::<Vec<_>>()
          }));
        }
      }
      taken.sort_by_key(Block::addr);
      assert!(
        taken
          .windows(2)
          .all(|pair| pair[0].addr() + pair[0].size <= pair[1].addr()),
        "{round}"
      );
      let last = &workers[round];
      last.run(move || free_all(&*arena.read().unwrap(), taken));
    }
  });
}

/// To its page, a block at hand is a used slot. For the arena, it is not live, whether its thread has ended or not.
#[test]
fn an_arena_with_blocks_at_hand_can_go() {
  fn check<C: Config>() {
    let make = || {
      let arena = Arena::<C>::try_new(options(1 << 20)).unwrap();
      free_all(&arena, blocks(&arena, 64, 10));
      // This thread has a shard, so it does not take that of the other one.
      thread::scope(|scope| {
        let other = Worker::new(scope);
        other.run(|| free_all(&arena, blocks(&arena, 64, 10)));
        other.end();
      });
      if has_shards() {
        assert!(slab(&arena).cached_slots() >= 20);
      }
      arena
    };
    assert!(make().try_destroy().is_ok());
    let before = losses();
    drop(make());
    assert_eq!(losses(), before);
  }
  check::<Slab>();
  check::<Detailed<Hybrid>>();
}

/// One shard for two threads. The one that comes later uses the shard of all that have none, and keeps nothing. Its
/// blocks stay with nobody else either, so the arena knows how many of them are live.
#[test]
fn a_thread_without_a_shard_keeps_nothing() {
  if !has_shards() {
    return;
  }
  let sync = SyncOptions::new().with_max_shards(1);
  let arena = Arena::<Pages4K<Slab>>::try_new(options(256 << 10).with_sync(sync)).unwrap();
  let arena = &arena;
  thread::scope(|scope| {
    let [has, has_none] = [(); 2].map(|()| Worker::new(scope));
    has.run(move || free_all(arena, blocks(arena, 64, 10)));
    let at_hand = slab(arena).cached_slots();
    let taken = has_none.run(move || {
      free_all(arena, blocks(arena, 64, 10));
      blocks(arena, 64, 10)
    });
    assert_eq!(slab(arena).cached_slots(), at_hand);
    assert_eq!(arena.stats().sync().unwrap().overflow_live_allocs(), 10);
    has.run(move || free_all(arena, taken));
    assert_eq!(slab(arena).cached_slots(), at_hand);
    assert_eq!(arena.stats().sync().unwrap().overflow_live_allocs(), 0);
    // The other way round, a thread without a shard gives the block back to the one that it came from.
    let taken = has.run(move || blocks(arena, 64, at_hand + 10));
    has_none.run(move || free_all(arena, taken));
    assert_eq!(arena.stats().region_live_allocs(), 0);
  });
}

/// How many shards have a thread.
fn active_shards<C: Config>(arena: &Arena<C>) -> u16 {
  arena.stats().sync().unwrap().active_shards()
}

/// A thread that only frees has blocks at hand as well. None of them belongs to it, so a full drawer goes home whole.
/// It holds back at most 64 blocks and 64 KiB of each size class, and no page of its own. What it has when it ends is
/// there for the next request that finds no page.
#[test]
fn a_thread_that_only_frees_holds_back_one_drawer_of_each_class() {
  if !has_shards() {
    return;
  }
  // Two threads together have room for full drawers of all of these.
  let (capacity, sizes) = if cfg!(miri) {
    (4 << 20, vec![56, 8192])
  } else {
    (32 << 20, Slab::SIZE_CLASSES.to_vec())
  };
  let arena = Arena::<Slab>::try_new(options(capacity)).unwrap();
  let arena = &arena;
  let fresh = arena.stats().pool().free_granules();
  // So many blocks of the longest class fit into the arena.
  let fill = || {
    let all: Vec<_> = core::iter::from_fn(|| try_block(arena, 8192)).collect();
    let count = all.len();
    free_all(arena, all);
    arena.purge(PurgeMode::ToPool);
    count
  };
  let count = thread::scope(|scope| scope.spawn(fill).join().unwrap());
  arena.purge(PurgeMode::ToPool);
  assert_eq!(arena.stats().pool().free_granules(), fresh);

  let at_hand = || {
    let stats = slab(arena);
    (stats.cached_slots(), stats.cached_slot_bytes())
  };
  thread::scope(|scope| {
    let [allocates, frees] = [(); 2].map(|()| Worker::new(scope));
    let places = drawer_places;
    for &size in &sizes {
      // The first thread does nothing while the second one frees, so what changes belongs to that one.
      let has_after = |count: usize| {
        let taken = allocates.run(move || blocks(arena, size, count));
        let before = at_hand();
        let pages = arena.stats().pool().free_granules();
        frees.run(move || free_all(arena, taken));
        // It has taken no page for that.
        assert_eq!(arena.stats().pool().free_granules(), pages);
        let after = at_hand();
        assert_eq!((after.1 - before.1) / size, after.0 - before.0);
        after.0 - before.0
      };
      // The drawer is full twice, and then it gets five more.
      assert_eq!(has_after(2 * places(size) + 5), 5, "{size}");
      // Now it is full, and more than that is not possible.
      assert_eq!(has_after(places(size) - 5), places(size) - 5, "{size}");
    }
    assert_eq!(active_shards(arena), 2);
    assert_eq!(arena.stats().region_live_allocs(), 0);
    allocates.end();
    frees.end();
  });
  // Nobody has purged. A request that finds no page empties what the two have left.
  assert_eq!(fill(), count);
  assert_eq!(slab(arena).cached_slots(), 0);
  assert_eq!(arena.stats().pool().free_granules(), fresh);
}

/// Threads that only free come one after the other. Each one empties the drawers of the last one before it takes a
/// shard, so there is a free one however many there were, and never more at hand than one of them has left.
#[test]
fn a_thread_that_only_frees_cleans_up_after_others() {
  if !has_shards() {
    return;
  }
  let (threads, shards) = if cfg!(miri) { (12, 4) } else { (200, 32) };
  let sync = SyncOptions::new().with_max_shards(shards);
  let arena = Arena::<Pages4K<Slab>>::try_new(options(1 << 20).with_sync(sync)).unwrap();
  let arena = &arena;
  let mut taken = blocks(arena, 64, 10 * threads);
  arena.purge(PurgeMode::ToPool);
  thread::scope(|scope| {
    while !taken.is_empty() {
      let next = taken.split_off(taken.len() - 10);
      let frees = Worker::new(scope);
      frees.run(move || free_all(arena, next));
      assert_eq!(active_shards(arena), 2);
      assert_eq!(slab(arena).cached_slots(), 10);
      frees.end();
    }
  });
  assert_eq!(arena.stats().sync().unwrap().abandoned_shards(), 1);
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// Threads that have ended still have all the room there is for blocks at hand. Whoever needs some gets it, and
/// nobody has to purge for that.
#[test]
fn a_thread_gets_the_room_of_those_that_have_ended() {
  if !has_shards() {
    return;
  }
  let sync = SyncOptions::new().with_max_shards(16);
  let arena = Arena::<Pages4K<Slab>>::try_new(options(1 << 20).with_sync(sync)).unwrap();
  let arena = &arena;
  let at_hand = || slab(arena).cached_slots();
  thread::scope(|scope| {
    let last = Worker::new(scope);
    // It has a shard of its own, so it does not get one of the others with all that is in there.
    last.run(move || free(arena, block(arena, 8)));
    let others = [(); 8].map(|()| Worker::new(scope));
    for other in &others {
      other.run(move || free_all(arena, blocks(arena, 2048, 32)));
    }
    let before = at_hand();
    assert!(before > 30, "{before}");
    last.run(move || free(arena, block(arena, 2048)));
    assert_eq!(at_hand(), before, "there was room left");

    others.into_iter().for_each(Worker::end);
    assert_eq!(at_hand(), before);
    last.run(move || free(arena, block(arena, 2048)));
    assert!((1..10).contains(&at_hand()), "{} of {before}", at_hand());
  });
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// A thread would keep a shard until it ends. So it takes none for a block that lies in no drawer, and is not kept
/// from asking with the next one.
#[test]
fn a_free_takes_no_shard_for_a_block_without_a_drawer() {
  /// As many as there can be. The last one has no drawer.
  struct All64;
  impl ClassList for All64 {
    const SIZES: &'static [usize] = &{
      let mut sizes = [0; 64];
      let mut at = 0;
      while at < 64 {
        sizes[at] = 8 * (at + 1);
        at += 1;
      }
      sizes
    };
  }

  if !has_shards() {
    return;
  }
  let arena = Arena::<Classes<Slab, All64>>::try_new(options(1 << 20)).unwrap();
  let arena = &arena;
  let [last, other] = [512, 504].map(|size| block(arena, size));
  thread::scope(|scope| {
    let frees = Worker::new(scope);
    frees.run(move || free(arena, last));
    assert_eq!(active_shards(arena), 1);
    frees.run(move || free(arena, other));
    assert_eq!(active_shards(arena), 2);
  });
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// One block of its own among those of others is enough: then the thread allocates such blocks as well, and half of a
/// full drawer stays.
#[test]
fn a_full_drawer_with_one_own_block_keeps_half() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<Slab>>::try_new(options(1 << 20)).unwrap();
  let arena = &arena;
  thread::scope(|scope| {
    let places = drawer_places(64);
    let [allocates, frees] = [(); 2].map(|()| Worker::new(scope));
    let mut others = allocates.run(move || blocks(arena, 64, places + 36));
    allocates.run(move || arena.purge(PurgeMode::ToPool));
    // The drawer is empty when it has both.
    let mut own = frees.run(move || blocks(arena, 64, 2));
    assert_eq!(slab(arena).cached_slots(), 0);
    let first_batch = places - 24;
    for next in [
      others.split_off(others.len() - first_batch),
      own.split_off(1),
      others.split_off(others.len() - 23),
    ] {
      frees.run(move || free_all(arena, next));
    }
    assert_eq!(slab(arena).cached_slots(), places);
    let next = others.split_off(others.len() - 1);
    frees.run(move || free_all(arena, next));
    assert_eq!(slab(arena).cached_slots(), places / 2 + 1);
    frees.run(move || free_all(arena, others.into_iter().chain(own)));
  });
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// However many threads only free, at most half of the shards are taken with those that they get. So every thread
/// that allocates finds one. In a strict arena, only these get any.
#[test]
fn threads_that_only_free_leave_half_of_the_shards() {
  if !has_shards() {
    return;
  }
  let sync = SyncOptions::new().with_thread_cache(true);
  let strict = ArenaOptions::strict(1 << 20).with_memory(memory(1 << 20));
  for (opts, shards, expected) in [
    (options(1 << 20), 8, 4),
    (options(1 << 20), 7, 3),
    // This thread has it.
    (options(1 << 20), 1, 1),
    (strict, 8, 1),
  ] {
    let opts = opts.with_sync(sync.with_max_shards(shards));
    let arena = Arena::<Pages4K<Slab>>::try_new(opts).unwrap();
    let arena = &arena;
    let mut taken = blocks(arena, 64, 12).into_iter();
    thread::scope(|scope| {
      let only_free = [(); 12].map(|()| Worker::new(scope));
      for worker in &only_free {
        let block = taken.next().unwrap();
        worker.run(move || free(arena, block));
      }
      assert_eq!(active_shards(arena), expected, "of {shards}");
      let allocate: Vec<_> = (expected..shards).map(|_| Worker::new(scope)).collect();
      for worker in &allocate {
        worker.run(move || free(arena, block(arena, 64)));
      }
      assert_eq!(active_shards(arena), shards);
    });
    assert_eq!(arena.stats().region_live_allocs(), 0);
    assert_eq!(arena.take_diagnostics().shard_overflow_events(), 0);
  }
}

/// A thread that is refused a shard for its free does not look at all of them again with the next one. It frees as
/// many blocks as a drawer holds before that, or allocates one.
#[test]
fn a_thread_that_was_refused_a_shard_does_not_ask_with_every_free() {
  if !has_shards() {
    return;
  }
  let sync = SyncOptions::new().with_max_shards(2);
  let arena = Arena::<Pages4K<Slab>>::try_new(options(1 << 20).with_sync(sync)).unwrap();
  let arena = &arena;
  thread::scope(|scope| {
    let [allocates, frees, other] = [(); 3].map(|()| Worker::new(scope));
    let mut taken = allocates.run(move || blocks(arena, 64, 100));
    let mut one = || taken.pop().unwrap();
    // One of two is taken. A second one would be more than half of them.
    let [first, second] = [one(), one()];
    frees.run(move || free(arena, first));
    other.run(move || free(arena, second));
    assert_eq!(active_shards(arena), 1);
    allocates.end();
    for _ in 0..64 {
      assert_eq!(active_shards(arena), 0);
      let next = one();
      frees.run(move || free(arena, next));
    }
    assert_eq!(active_shards(arena), 0);
    let next = one();
    frees.run(move || free(arena, next));
    assert_eq!(active_shards(arena), 1);
    // An allocation asks at once. This one gets the shard of the thread that has ended.
    other.run(move || free(arena, block(arena, 64)));
    assert_eq!(active_shards(arena), 2);
    frees.run(move || free_all(arena, taken));
  });
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// A thread that only frees gives everything back when another one asks for it. After as many frees as a drawer
/// holds, it has blocks at hand again, without any allocation.
#[test]
fn a_thread_that_only_frees_gets_its_drawers_back() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<Slab>>::try_new(options(1 << 20)).unwrap();
  let arena = &arena;
  thread::scope(|scope| {
    let [allocates, frees] = [(); 2].map(|()| Worker::new(scope));
    let mut taken = allocates.run(move || blocks(arena, 64, 200));
    let mut free_some = |count: usize| {
      let next = taken.split_off(taken.len() - count);
      frees.run(move || free_all(arena, next));
      slab(arena).cached_slots()
    };
    free_some(4);
    allocates.run(move || arena.purge(PurgeMode::ToPool));
    // The drawer is full, so the thread sees that somebody has asked.
    assert_eq!(free_some(1), 0);
    assert_eq!(free_some(64), 0);
    assert_eq!(free_some(1), 1);
    assert_eq!(free_some(63), 64);
    frees.run(move || free_all(arena, taken));
  });
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// The drawers of all threads together hold at most an eighth of the arena. When a thread gives its blocks back,
/// their room is there for another one.
#[test]
fn all_drawers_together_have_an_eighth_of_the_arena() {
  if !has_shards() {
    return;
  }
  let arena = Arena::<Pages4K<Slab>>::try_new(options(1 << 20)).unwrap();
  let eighth = arena.stats().pool().data_bytes() / 8;
  let arena = &arena;
  // 64 blocks of each size, or as many as there are places for.
  let fill = move || {
    for size in [2048, 1024, 512, 256, 128, 64] {
      free_all(arena, blocks(arena, size, 64));
      assert!(slab(arena).cached_slot_bytes() <= eighth);
    }
  };
  thread::scope(|scope| {
    let workers = [(); 4].map(|()| Worker::new(scope));
    for worker in &workers {
      worker.run(fill);
    }
    let full = slab(arena).cached_slot_bytes();
    assert!(full > eighth / 2, "{full} of {eighth}");
    // The last one finds no room, until the first one has given up its own.
    let last = Worker::new(scope);
    let of_the_last = || {
      let before = slab(arena).cached_slot_bytes();
      last.run(fill);
      slab(arena).cached_slot_bytes() - before
    };
    let before = of_the_last();
    for worker in &workers {
      worker.run(move || arena.purge(PurgeMode::ToPool));
    }
    last.run(move || arena.purge(PurgeMode::ToPool));
    assert_eq!(slab(arena).cached_slots(), 0);
    let after = of_the_last();
    assert!(
      before < after && after > eighth / 4,
      "{before}, {after} of {eighth}"
    );
  });
}

/// Drawers are on, and off with `strict`. What the user says holds in both cases, whatever is called first.
#[test]
fn the_user_decides_about_the_drawers() {
  let memory = memory(256 << 10);
  let keeps = |opts: ArenaOptions| {
    let arena = Arena::<Pages4K<Slab>>::try_new(opts.with_memory(memory)).unwrap();
    free(&arena, block(&arena, 64));
    assert_eq!(arena.stats().region_live_allocs(), 0);
    slab(&arena).cached_slots() != 0
  };
  let sync = SyncOptions::new();
  assert_eq!(sync.thread_cache(), None);
  let strict = || ArenaOptions::strict(256 << 10);
  for (opts, expected) in [
    (ArenaOptions::new(), true),
    (
      ArenaOptions::new().with_sync(sync.with_thread_cache(false)),
      false,
    ),
    (strict(), false),
    // Other shards say nothing about drawers.
    (strict().with_sync(sync.with_max_shards(3)), false),
    (strict().with_sync(sync.with_thread_cache(true)), true),
    (strict().with_sync(sync.with_thread_cache(false)), false),
    (
      strict().with_sync(sync.with_thread_cache(true).with_max_shards(3)),
      true,
    ),
  ] {
    assert_eq!(keeps(opts), expected && has_shards(), "{opts:?}");
  }
}
