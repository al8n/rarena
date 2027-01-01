//! Bursts of blocks in several threads, and the pages that they fill.

#[cfg(any(miri, unix))]
use core::mem::MaybeUninit;
use core::{
  alloc::{Allocator, Layout},
  ptr::NonNull,
};
use std::{
  sync::{Barrier, Mutex, RwLock},
  thread,
  vec::Vec,
};

use crate::arena::{
  Arena, ArenaOptions, BackingKind, Config, EpochOptions, Hybrid, MemoryOptions, PreFault,
  PurgeMode, Slab, SlabOptions, SyncOptions, TlsfOptions,
  config::{BitmapTier, ClassTable},
  test_config::{ClassList, Classes, Detailed, Pages4K},
};

struct Rng(u64);

impl Rng {
  fn next(&mut self) -> usize {
    self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = self.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    (z ^ (z >> 31)) as usize
  }

  fn shuffle<T>(&mut self, items: &mut [T]) {
    for at in (1..items.len()).rev() {
      items.swap(at, self.next() % (at + 1));
    }
  }
}

struct Taken {
  ptr: NonNull<u8>,
  layout: Layout,
  tag: u8,
}

// SAFETY: The memory of a block belongs to whoever has the block.
unsafe impl Send for Taken {}

impl Taken {
  fn new(arena: &impl Allocator, layout: Layout, tag: u8, zeroed: bool) -> Option<Self> {
    let block = if zeroed {
      arena.allocate_zeroed(layout)
    } else {
      arena.allocate(layout)
    }
    .ok()?;
    Some(Self::claim(block, layout, tag, zeroed.then_some(0)))
  }

  /// Writes the tag to both ends of a new block. From `zeroed_from` on, all of it has to be zero.
  fn claim(block: NonNull<[u8]>, layout: Layout, tag: u8, zeroed_from: Option<usize>) -> Self {
    let ptr = block.cast::<u8>();
    assert!(ptr.addr().get().is_multiple_of(layout.align()));
    assert!(block.len() >= layout.size());
    let len = block.len();
    // SAFETY: All bytes of the block belong to it.
    unsafe {
      // A block that has not grown has no new bytes.
      if let Some(from) = zeroed_from.filter(|&from| from < len) {
        for at in [from, (from + len) / 2, len - 1] {
          assert_eq!(ptr.add(at).read(), 0);
        }
      }
      ptr.write_bytes(tag, len.min(64));
      ptr.add(len - 1).write(tag);
    }
    // Any size up to the length of the block fits it.
    let layout = Layout::from_size_align(len, layout.align()).unwrap();
    Self { ptr, layout, tag }
  }

  fn check(&self) {
    let len = self.layout.size();
    for at in [0, len.min(64) - 1, len - 1] {
      // SAFETY: The block is live, and `claim` has written these bytes.
      let byte = unsafe { self.ptr.add(at).read() };
      assert_eq!(byte, self.tag, "somebody else has written here");
    }
  }

  fn free(self, arena: &impl Allocator) {
    self.check();
    // SAFETY: The block is live, and it goes with `self`.
    unsafe { arena.deallocate(self.ptr, self.layout) };
  }

  /// Another size, for a block that keeps the shorter part of its tag.
  fn resize(self, arena: &impl Allocator, size: usize, zeroed: bool) -> Self {
    self.check();
    let old = self.layout;
    let new = Layout::from_size_align(size, old.align()).unwrap();
    // SAFETY: The block is live with the old layout, and the sizes are in the order that each method wants.
    let resized = unsafe {
      if size < old.size() {
        arena.shrink(self.ptr, old, new)
      } else if zeroed {
        arena.grow_zeroed(self.ptr, old, new)
      } else {
        arena.grow(self.ptr, old, new)
      }
    };
    let Ok(block) = resized else {
      self.check();
      return self;
    };
    let common = size.min(old.size()).min(64);
    // SAFETY: So many bytes have come along.
    let first = unsafe { core::slice::from_raw_parts(block.cast::<u8>().as_ptr(), common) };
    assert!(first.iter().all(|&byte| byte == self.tag));
    let zeroed_from = (zeroed && size >= old.size()).then_some(old.size());
    Self::claim(block, new, self.tag.wrapping_add(1), zeroed_from)
  }
}

/// A thread that panics would leave the others waiting for it.
struct AbortOnPanic;

impl Drop for AbortOnPanic {
  fn drop(&mut self) {
    if thread::panicking() {
      std::eprintln!("a thread of the test has panicked");
      std::process::abort();
    }
  }
}

fn options(capacity: usize) -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(capacity),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(16 << 10)
        .with_initial_chunks(0),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(16 << 10))
}

/// Threads that live as long as the arena allocate, resize and free bursts of blocks of all classes. One block of
/// four is freed by another thread. After each round, nobody has the arena, and everything is checked.
///
/// The arena is so short that it refuses now and then, and there are fewer shards than threads if `shards` says so.
fn bursts<C: Config>(opts: ArenaOptions, threads: usize, shards: u16, seed: u64) {
  let opts = opts.with_sync(opts.sync().with_max_shards(shards));
  let arena = Arena::<C>::try_new(opts).unwrap();
  let fresh = arena.stats().pool().free_granules();
  let arena = RwLock::new(arena);
  let largest = C::SIZE_CLASSES.last().unwrap().ilog2() as usize;
  let (rounds, longest) = if cfg!(miri) { (6, 60) } else { (80, 2500) };
  // In these rounds, every block goes back, and the arena is emptied in one way or another after them.
  let is_last = |round: usize| round % 6 == 5 || round + 1 == rounds;
  let passed: Mutex<Vec<Taken>> = Mutex::new(Vec::new());
  let live = Mutex::new(0usize);
  let refused = Mutex::new(0usize);
  let at_once = Barrier::new(threads + 1);

  let work = |me: usize| {
    let _guard = AbortOnPanic;
    let mut rng = Rng(seed.wrapping_add(me as u64 * 0x1234_5678));
    let mut kept: Vec<Taken> = Vec::new();
    for round in 0..rounds {
      at_once.wait();
      let guard = arena.read().unwrap();
      let arena = &*guard;
      let mut burst = Vec::new();
      // Some bursts are of one class alone.
      let one = rng
        .next()
        .is_multiple_of(3)
        .then(|| rng.next() % (largest + 1));
      for _ in 0..rng.next() % longest {
        let power = 1 << one.unwrap_or_else(|| rng.next() % (largest + 1));
        let size = (power + rng.next() % power).min(1 << largest);
        let layout = Layout::from_size_align(size, 1 << (rng.next() % 7)).unwrap();
        let zeroed = rng.next().is_multiple_of(4);
        match Taken::new(arena, layout, rng.next() as u8, zeroed) {
          Some(block) => burst.push(block),
          None => *refused.lock().unwrap() += 1,
        }
        if rng.next().is_multiple_of(8)
          && let Some(block) = burst.pop()
        {
          let size = 1 + rng.next() % (2 * block.layout.size());
          burst.push(block.resize(arena, size, zeroed));
        }
      }
      match round % 3 {
        0 => {}
        1 => burst.reverse(),
        _ => rng.shuffle(&mut burst),
      }
      for block in burst {
        match rng.next() % 64 {
          0 => kept.push(block),
          1..17 => {
            let mut passed = passed.lock().unwrap();
            passed.push(block);
            let at = rng.next() % passed.len();
            let other = passed.swap_remove(at);
            drop(passed);
            other.free(arena);
          }
          _ => block.free(arena),
        }
      }
      if is_last(round) {
        for block in kept
          .drain(..)
          .chain(core::mem::take(&mut *passed.lock().unwrap()))
        {
          block.free(arena);
        }
      }
      *live.lock().unwrap() += kept.len();
      drop(guard);
      at_once.wait();
    }
  };

  thread::scope(|scope| {
    let _guard = AbortOnPanic;
    let work = &work;
    let threads: Vec<_> = (0..threads)
      .map(|me| scope.spawn(move || work(me)))
      .collect();
    for round in 0..rounds {
      at_once.wait();
      at_once.wait();
      let mut arena = arena.write().unwrap();
      let at_hand = arena.cell.verify_invariants();
      let stats = arena.stats();
      assert_eq!(stats.slab().unwrap().cached_slots(), at_hand);
      let live = core::mem::take(&mut *live.lock().unwrap()) + passed.lock().unwrap().len();
      assert_eq!(stats.region_live_allocs(), live);
      if is_last(round) {
        assert_eq!(live, 0);
        match round / 6 % 3 {
          0 => arena.reset(),
          1 => {
            arena.purge(PurgeMode::ToPool);
          }
          _ => {}
        }
        arena.cell.verify_invariants();
      }
    }
    // The end of the scope does not wait until they have given their shards up.
    for thread in threads {
      thread.join().unwrap();
    }
  });
  assert!(
    *refused.lock().unwrap() > 0 || cfg!(miri),
    "the arena is too long"
  );

  // Every thread has given its shard up. So a pass gives everything back.
  let mut arena = arena.into_inner().unwrap();
  arena.purge(PurgeMode::ToPool);
  assert_eq!(arena.cell.verify_invariants(), 0);
  assert_eq!(arena.stats().pool().free_granules(), fresh);
  assert!(arena.try_destroy().is_ok());
}

/// As many classes as there can be, from one word on.
struct EveryWord;

impl ClassList for EveryWord {
  const SIZES: &'static [usize] = &{
    let mut sizes = [0; 64];
    let mut at = 0;
    while at < sizes.len() {
      sizes[at] = (at + 1) * size_of::<usize>();
      at += 1;
    }
    sizes
  };
}

#[test]
fn bursts_of_several_threads_keep_drawers_and_pages_in_step() {
  let long = if cfg!(miri) { 40 } else { 512 };
  bursts::<Pages4K<Hybrid>>(options(long * 4096), 3, 2, 1);
  if cfg!(miri) {
    return;
  }
  // Every thread has a shard of its own.
  bursts::<Pages4K<Slab>>(options(long * 4096), 4, 8, 2);
  bursts::<Slab>(options(16 << 20), 4, 8, 3);
  bursts::<Detailed<Hybrid>>(options(16 << 20), 4, 3, 4);
  bursts::<Classes<Pages4K<Slab>, EveryWord>>(options(100 * 4096), 3, 3, 5);
  // The next owner of a slot finds nothing in it.
  let scrubbed = options(long * 4096);
  let scrubbed = scrubbed.with_memory(scrubbed.memory().with_zero_on_free(true));
  bursts::<Pages4K<Slab>>(scrubbed, 3, 3, 6);
  // Nobody makes a pass, and the stacks are drained late.
  let sync = SyncOptions::new()
    .with_scavenge_on_oom(false)
    .with_remote_drain_batch(0);
  bursts::<Pages4K<Hybrid>>(options(long * 4096).with_sync(sync), 3, 3, 7);
  // Without drawers, the bits of the pages and the stacks are what is left to check.
  let sync = SyncOptions::new().with_thread_cache(false);
  bursts::<Pages4K<Hybrid>>(options(long * 4096).with_sync(sync), 4, 3, 8);
  let slab = SlabOptions::new().with_empty_page_cache_limit(0);
  bursts::<Pages4K<Slab>>(options(long * 4096).with_slab(slab), 4, 4, 9);
}

/// A page has its bits in the descriptor, in words of its own, or in words below a level of summaries. Each slot is
/// handed out once, comes back in any order, and is handed out again.
#[test]
fn a_page_of_each_tier_hands_out_each_slot_once() {
  fn check<C: Config>(size: usize, tier: BitmapTier) {
    let class = ClassTable::<C>::class_for(size, 8).unwrap();
    let geom = ClassTable::<C>::SHARED_GEOM[class];
    assert_eq!(geom.tier, tier);
    let slots = geom.slot_cap as usize;
    let sync = SyncOptions::new().with_thread_cache(false);
    let mut arena = Arena::<C>::try_new(options(24 << C::GRANULE_SHIFT).with_sync(sync)).unwrap();
    let layout = Layout::from_size_align(size, 8).unwrap();
    let mut rng = Rng(size as u64);
    let mut blocks: Vec<Taken> = Vec::new();
    for round in 0..4 {
      while blocks.len() < slots {
        blocks.push(Taken::new(&arena, layout, blocks.len() as u8, round % 2 == 1).unwrap());
      }
      arena.cell.verify_invariants();
      let slab = arena.stats().slab().unwrap();
      assert_eq!((slab.full_pages(), slab.partial_pages()), (1, 0));
      rng.shuffle(&mut blocks);
      // Of the last round, nothing is left.
      let left = [slots - 1, slots / 2, 1, 0][round];
      for block in blocks.drain(left..) {
        block.free(&arena);
      }
      arena.cell.verify_invariants();
      let slab = arena.stats().slab().unwrap();
      assert_eq!(slab.live_slots(), left);
      assert_eq!(slab.partial_pages(), usize::from(left != 0));
    }
    assert!(arena.try_destroy().is_ok());
  }

  check::<Pages4K<Slab>>(64, BitmapTier::TierA);
  // Miri takes long for each slot, and those of 32 bytes need words of their own as well.
  check::<Pages4K<Slab>>(if cfg!(miri) { 32 } else { 8 }, BitmapTier::TierB);
  if !cfg!(miri) {
    check::<Slab>(8, BitmapTier::TierC);
  }
}

/// An arena whose memory has to be there from the start has the places of all drawers in memory as well. Miri says so if
/// one of them was never written.
#[test]
fn a_strict_arena_writes_every_place_at_the_start() {
  let capacity = 40 * 4096;
  let memory = options(capacity).memory();
  let on = SyncOptions::new()
    .with_max_shards(3)
    .with_thread_cache(true);
  for opts in [
    options(capacity).with_memory(memory.with_prefault(PreFault::All)),
    ArenaOptions::strict(capacity).with_memory(memory),
  ] {
    let arena = Arena::<Pages4K<Slab>>::try_new(opts.with_sync(on)).unwrap();
    let shards = arena.cell.shards.as_slice();
    let drawers: Vec<_> = shards.iter().filter_map(|slot| slot.drawers()).collect();
    assert_eq!(drawers.len(), 3);
    for drawers in drawers {
      assert!(drawers.places_are_written::<Pages4K<Slab>>());
    }
  }
}

/// Calls `check` with so much memory around an address that can be an alignment, and with this address.
#[cfg(miri)]
fn around_an_alignment(len: usize, check: impl FnOnce(&mut [MaybeUninit<u8>], usize)) {
  #[repr(align(4096))]
  struct Page(#[allow(dead_code)] [u8; 4096]);

  // Addresses are low there, so there is one among so many.
  let mut pages = std::boxed::Box::<[Page]>::new_uninit_slice(1 << 18);
  let start = pages.as_ptr().addr();
  let middle = (start + len).next_power_of_two();
  let first = (middle - len / 2 - start) / size_of::<Page>();
  let memory = pages[first..][..len / size_of::<Page>()].as_mut_ptr();
  // SAFETY: So many pages are so many bytes, and nobody else has them. None of them has to be written before.
  check(
    unsafe { core::slice::from_raw_parts_mut(memory.cast(), len) },
    middle,
  );
}

/// Calls `check` with so much memory around an address that can be an alignment, and with this address.
#[cfg(all(unix, not(miri)))]
fn around_an_alignment(len: usize, check: impl FnOnce(&mut [MaybeUninit<u8>], usize)) {
  use rustix::mm::{MapFlags, ProtFlags, mmap_anonymous, munmap};

  let map = |middle: usize| {
    let at = core::ptr::without_provenance_mut(middle - len / 2);
    let access = ProtFlags::READ | ProtFlags::WRITE;
    // SAFETY: Without `FIXED`, it takes the place of nothing else.
    let memory = unsafe { mmap_anonymous(at, len, access, MapFlags::PRIVATE) }.ok()?;
    if memory == at {
      return Some((memory, middle));
    }
    // SAFETY: Nobody else knows this memory.
    unsafe { munmap(memory, len) }.unwrap();
    None
  };
  let Some((memory, middle)) = (28..usize::BITS - 1).find_map(|shift| map(1 << shift)) else {
    if cfg!(target_os = "linux") {
      panic!("no such address is free");
    }
    return;
  };
  // SAFETY: The memory is new, and stays until the arena has gone.
  check(
    unsafe { core::slice::from_raw_parts_mut(memory.cast(), len) },
    middle,
  );
  // SAFETY: Nobody uses it any more.
  unsafe { munmap(memory, len) }.unwrap();
}

/// A block without bytes has its alignment for an address, and here a page begins there. Whoever frees it does not
/// free the block at the start of that page. The blocks of that page can lie at hand like others, but only as the shard
/// has handed them out: one that is freed goes back to the page at once.
#[cfg(any(miri, unix))]
#[test]
fn a_block_without_bytes_is_none_of_the_page_at_its_address() {
  around_an_alignment(16 * 4096, |memory, middle| {
    let opts = ArenaOptions::new().with_sync(SyncOptions::new().with_max_shards(2));
    let mut arena = Arena::<Pages4K<Slab>>::try_from_slice(memory, opts).unwrap();
    let layout = Layout::from_size_align(64, 8).unwrap();
    let mut blocks: Vec<Taken> = Vec::new();
    while blocks
      .last()
      .is_none_or(|last| last.ptr.addr().get() != middle)
    {
      blocks.push(Taken::new(&arena, layout, blocks.len() as u8, false).unwrap());
    }
    arena.cell.verify_invariants();
    let first = blocks.pop().unwrap();
    blocks.pop().unwrap().free(&arena);
    let at_hand = arena.cell.verify_invariants();

    let no_bytes = Layout::from_size_align(0, middle).unwrap();
    let empty = arena.allocate(no_bytes).unwrap().cast::<u8>();
    assert_eq!(empty.addr().get(), middle);
    // SAFETY: The arena has just given it out.
    unsafe { arena.deallocate(empty, no_bytes) };
    assert_eq!(arena.cell.verify_invariants(), at_hand);
    first.free(&arena);
    assert_eq!(arena.cell.verify_invariants(), at_hand);

    for block in blocks {
      block.free(&arena);
    }
    arena.cell.verify_invariants();
    assert!(arena.try_destroy().is_ok());
  });
}
