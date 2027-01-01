//! W8: blocks that are freed and allocated again, in several threads that share an arena with the default options.
//!
//! Every row is named after its pattern and the number of its threads.
//!
//! - `own-512`, `own-4096`: each thread has a table of so many blocks. Each step frees a random one and allocates
//!   another. The sizes are those of W2, 16 bytes to 4 KiB with each power of two equally often.
//! - `pass-512`, `pass-4096`: the same, but every fourth block goes to the next thread, which frees it.
//! - `small-4096`: as `own`, with blocks of 8 to 32 bytes. `smallpass-4096`: as `pass`, with such blocks. Two threads
//!   can write to the same cache line then.
//! - `burst-32`, `burst-1000`: each thread allocates so many blocks and frees them, the last one first and in the
//!   order of allocation.
//! - `deep-10000`, `fifo-10000`, `random-10000`: bursts of 10,000 blocks with the sizes of W1, freed the last one
//!   first, in the order of allocation, and in a random one.
//! - `handover`: one thread allocates, and the other one frees and does nothing else.
//! - `workers`: the same, but the thread that frees has allocated a block in the arena before.
//! - `ring`: each thread allocates for the next one, and frees all that comes from the one before.
//! - `short`: a thread allocates, and starts a hundred others for that, one after the other. Each of them frees 10
//!   blocks and ends.
//! - `crowd`: a thread allocates for 80 others that only free. The arena has 64 shards.
//! - `turns-512`: a thread uses two arenas in turn, with a table in each of them.
//!
//! The threads that `short` and `crowd` start themselves are not in the number of a row.
//!
//! The arena is `rarena`. `locked` is one without drawers: there, each block takes the lock of its shard.
//!
//! A step is a free and an allocation. The program writes the first and the last word of each block and checks them
//! before it frees the block. The slowest thread decides how long a sample takes.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  cell::UnsafeCell,
  hint::black_box,
  mem::MaybeUninit,
  ptr::NonNull,
  sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};
use std::{
  alloc::System,
  sync::{Arc, Mutex},
  thread,
  time::Instant,
};

use rarena_allocator::arena::{
  Arena as SharedArena, ArenaOptions, Config, EpochOptions, Hybrid, MemoryOptions, PurgeMode,
  SyncOptions, TlsfOptions,
};

#[path = "../tests/support/mod.rs"]
mod support;

use support::config::Detailed;

const ROWS: [&str; 28] = [
  "own-512-1",
  "own-512-2",
  "own-512-4",
  "pass-512-2",
  "pass-512-4",
  "own-4096-1",
  "own-4096-2",
  "own-4096-4",
  "pass-4096-2",
  "pass-4096-4",
  "small-4096-1",
  "burst-32-1",
  "burst-1000-1",
  "deep-10000-1",
  "fifo-10000-1",
  "random-10000-1",
  "small-4096-4",
  "burst-32-4",
  "burst-1000-4",
  "deep-10000-4",
  "smallpass-4096-2",
  "handover-2",
  "workers-2",
  "ring-3",
  "short-1",
  "crowd-1",
  "turns-512-1",
  // More threads than processors, so the system stops some of them with full drawers.
  "own-512-16",
];

/// In every sample, each thread takes so many steps. That is a millisecond or two, so an interrupt does not weigh
/// much.
const STEPS: usize = 100_000;

/// The blocks that somebody else has written to.
static OVERWRITTEN: AtomicUsize = AtomicUsize::new(0);

/// One thread's way to an allocator.
trait Target {
  fn alloc(&mut self, layout: Layout) -> NonNull<u8>;
  /// # Safety
  /// `ptr` is a live block of the same allocator with this layout.
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout);
}

type Arena<C = Hybrid> = SharedArena<'static, C>;

pub struct Shared<'a, C: Config = Hybrid>(&'a Arena<C>);

impl<C: Config> Target for Shared<'_, C> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> NonNull<u8> {
    self
      .0
      .allocate(layout)
      .expect("room in the arena")
      .cast::<u8>()
  }

  #[inline(always)]
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: The caller promises the same.
    unsafe { self.0.deallocate(ptr, layout) }
  }
}

/// An allocator that knows no arena.
#[derive(Clone, Copy)]
struct Global<G>(G);

impl<G: GlobalAlloc> Target for Global<G> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> NonNull<u8> {
    // SAFETY: No layout here is empty.
    NonNull::new(unsafe { self.0.alloc(layout) }).expect("memory")
  }

  #[inline(always)]
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: The caller promises the same.
    unsafe { self.0.dealloc(ptr.as_ptr(), layout) }
  }
}

#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
  fn of_thread(me: usize) -> Self {
    Self(0x5241_5245_4E41_0008 ^ (me as u64).wrapping_mul(0x9E37_79B9))
  }

  #[inline(always)]
  fn next(&mut self) -> u64 {
    self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = self.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
  }
}

/// The sizes of W2: 16 bytes to 4 KiB, each power of two equally often.
const WIDE: u8 = 0;
/// 8 to 32 bytes.
const SMALL: u8 = 1;
/// The sizes of W1: powers of two from 16 bytes to 512.
const POWERS: u8 = 2;

#[inline(always)]
fn size<const SIZES: u8>(random: u64) -> usize {
  match SIZES {
    SMALL => 8 * (1 + (random >> 62) as usize),
    POWERS => 16 << (random % 6),
    _ => {
      let power = 16usize << ((random >> 56) % 9);
      let rest = if power == 4096 {
        0
      } else {
        (power * (random & 0xFFFF) as usize) >> 16
      };
      (power + rest + 7) & !7
    }
  }
}

#[derive(Clone, Copy)]
struct Block {
  ptr: NonNull<u8>,
  size: usize,
  tag: u64,
}

// SAFETY: The memory of a block belongs to whoever has the block.
unsafe impl Send for Block {}

impl Block {
  #[inline(always)]
  fn new<const SIZES: u8>(target: &mut impl Target, random: &mut SplitMix64) -> Self {
    let size = size::<SIZES>(random.next());
    let tag = random.next();
    // SAFETY: The size is a multiple of 8, and small.
    let ptr = target.alloc(unsafe { Layout::from_size_align_unchecked(size, 8) });
    // SAFETY: The block has at least 8 bytes and is aligned to 8.
    unsafe {
      ptr.byte_add(size - 8).cast::<u64>().write(!tag);
      ptr.cast::<u64>().write(tag);
    }
    Self { ptr, size, tag }
  }

  /// # Safety
  /// The block came from the allocator of `target`, and nobody frees it again.
  #[inline(always)]
  unsafe fn free(self, target: &mut impl Target) {
    // SAFETY: `new` has written both words. In a block of 8 bytes, they are one.
    let (first, last) = unsafe {
      let last = self.ptr.byte_add(self.size - 8).cast::<u64>();
      (self.ptr.cast::<u64>().read(), last.read())
    };
    if first != self.tag || (self.size != 8 && last != !self.tag) {
      overwritten();
    }
    // SAFETY: As the caller promises.
    unsafe { target.free(self.ptr, Layout::from_size_align_unchecked(self.size, 8)) };
  }
}

#[cold]
#[inline(never)]
fn overwritten() {
  OVERWRITTEN.fetch_add(1, Ordering::Relaxed);
}

/// Alone in its cache lines.
#[repr(align(128))]
struct Padded<T>(T);

/// Blocks on their way from one thread to the next.
struct Ring {
  head: Padded<AtomicUsize>,
  tail: Padded<AtomicUsize>,
  blocks: Box<[UnsafeCell<MaybeUninit<Block>>]>,
}

// SAFETY: One thread writes at the tail and one reads at the head, and both publish that with a release.
unsafe impl Sync for Ring {}

impl Ring {
  const LEN: usize = 8192;
  /// How many blocks can be on their way where nobody waits. They pile up while the system does not let the next
  /// thread run. With four threads on three processors that is always so for one of them, and an arena of 64 MiB
  /// cannot hold four full rings.
  const PASSED: usize = 1024;

  fn new() -> Self {
    let place = || UnsafeCell::new(MaybeUninit::uninit());
    Self {
      head: Padded(AtomicUsize::new(0)),
      tail: Padded(AtomicUsize::new(0)),
      blocks: std::iter::repeat_with(place).take(Self::LEN).collect(),
    }
  }

  /// `false` if `most` blocks are on their way already. That is `Ring::LEN` at most. Only one thread calls this.
  #[inline(always)]
  fn push(&self, block: Block, most: usize) -> bool {
    let tail = self.tail.0.load(Ordering::Relaxed);
    if tail.wrapping_sub(self.head.0.load(Ordering::Acquire)) == most {
      return false;
    }
    // SAFETY: The place belongs to this thread until the store below.
    unsafe { (*self.blocks[tail % Self::LEN].get()).write(block) };
    self.tail.0.store(tail.wrapping_add(1), Ordering::Release);
    true
  }

  /// Only one thread calls this.
  #[inline(always)]
  fn pop(&self) -> Option<Block> {
    let head = self.head.0.load(Ordering::Relaxed);
    if head == self.tail.0.load(Ordering::Acquire) {
      return None;
    }
    // SAFETY: The other thread has written the place, and the store below gives it back.
    let block = unsafe { (*self.blocks[head % Self::LEN].get()).assume_init_read() };
    self.head.0.store(head.wrapping_add(1), Ordering::Release);
    Some(block)
  }
}

/// One thread's part of a row.
trait Row {
  /// Takes `steps` steps, or a few more to end with a whole burst. Returns how many it were.
  fn run(&mut self, steps: usize) -> usize;
  /// Frees what the thread has itself.
  fn clear(&mut self);
  /// Frees what the thread before has sent, once that one has cleared up.
  fn finish(&mut self) {}
}

/// Replaces random blocks of a table. If `PASS`, every fourth one goes to the next thread.
struct Table<'a, T, const SIZES: u8, const PASS: bool> {
  target: T,
  blocks: Vec<Block>,
  random: SplitMix64,
  /// To the next thread, and from the one before.
  rings: [&'a Ring; 2],
}

impl<'a, T: Target, const SIZES: u8, const PASS: bool> Table<'a, T, SIZES, PASS> {
  /// `len` is a power of two.
  fn new(mut target: T, len: usize, me: usize, rings: [&'a Ring; 2]) -> Self {
    let mut random = SplitMix64::of_thread(me);
    let blocks = (0..len)
      .map(|_| Block::new::<SIZES>(&mut target, &mut random))
      .collect();
    Self {
      target,
      blocks,
      random,
      rings,
    }
  }

  #[inline(always)]
  fn step(&mut self, step: usize) {
    let at = self.random.next() as usize & (self.blocks.len() - 1);
    let old = self.blocks[at];
    if PASS && step.is_multiple_of(4) {
      let [next, before] = self.rings;
      if !next.push(old, Ring::PASSED) {
        // SAFETY: Another block takes the place of this one.
        unsafe { old.free(&mut self.target) };
      }
      // Two at once, so that the ring never stays full.
      for block in [(); 2].iter().map_while(|()| before.pop()) {
        // SAFETY: The other thread has given it away.
        unsafe { block.free(&mut self.target) };
      }
    } else {
      // SAFETY: Another block takes the place of this one.
      unsafe { old.free(&mut self.target) };
    }
    self.blocks[at] = Block::new::<SIZES>(&mut self.target, &mut self.random);
  }
}

impl<T: Target, const SIZES: u8, const PASS: bool> Row for Table<'_, T, SIZES, PASS> {
  #[inline(never)]
  fn run(&mut self, steps: usize) -> usize {
    (0..steps).for_each(|step| self.step(step));
    steps
  }

  fn clear(&mut self) {
    for block in self.blocks.drain(..) {
      // SAFETY: Each block of the table is live once.
      unsafe { block.free(&mut self.target) };
    }
  }

  fn finish(&mut self) {
    while let Some(block) = self.rings[1].pop() {
      // SAFETY: The other thread has given it away.
      unsafe { block.free(&mut self.target) };
    }
  }
}

/// Two tables, one step in each of them in turn.
struct Turns<A, B>(A, B);

impl<'a, T: Target> Row for Turns<Table<'a, T, WIDE, false>, Table<'a, T, WIDE, false>> {
  #[inline(never)]
  fn run(&mut self, steps: usize) -> usize {
    for step in 0..steps / 2 {
      self.0.step(step);
      self.1.step(step);
    }
    steps
  }

  fn clear(&mut self) {
    self.0.clear();
    self.1.clear();
  }
}

/// The order of the frees in a burst: the last block first, the first one first, or a random one, which is the same
/// each time.
const REVERSE: u8 = 0;
const SAME: u8 = 1;
const RANDOM: u8 = 2;

/// Allocates so many blocks, and frees them all.
struct Burst<T, const SIZES: u8, const ORDER: u8> {
  target: T,
  blocks: Vec<Block>,
  order: Vec<u32>,
  random: SplitMix64,
  len: usize,
}

impl<T: Target, const SIZES: u8, const ORDER: u8> Burst<T, SIZES, ORDER> {
  fn new(target: T, len: usize, me: usize) -> Self {
    let mut random = SplitMix64(0x5241_5245_4E41_0011);
    let mut order: Vec<u32> = (0..len as u32).collect();
    for at in (1..len).rev() {
      order.swap(at, random.next() as usize % (at + 1));
    }
    Self {
      target,
      blocks: Vec::with_capacity(len),
      order,
      random: SplitMix64::of_thread(me),
      len,
    }
  }
}

impl<T: Target, const SIZES: u8, const ORDER: u8> Row for Burst<T, SIZES, ORDER> {
  #[inline(never)]
  fn run(&mut self, steps: usize) -> usize {
    let bursts = steps.div_ceil(self.len);
    for _ in 0..bursts {
      for _ in 0..self.len {
        let block = Block::new::<SIZES>(&mut self.target, &mut self.random);
        self.blocks.push(block);
      }
      // SAFETY: Each order has every block once, and the list is cleared afterwards.
      unsafe {
        match ORDER {
          SAME => {
            for block in &self.blocks {
              block.free(&mut self.target);
            }
          }
          RANDOM => {
            for &at in &self.order {
              self.blocks[at as usize].free(&mut self.target);
            }
          }
          _ => {
            for block in self.blocks.iter().rev() {
              block.free(&mut self.target);
            }
          }
        }
      }
      self.blocks.clear();
    }
    bursts * self.len
  }

  fn clear(&mut self) {}
}

/// The first thread allocates, and the second one frees.
struct Handover<'a, T> {
  target: T,
  random: SplitMix64,
  me: usize,
  rings: [&'a Ring; 2],
}

impl<'a, T: Target> Handover<'a, T> {
  fn new(mut target: T, me: usize, allocates: bool, rings: [&'a Ring; 2]) -> Self {
    let mut random = SplitMix64::of_thread(me);
    if allocates {
      let block = Block::new::<WIDE>(&mut target, &mut random);
      // SAFETY: The block is new.
      unsafe { block.free(&mut target) };
    }
    Self {
      target,
      random,
      me,
      rings,
    }
  }
}

impl<T: Target> Row for Handover<'_, T> {
  #[inline(never)]
  fn run(&mut self, steps: usize) -> usize {
    let [next, before] = self.rings;
    for _ in 0..steps {
      if self.me == 0 {
        let block = Block::new::<WIDE>(&mut self.target, &mut self.random);
        while !next.push(block, Ring::LEN) {
          wait();
        }
      } else {
        let block = loop {
          match before.pop() {
            Some(block) => break block,
            None => wait(),
          }
        };
        // SAFETY: The other thread has given it away.
        unsafe { block.free(&mut self.target) };
      }
    }
    steps
  }

  fn clear(&mut self) {}
}

/// Each thread allocates for the next one, and frees what comes from the one before.
struct Around<'a, T> {
  target: T,
  random: SplitMix64,
  rings: [&'a Ring; 2],
}

impl<T: Target> Row for Around<'_, T> {
  #[inline(never)]
  fn run(&mut self, steps: usize) -> usize {
    let [next, before] = self.rings;
    for _ in 0..steps {
      let block = Block::new::<WIDE>(&mut self.target, &mut self.random);
      if !next.push(block, Ring::PASSED) {
        // SAFETY: The block is new, and the next thread has no room for it.
        unsafe { block.free(&mut self.target) };
      }
      // Two at once, so that the ring never stays full.
      for block in [(); 2].iter().map_while(|()| before.pop()) {
        // SAFETY: The other thread has given it away.
        unsafe { block.free(&mut self.target) };
      }
    }
    steps
  }

  fn clear(&mut self) {}

  fn finish(&mut self) {
    while let Some(block) = self.rings[1].pop() {
      // SAFETY: The other thread has given it away.
      unsafe { block.free(&mut self.target) };
    }
  }
}

/// A thread allocates 10 blocks for another one, which frees them and ends. That a hundred times.
struct Short<T> {
  target: T,
  random: SplitMix64,
}

impl<T: Target + Send> Row for Short<T> {
  #[inline(never)]
  fn run(&mut self, _: usize) -> usize {
    for _ in 0..100 {
      let blocks = [(); 10].map(|()| Block::new::<WIDE>(&mut self.target, &mut self.random));
      let target = &mut self.target;
      thread::scope(|scope| {
        let short = scope.spawn(move || {
          for block in blocks {
            // SAFETY: The first thread has given it away.
            unsafe { block.free(target) };
          }
        });
        // Its thread-local storage is gone after this, and not at the end of the scope.
        short.join().expect("a thread");
      });
    }
    1000
  }

  fn clear(&mut self) {}
}

/// How many threads only free, and how many blocks each of them gets at once.
const CROWD: usize = 80;
const SHARE: usize = 250;

/// A thread allocates for a crowd of others that only free. They live as long as the row.
struct Crowd<T> {
  target: T,
  random: SplitMix64,
  /// What each of the others frees next. It ends when there is nothing.
  work: Arc<[Mutex<Vec<Block>>]>,
  /// All of them wait here before their work and after it.
  gate: Arc<std::sync::Barrier>,
  threads: Vec<thread::JoinHandle<()>>,
}

impl<T: Target + Send> Crowd<T> {
  fn new(make: impl Fn(usize) -> T, me: usize) -> Self {
    let work: Arc<[Mutex<Vec<Block>>]> = (0..CROWD).map(|_| Mutex::default()).collect();
    let gate = Arc::new(std::sync::Barrier::new(CROWD + 1));
    let threads = (0..CROWD).map(|at| {
      let (mut target, work, gate) = (make(0), Arc::clone(&work), Arc::clone(&gate));
      let frees = move || {
        loop {
          gate.wait();
          let mut blocks = work[at].lock().expect("no thread has panicked");
          if blocks.is_empty() {
            return;
          }
          for block in blocks.drain(..) {
            // SAFETY: The first thread has given it away.
            unsafe { block.free(&mut target) };
          }
          drop(blocks);
          gate.wait();
        }
      };
      // SAFETY: `drop` waits for the thread, so the arena is still there when it ends.
      unsafe { thread::Builder::new().spawn_unchecked(frees) }.expect("a thread")
    });
    Self {
      target: make(0),
      random: SplitMix64::of_thread(me),
      threads: threads.collect(),
      work,
      gate,
    }
  }
}

impl<T: Target> Row for Crowd<T> {
  #[inline(never)]
  fn run(&mut self, _: usize) -> usize {
    for work in &*self.work {
      let mut blocks = work.lock().expect("no thread has panicked");
      let new = || Block::new::<WIDE>(&mut self.target, &mut self.random);
      blocks.extend(std::iter::repeat_with(new).take(SHARE));
    }
    self.gate.wait();
    self.gate.wait();
    CROWD * SHARE
  }

  fn clear(&mut self) {}
}

impl<T> Drop for Crowd<T> {
  fn drop(&mut self) {
    self.gate.wait();
    for thread in self.threads.drain(..) {
      thread.join().expect("a thread");
    }
  }
}

/// Lets the other thread run, which may need this processor.
#[cold]
fn wait() {
  for _ in 0..64 {
    core::hint::spin_loop();
  }
  thread::yield_now();
}

/// `make` makes a way to the first allocator of the row, or to the second one.
fn row_of<'a, T: Target + Send + 'a>(
  row: &str,
  make: impl Fn(usize) -> T,
  me: usize,
  rings: [&'a Ring; 2],
) -> Box<dyn Row + 'a> {
  let (pattern, _) = parts(row);
  let target = make(0);
  match pattern {
    "own-512" => Box::new(Table::<T, WIDE, false>::new(target, 512, me, rings)),
    "own-4096" => Box::new(Table::<T, WIDE, false>::new(target, 4096, me, rings)),
    "pass-512" => Box::new(Table::<T, WIDE, true>::new(target, 512, me, rings)),
    "pass-4096" => Box::new(Table::<T, WIDE, true>::new(target, 4096, me, rings)),
    "small-4096" => Box::new(Table::<T, SMALL, false>::new(target, 4096, me, rings)),
    "smallpass-4096" => Box::new(Table::<T, SMALL, true>::new(target, 4096, me, rings)),
    "burst-32" => Box::new(Burst::<T, WIDE, REVERSE>::new(target, 32, me)),
    "burst-1000" => Box::new(Burst::<T, WIDE, SAME>::new(target, 1000, me)),
    "deep-10000" => Box::new(Burst::<T, POWERS, REVERSE>::new(target, 10_000, me)),
    "fifo-10000" => Box::new(Burst::<T, POWERS, SAME>::new(target, 10_000, me)),
    "random-10000" => Box::new(Burst::<T, POWERS, RANDOM>::new(target, 10_000, me)),
    "turns-512" => Box::new(Turns(
      Table::<T, WIDE, false>::new(target, 512, me, rings),
      Table::<T, WIDE, false>::new(make(1), 512, me + 1, rings),
    )),
    "handover" | "workers" => Box::new(Handover::new(target, me, pattern == "workers", rings)),
    "ring" => Box::new(Around {
      target,
      random: SplitMix64::of_thread(me),
      rings,
    }),
    "short" => Box::new(Short {
      target,
      random: SplitMix64::of_thread(me),
    }),
    "crowd" => Box::new(Crowd::new(make, me)),
    other => panic!("there is no row {other}"),
  }
}

/// The pattern of a row, and how many threads it has.
fn parts(row: &str) -> (&str, usize) {
  let (pattern, threads) = row.rsplit_once('-').expect("a pattern and its threads");
  (pattern, threads.parse().expect("a number of threads"))
}

/// An allocator, and what its threads share.
struct Side<'a> {
  name: &'a str,
  arenas: [Option<Arena>; 2],
  rings: Vec<Ring>,
}

impl<'a> Side<'a> {
  fn new(name: &'a str, row: &str) -> Self {
    let mut sync = SyncOptions::new().with_thread_cache(name != "locked");
    if row.starts_with("crowd") {
      sync = sync.with_max_shards(64);
    }
    let opts = ArenaOptions::new().with_sync(sync);
    let is_arena = name == "rarena" || name == "locked";
    let has_arena =
      |used: bool| (used && is_arena).then(|| Arena::try_new(opts).expect("an arena of 64 MiB"));
    Self {
      name,
      arenas: [has_arena(true), has_arena(row.starts_with("turns"))],
      rings: std::iter::repeat_with(Ring::new)
        .take(parts(row).1)
        .collect(),
    }
  }

  /// Whether this system has the allocator.
  fn exists(name: &str) -> bool {
    let has_mimalloc = cfg!(all(
      not(miri),
      not(target_family = "wasm"),
      any(unix, windows)
    ));
    let has_jemalloc = has_mimalloc && cfg!(all(unix, not(target_os = "android")));
    name != "mimalloc3" && name != "jemalloc"
      || has_mimalloc && name == "mimalloc3"
      || has_jemalloc && name == "jemalloc"
  }

  /// The part of the thread `me`. The thread makes it itself.
  fn row(&self, row: &str, me: usize) -> Box<dyn Row + '_> {
    let count = self.rings.len();
    let rings = [&self.rings[me], &self.rings[(me + count - 1) % count]];
    match (self.name, &self.arenas) {
      (_, [Some(arena), other]) => {
        let arenas = [arena, other.as_ref().unwrap_or(arena)];
        row_of(row, |at| Shared(arenas[at]), me, rings)
      }
      ("system", _) => row_of(row, |_| Global(System), me, rings),
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      ("mimalloc3", _) => row_of(row, |_| Global(mimalloc::MiMalloc), me, rings),
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      ("jemalloc", _) => row_of(row, |_| Global(tikv_jemallocator::Jemalloc), me, rings),
      (name, _) => panic!("no contender {name} here"),
    }
  }

  fn check(&self, row: &str) {
    for arena in self.arenas.iter().flatten() {
      assert_eq!(arena.stats().total_live_allocs(), 0, "{row}");
    }
    let overwritten = OVERWRITTEN.load(Ordering::Relaxed);
    assert_eq!(overwritten, 0, "{row}, {}", self.name);
  }
}

/// Threads that begin together. They spin, because waking a thread takes as long as thousands of steps.
struct Barrier {
  threads: usize,
  waiting: Padded<AtomicUsize>,
  round: Padded<AtomicUsize>,
}

impl Barrier {
  fn new(threads: usize) -> Self {
    Self {
      threads,
      waiting: Padded(AtomicUsize::new(0)),
      round: Padded(AtomicUsize::new(0)),
    }
  }

  fn wait(&self) {
    let round = self.round.0.load(Ordering::Acquire);
    if self.waiting.0.fetch_add(1, Ordering::AcqRel) + 1 == self.threads {
      self.waiting.0.store(0, Ordering::Relaxed);
      self.round.0.store(round.wrapping_add(1), Ordering::Release);
      return;
    }
    let mut spins = 0;
    while self.round.0.load(Ordering::Acquire) == round {
      spins += 1;
      if spins < 1 << 14 {
        core::hint::spin_loop();
      } else {
        thread::yield_now();
      }
    }
  }
}

/// Runs the sides on the same threads, in the order that `turns` says, and returns how long each turn took, in
/// nanoseconds for a step of one thread. The first `warm` turns do not count.
fn time(row: &str, sides: &[Side<'_>], turns: &[usize], warm: usize) -> Vec<f64> {
  let (_, threads) = parts(row);
  let times: Vec<AtomicU64> = turns.iter().map(|_| AtomicU64::new(0)).collect();
  let barrier = Barrier::new(threads);
  thread::scope(|scope| {
    for me in 0..threads {
      let (times, barrier) = (&times, &barrier);
      scope.spawn(move || {
        let mut rows: Vec<_> = sides.iter().map(|side| side.row(row, me)).collect();
        for (&side, time) in turns.iter().zip(times) {
          barrier.wait();
          let start = Instant::now();
          let steps = rows[side].run(STEPS);
          let picoseconds = start.elapsed().as_nanos() as u64 * 1000 / steps as u64;
          time.fetch_max(picoseconds, Ordering::Relaxed);
        }
        barrier.wait();
        rows.iter_mut().for_each(|row| row.clear());
        barrier.wait();
        rows.iter_mut().for_each(|row| row.finish());
      });
    }
  });
  let times = times.into_iter().skip(warm);
  times
    .map(|time| time.into_inner() as f64 / 1000.0)
    .collect()
}

fn run_verify() {
  for row in ROWS {
    let names = ["rarena", "locked", "system", "mimalloc3", "jemalloc"];
    let names = names.into_iter().filter(|name| Side::exists(name));
    let sides: Vec<_> = names.map(|name| Side::new(name, row)).collect();
    let turns: Vec<usize> = (0..2 * sides.len())
      .map(|turn| turn % sides.len())
      .collect();
    assert_eq!(time(row, &sides, &turns, 0).len(), turns.len());
    sides.iter().for_each(|side| side.check(row));
  }

  // The control: somebody writes to a block of the table.
  let side = Side::new("rarena", "own-512-1");
  let arena = Shared(side.arenas[0].as_ref().expect("an arena"));
  let mut table = Table::<_, SMALL, false>::new(arena, 8, 0, [&side.rings[0]; 2]);
  // SAFETY: The block is live, and it has at least 8 bytes.
  unsafe {
    let word = table.blocks[3].ptr.cast::<u64>();
    word.write(!word.read());
  }
  table.clear();
  assert_eq!(OVERWRITTEN.load(Ordering::Relaxed), 1);
  println!("w8_threads --verify: PASS");
}

/// Compares the arena `ours` with the allocator `name`.
fn run_abba(row: &str, ours: &str, name: &str, blocks: usize, samples: usize) {
  let sides = [Side::new(ours, row), Side::new(name, row)];
  let warm = 10;
  let halves = [("a1", 0), ("b1", 1), ("b2", 1), ("a2", 0)];
  let mut turns: Vec<usize> = (0..warm).map(|turn| turn % 2).collect();
  for _ in 0..blocks {
    for (_, side) in halves {
      turns.extend([side].repeat(samples));
    }
  }
  let times = time(row, &sides, &turns, warm);
  sides.iter().for_each(|side| side.check(row));
  let blocks: Vec<String> = times
    .chunks(4 * samples)
    .map(|times| {
      let halves: Vec<String> = halves
        .iter()
        .zip(times.chunks(samples))
        .map(|((half, _), times)| {
          let times: Vec<String> = times.iter().map(|time| format!("{time:.4}")).collect();
          format!("\"{half}\":[{}]", times.join(","))
        })
        .collect();
      format!("{{{}}}", halves.join(","))
    })
    .collect();
  println!("{{\"blocks\":[{}]}}", blocks.join(","));
}

/// How much the threads of a row keep at hand, and how much of the arena they use, when each one has taken some
/// steps.
fn run_at_hand(row: &str) {
  let side = Side::new("rarena", row);
  let (_, threads) = parts(row);
  let barrier = Barrier::new(threads);
  thread::scope(|scope| {
    for me in 0..threads {
      let (side, barrier) = (&side, &barrier);
      scope.spawn(move || {
        let mut work = side.row(row, me);
        work.run(10 * STEPS);
        barrier.wait();
        if me == 0 {
          let stats = side.arenas[0].as_ref().expect("an arena").stats();
          let slab = stats.slab().expect("a slab engine");
          println!(
            "{row}: {} blocks of {} KiB at hand, {} KiB are live, {} KiB of {} KiB are free",
            slab.cached_slots(),
            slab.cached_slot_bytes() >> 10,
            slab.live_slot_bytes() >> 10,
            (stats.pool().free_granules() as usize) << 6,
            stats.pool().data_bytes() >> 10,
          );
        }
        barrier.wait();
        work.clear();
        barrier.wait();
        work.finish();
      });
    }
  });
  side.check(row);
}

/// How many steps Callgrind counts, after ten times as many.
const COUNTED: usize = 1000;

/// A table of 512 blocks in one thread, in an arena with drawers or without.
pub struct Own<'a, C: Config>(Table<'a, Shared<'a, C>, WIDE, false>);

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w8_own_hot_nometrics(row: &mut Own<'_, Hybrid>) {
  row.0.run(COUNTED);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w8_own_hot_detailed(row: &mut Own<'_, Detailed<Hybrid>>) {
  row.0.run(COUNTED);
}

/// A short arena, whose engines take little at once.
fn short_options() -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(MemoryOptions::new().with_virtual_capacity(8 << 20))
    .with_epoch(EpochOptions::new().with_chunk_size(64 << 10))
    .with_tlsf(TlsfOptions::new().with_span_size(256 << 10))
}

fn count_own<C: Config>(thread_cache: bool, hot: fn(&mut Own<'_, C>)) {
  let sync = SyncOptions::new().with_thread_cache(thread_cache);
  let arena = Arena::<C>::try_new(short_options().with_sync(sync)).expect("an arena");
  let ring = Ring::new();
  let mut row = Own(Table::new(Shared(&arena), 512, 0, [&ring; 2]));
  row.0.run(10 * COUNTED);
  hot(black_box(&mut row));
  print_counted(&arena);
  row.0.clear();
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

fn print_counted<C: Config>(arena: &Arena<C>) {
  if let Some(metrics) = arena.stats().metrics() {
    println!("counted {} allocations", metrics.alloc_count());
  }
}

/// A table in an arena that is too short for it. Whenever the arena refuses a block, the oldest ones go until it
/// fits, as in a cache.
pub struct Full<'a, C: Config> {
  target: Shared<'a, C>,
  blocks: Vec<Option<Block>>,
  random: SplitMix64,
  hand: usize,
  refused: usize,
}

impl<C: Config> Full<'_, C> {
  #[inline(never)]
  fn run(&mut self, steps: usize) {
    let Self {
      target,
      blocks,
      random,
      hand,
      refused,
    } = self;
    let count = blocks.len();
    for _ in 0..steps {
      let at = random.next() as usize % count;
      if let Some(old) = blocks[at].take() {
        // SAFETY: The block has left the table.
        unsafe { old.free(target) };
      }
      let size = size::<WIDE>(random.next());
      let layout = Layout::from_size_align(size, 8).expect("a layout");
      let ptr = loop {
        if let Ok(block) = target.0.allocate(layout) {
          break block.cast::<u8>();
        }
        *refused += 1;
        let victim = (0..count)
          .map(|n| (*hand + n) % count)
          .find(|&at| blocks[at].is_some())
          .expect("an empty arena serves a block");
        *hand = victim + 1;
        if let Some(old) = blocks[victim].take() {
          // SAFETY: The block has left the table.
          unsafe { old.free(target) };
        }
      };
      let tag = random.next();
      // SAFETY: The block has at least 16 bytes and is aligned to 8.
      unsafe {
        ptr.byte_add(size - 8).cast::<u64>().write(!tag);
        ptr.cast::<u64>().write(tag);
      }
      blocks[at] = Some(Block { ptr, size, tag });
    }
  }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w8_full_hot_nometrics(row: &mut Full<'_, Hybrid>) {
  row.run(5 * COUNTED);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w8_full_hot_detailed(row: &mut Full<'_, Detailed<Hybrid>>) {
  row.run(5 * COUNTED);
}

/// The arena is full, and another thread has a shard in it. That one gives back what it has at hand before it sleeps,
/// so the arena is as long as one without drawers.
fn count_full<C: Config>(hot: fn(&mut Full<'_, C>)) {
  let arena = Arena::<C>::try_new(short_options()).expect("an arena");
  let (arena, barrier) = (&arena, &std::sync::Barrier::new(2));
  thread::scope(|scope| {
    scope.spawn(move || {
      let mut burst = Burst::<_, WIDE, SAME>::new(Shared(arena), 1000, 1);
      burst.run(1000);
      let _ = arena.purge(PurgeMode::ToPool);
      barrier.wait();
      barrier.wait();
    });
    barrier.wait();
    let mut row = Full {
      target: Shared(arena),
      blocks: vec![None; 16_384],
      random: SplitMix64::of_thread(0),
      hand: 0,
      refused: 0,
    };
    row.run(50 * COUNTED);
    let before = row.refused;
    hot(black_box(&mut row));
    let refused = row.refused - before;
    assert!(refused > COUNTED / 10, "the arena is not full");
    println!("refused {refused} times");
    print_counted(arena);
    for block in row.blocks.drain(..).flatten() {
      // SAFETY: Each block of the table is live once.
      unsafe { block.free(&mut row.target) };
    }
    barrier.wait();
  });
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

/// Small blocks in an arena without a free granule. There the TLSF engine serves them, from the rest of its spans.
#[inline(always)]
fn small_in_spans<C: Config>(target: &mut Shared<'_, C>) {
  for step in 0..COUNTED {
    let layout = Layout::from_size_align(black_box(16 << (step % 7)), 8).expect("a layout");
    let block = target.alloc(layout);
    // SAFETY: The block is new.
    unsafe { target.free(block, layout) };
  }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w8_spans_hot_nometrics(target: &mut Shared<'_, Hybrid>) {
  small_in_spans(target);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w8_spans_hot_detailed(target: &mut Shared<'_, Detailed<Hybrid>>) {
  small_in_spans(target);
}

fn count_spans<C: Config>(hot: fn(&mut Shared<'_, C>)) {
  let arena = Arena::<C>::try_new(short_options()).expect("an arena");
  let layout = Layout::from_size_align(12_000, 8).expect("a layout");
  let blocks: Vec<_> = std::iter::from_fn(|| arena.allocate(layout).ok()).collect();
  let free = |rest| {
    for block in blocks.iter().skip(rest).step_by(2) {
      // SAFETY: Each block goes once, those at even places first.
      unsafe { arena.deallocate(block.cast(), layout) };
    }
  };
  // Each span keeps blocks, so none of them goes back.
  free(0);
  let mut target = Shared(&arena);
  hot(black_box(&mut target));
  let stats = arena.stats();
  assert_eq!(stats.pool().free_granules(), 0);
  assert_eq!(stats.slab().expect("a slab engine").live_slot_bytes(), 0);
  print_counted(&arena);
  free(1);
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

fn main() {
  // The other threads would wait for ever for one that panics.
  let report = std::panic::take_hook();
  std::panic::set_hook(Box::new(move |info| {
    report(info);
    std::process::exit(101);
  }));
  let args: Vec<String> = std::env::args().skip(1).collect();
  let has = |name: &str| args.iter().any(|arg| arg == name);
  let value = |name: &str, default: &str| -> String {
    let at = args.iter().position(|arg| arg == name);
    at.and_then(|at| args.get(at + 1))
      .map_or(default, String::as_str)
      .to_owned()
  };
  if has("--rows") {
    println!("{}", ROWS.join(" "));
  } else if has("--at-hand") {
    run_at_hand(&value("--at-hand", "own-512-16"));
  } else if has("--callgrind-nometrics") {
    count_own(true, rarena_w8_own_hot_nometrics);
  } else if has("--callgrind-detailed") {
    count_own(true, rarena_w8_own_hot_detailed);
  } else if has("--callgrind-locked-nometrics") {
    count_own(false, rarena_w8_own_hot_nometrics);
  } else if has("--callgrind-locked-detailed") {
    count_own(false, rarena_w8_own_hot_detailed);
  } else if has("--callgrind-full-nometrics") {
    count_full(rarena_w8_full_hot_nometrics);
  } else if has("--callgrind-full-detailed") {
    count_full(rarena_w8_full_hot_detailed);
  } else if has("--callgrind-spans-nometrics") {
    count_spans(rarena_w8_spans_hot_nometrics);
  } else if has("--callgrind-spans-detailed") {
    count_spans(rarena_w8_spans_hot_detailed);
  } else if has("--abba-json") {
    run_abba(
      &value("--variant", "own-512-4"),
      &value("--side", "rarena"),
      &value("--contender", "mimalloc3"),
      value("--max-blocks", "14")
        .parse()
        .expect("valid --max-blocks"),
      value("--samples", "50").parse().expect("valid --samples"),
    );
  } else {
    run_verify();
  }
}
