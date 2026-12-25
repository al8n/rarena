//! A spike: the rows of the local arenas for shared ones. Bursts, a deep stack, and small blocks alone, in one
//! thread and in four at once.
//!
//! - `--steady <rounds> <pairs>`: every row for all targets in turns, on the same threads.
//! - `--verify`: a short run of everything.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  ptr::NonNull,
  sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};
use std::{sync::Mutex, thread, time::Instant};

use rarena_allocator::mem::{
  BackingKind, Config, EpochOptions, Hybrid, MemoryOptions, NoMetrics, Options, PreFault,
  SlabOptions, SlotTracker, SyncArena, SyncOptions, TlsfOptions,
  threads::{InRuns, Threaded, Way},
};

/// Pages that know their free slots by bits.
struct Bits;

impl Config for Bits {
  type Engines = Hybrid;
  type Metrics = NoMetrics;
  const SLOT_TRACKER: SlotTracker = SlotTracker::Bitmap;
}

/// Pages that take a slot at the end of the ones that they have handed out back without their list.
struct Rewind;

impl Config for Rewind {
  type Engines = Hybrid;
  type Metrics = NoMetrics;
  const SPIKE_REWIND: bool = true;
}

/// Pages with bits that hand new slots out by a cursor, and have bits only for those that came back.
struct Cursor;

impl Config for Cursor {
  type Engines = Hybrid;
  type Metrics = NoMetrics;
  const SLOT_TRACKER: SlotTracker = SlotTracker::Bitmap;
  const SPIKE_CURSOR: bool = true;
}

/// `runs`: slots of one page go back together, and slots with bits come a word at a time. `rewind`: the same with
/// such pages. The number says how many empty pages of each class a shard keeps, otherwise 2.
const TARGETS: [&str; 5] = [
  "S3-rewind-8",
  "S3-runs-bits-8",
  "S3-cursor-8",
  "mimalloc3",
  "jemalloc",
];

/// The row, the threads.
const ROWS: [(&str, usize); 11] = [
  ("own-4096", 1),
  ("small-4096", 1),
  ("burst-32", 1),
  ("burst-1000", 1),
  ("deep-10000", 1),
  ("fifo-10000", 1),
  ("random-10000", 1),
  ("small-4096", 4),
  ("burst-32", 4),
  ("burst-1000", 4),
  ("deep-10000", 4),
];

fn arena<C: Config>(bytes: usize, pages: usize) -> SyncArena<'static, C> {
  let opts = Options::new()
    .with_slab(SlabOptions::new().with_empty_page_cache_limit(pages))
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(bytes)
        .with_prefault(PreFault::All),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(1 << 20))
    .with_tlsf(TlsfOptions::new().with_span_size(4 << 20))
    .with_sync(SyncOptions::new().with_max_shards(8));
  SyncArena::try_new(opts).unwrap()
}

/// The arena behind a target, if it has one.
#[derive(Default)]
struct Home {
  list: Option<SyncArena<'static, Hybrid>>,
  rewind: Option<SyncArena<'static, Rewind>>,
  bits: Option<SyncArena<'static, Bits>>,
  cursor: Option<SyncArena<'static, Cursor>>,
}

impl Home {
  fn of(name: &str) -> Self {
    match name {
      "mimalloc3" | "jemalloc" => Self::default(),
      name => {
        let pages = name
          .rsplit('-')
          .next()
          .and_then(|pages| pages.parse().ok())
          .unwrap_or(2);
        if name.contains("-bits") {
          return Self {
            bits: Some(arena(128 << 20, pages)),
            ..Self::default()
          };
        }
        if name.contains("-cursor") {
          return Self {
            cursor: Some(arena(128 << 20, pages)),
            ..Self::default()
          };
        }
        if name.contains("-rewind") {
          return Self {
            rewind: Some(arena(128 << 20, pages)),
            ..Self::default()
          };
        }
        Self {
          list: Some(arena(128 << 20, pages)),
          ..Self::default()
        }
      }
    }
  }

  fn live(&self) -> usize {
    fn of<C: Config>(arena: &Option<SyncArena<'static, C>>) -> usize {
      arena
        .as_ref()
        .map_or(0, |arena| arena.stats().region_live_allocs())
    }
    of(&self.list) + of(&self.rewind) + of(&self.bits) + of(&self.cursor)
  }
}

/// One thread's way to an allocator.
trait Target {
  fn alloc(&mut self, layout: Layout) -> NonNull<u8>;
  /// # Safety
  /// `ptr` is live with this layout, in the same allocator.
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout);
  /// The thread is done with it.
  fn leave(&mut self) {}
}

struct Tls<'a, C: Config, W: Way>(Threaded<'a, C, W>);
impl<C: Config, W: Way> Target for Tls<'_, C, W> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> NonNull<u8> {
    self.0.allocate(layout).unwrap().cast()
  }
  #[inline(always)]
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: The caller promises the same.
    unsafe { self.0.deallocate(ptr, layout) }
  }
  fn leave(&mut self) {
    self.0.leave();
  }
}

struct Foreign<G>(G);
impl<G: GlobalAlloc> Target for Foreign<G> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> NonNull<u8> {
    // SAFETY: No layout here is empty.
    NonNull::new(unsafe { self.0.alloc(layout) }).unwrap()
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
#[inline(always)]
fn wide(u: u64) -> usize {
  let exp = 4 + ((u >> 56) as u32 % 9);
  let raw = if exp == 12 {
    4096
  } else {
    (1usize << exp) + (((1usize << exp) * (u & 0xFFFF) as usize) >> 16)
  };
  (raw + 7) & !7
}

/// 8 to 32 bytes.
#[inline(always)]
fn small(u: u64) -> usize {
  8 * (1 + (u >> 62) as usize)
}

/// The sizes of W1: 16 bytes to 512, powers of two.
#[inline(always)]
fn powers(u: u64) -> usize {
  16 << (u % 6)
}

#[derive(Clone, Copy)]
struct Block {
  ptr: NonNull<u8>,
  size: usize,
  tag: u64,
}

impl Block {
  #[inline(always)]
  fn new(target: &mut impl Target, rng: &mut SplitMix64, size: fn(u64) -> usize) -> Self {
    let size = size(rng.next());
    let tag = rng.next();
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
  /// The block came from the same allocator, and nobody else has it.
  #[inline(always)]
  unsafe fn free(self, target: &mut impl Target) {
    // SAFETY: `new` has written both words. In a block of 8 bytes, they are one.
    let (first, last) = unsafe {
      let last = self.ptr.byte_add(self.size - 8).cast::<u64>();
      (self.ptr.cast::<u64>().read(), last.read())
    };
    if first != self.tag || (self.size != 8 && last != !self.tag) {
      overwritten(self.size);
    }
    // SAFETY: As the caller promises.
    unsafe { target.free(self.ptr, Layout::from_size_align_unchecked(self.size, 8)) };
  }
}

#[cold]
#[inline(never)]
fn overwritten(size: usize) -> ! {
  println!("a block of {size} bytes was overwritten");
  std::process::exit(1);
}

trait Work {
  /// So many frees and as many allocations.
  fn run(&mut self, pairs: usize);
  fn finish(&mut self);
}

/// Replaces random blocks of a table, or the oldest one if `QUEUE`.
struct Table<T, const QUEUE: bool, const SMALL: bool> {
  target: T,
  blocks: Vec<Block>,
  rng: SplitMix64,
  next: usize,
}

impl<T: Target, const QUEUE: bool, const SMALL: bool> Table<T, QUEUE, SMALL> {
  const SIZE: fn(u64) -> usize = if SMALL { small } else { wide };

  fn new(mut target: T, len: usize) -> Self {
    let mut rng = SplitMix64(0x5241_5245_4E41_0007);
    let blocks = (0..len)
      .map(|_| Block::new(&mut target, &mut rng, Self::SIZE))
      .collect();
    Self {
      target,
      blocks,
      rng,
      next: 0,
    }
  }
}

impl<T: Target, const QUEUE: bool, const SMALL: bool> Work for Table<T, QUEUE, SMALL> {
  #[inline(never)]
  fn run(&mut self, pairs: usize) {
    let mask = self.blocks.len() - 1;
    for _ in 0..pairs {
      let at = if QUEUE {
        self.next += 1;
        self.next
      } else {
        self.rng.next() as usize
      } & mask;
      // SAFETY: The block leaves the table below.
      unsafe { self.blocks[at].free(&mut self.target) };
      self.blocks[at] = if SMALL {
        Block::new(&mut self.target, &mut self.rng, small)
      } else {
        Block::new(&mut self.target, &mut self.rng, wide)
      };
    }
  }

  fn finish(&mut self) {
    for block in self.blocks.drain(..) {
      // SAFETY: Each block of the table is live once.
      unsafe { block.free(&mut self.target) };
    }
    self.target.leave();
  }
}

/// Allocates so many blocks, and frees them all.
struct Burst<T, const ORDER: u8, const POWERS: bool> {
  target: T,
  blocks: Vec<Block>,
  /// A random order.
  order: Vec<u32>,
  rng: SplitMix64,
  len: usize,
}

/// The last one first.
const REVERSE: u8 = 0;
/// In the order of allocation.
const SAME: u8 = 1;
/// In a random order, the same one each time.
const RANDOM: u8 = 2;

impl<T: Target, const ORDER: u8, const POWERS: bool> Work for Burst<T, ORDER, POWERS> {
  #[inline(never)]
  fn run(&mut self, pairs: usize) {
    for _ in 0..pairs.div_ceil(self.len) {
      for _ in 0..self.len {
        let block = if POWERS {
          Block::new(&mut self.target, &mut self.rng, powers)
        } else {
          Block::new(&mut self.target, &mut self.rng, wide)
        };
        self.blocks.push(block);
      }
      if ORDER == SAME {
        for block in &self.blocks {
          // SAFETY: Each block is freed once, and the list is cleared below.
          unsafe { block.free(&mut self.target) };
        }
      } else if ORDER == RANDOM {
        for &at in &self.order {
          // SAFETY: As above. The order has each place once.
          unsafe { self.blocks[at as usize].free(&mut self.target) };
        }
      } else {
        for block in self.blocks.iter().rev() {
          // SAFETY: As above.
          unsafe { block.free(&mut self.target) };
        }
      }
      self.blocks.clear();
    }
  }

  fn finish(&mut self) {
    self.target.leave();
  }
}

fn burst<T: Target, const ORDER: u8, const POWERS: bool>(
  target: T,
  len: usize,
) -> Burst<T, ORDER, POWERS> {
  let mut rng = SplitMix64(0x5241_5245_4E41_0011);
  let mut order: Vec<u32> = (0..len as u32).collect();
  for at in (1..len).rev() {
    order.swap(at, rng.next() as usize % (at + 1));
  }
  Burst {
    target,
    blocks: Vec::with_capacity(len),
    order,
    rng: SplitMix64(0x5241_5245_4E41_0007),
    len,
  }
}

fn work<'a, T: Target + 'a>(row: &str, target: T) -> Box<dyn Work + 'a> {
  match row {
    "own-4096" => Box::new(Table::<T, false, false>::new(target, 4096)),
    "small-4096" => Box::new(Table::<T, false, true>::new(target, 4096)),
    "burst-32" => Box::new(burst::<T, REVERSE, false>(target, 32)),
    "burst-1000" => Box::new(burst::<T, SAME, false>(target, 1000)),
    "deep-10000" => Box::new(burst::<T, REVERSE, true>(target, 10_000)),
    "fifo-10000" => Box::new(burst::<T, SAME, true>(target, 10_000)),
    "random-10000" => Box::new(burst::<T, RANDOM, true>(target, 10_000)),
    other => panic!("no row {other}"),
  }
}

fn start<'a>(name: &str, row: &str, home: &'a Home) -> Box<dyn Work + 'a> {
  let list = || home.list.as_ref().unwrap();
  let bits = || home.bits.as_ref().unwrap();
  let rewind = || home.rewind.as_ref().unwrap();
  let cursor = || home.cursor.as_ref().unwrap();
  match name {
    "S3-runs-bits-8" => work(row, Tls(Threaded::<_, InRuns>::new(bits()))),
    "S3-cursor-8" => work(row, Tls(Threaded::<_, InRuns>::new(cursor()))),
    "S3-runs" => work(row, Tls(Threaded::<_, InRuns>::new(list()))),
    name if name.starts_with("S3-rewind") => work(row, Tls(Threaded::<_, InRuns>::new(rewind()))),
    "mimalloc3" => work(row, Foreign(mimalloc::MiMalloc)),
    "jemalloc" => work(row, Foreign(tikv_jemallocator::Jemalloc)),
    other => panic!("no target {other}"),
  }
}

#[repr(align(128))]
struct Padded<T>(T);

struct Barrier {
  threads: usize,
  waiting: Padded<AtomicUsize>,
  round: Padded<AtomicU64>,
}

impl Barrier {
  fn new(threads: usize) -> Self {
    Self {
      threads,
      waiting: Padded(AtomicUsize::new(0)),
      round: Padded(AtomicU64::new(0)),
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

/// The time of each round for each target, in nanoseconds for a free and an allocation of one thread. The slowest
/// thread decides.
fn steady(row: &str, threads: usize, rounds: usize, pairs: usize) -> Vec<Vec<f64>> {
  let homes: Vec<Home> = TARGETS.iter().map(|name| Home::of(name)).collect();
  let barrier = Barrier::new(threads);
  let times = Mutex::new(vec![vec![0f64; rounds]; TARGETS.len()]);
  thread::scope(|scope| {
    for _ in 0..threads {
      let (homes, barrier, times) = (&homes, &barrier, &times);
      scope.spawn(move || {
        let mut works: Vec<Box<dyn Work + '_>> = TARGETS
          .iter()
          .zip(homes)
          .map(|(name, home)| start(name, row, home))
          .collect();
        let mut mine = vec![vec![0f64; rounds]; TARGETS.len()];
        let warm = rounds / 5 + 1;
        for round in 0..warm + rounds {
          for turn in 0..TARGETS.len() {
            // Every target follows every other one, forwards and backwards.
            let turn = (turn + round / 2) % TARGETS.len();
            let target = if round % 2 == 0 {
              turn
            } else {
              TARGETS.len() - 1 - turn
            };
            barrier.wait();
            let start = Instant::now();
            works[target].run(pairs);
            let time = start.elapsed();
            if round >= warm {
              mine[target][round - warm] = time.as_secs_f64() * 1e9 / pairs as f64;
            }
          }
        }
        barrier.wait();
        works.iter_mut().for_each(|work| work.finish());
        drop(works);
        let mut times = times.lock().unwrap();
        for (all, mine) in times.iter_mut().flatten().zip(mine.iter().flatten()) {
          *all = all.max(*mine);
        }
      });
    }
  });
  for (name, home) in TARGETS.iter().zip(&homes) {
    assert_eq!(home.live(), 0, "{name}");
  }
  times.into_inner().unwrap()
}

fn quantile(values: &[f64], q: f64) -> f64 {
  let mut sorted = values.to_vec();
  sorted.sort_by(f64::total_cmp);
  sorted[((sorted.len() - 1) as f64 * q).round() as usize]
}

fn run_steady(rounds: usize, pairs: usize) {
  for (row, threads) in ROWS {
    let times = steady(row, threads, rounds, pairs);
    for (name, times) in TARGETS.iter().zip(&times) {
      let [low, median, high] = [0.1, 0.5, 0.9].map(|q| quantile(times, q));
      println!("steady,{threads},{row},own,{name},{median:.2},{low:.2},{high:.2}");
    }
    for (other, others) in TARGETS.iter().zip(&times) {
      if !matches!(*other, "mimalloc3" | "jemalloc") {
        continue;
      }
      for (name, times) in TARGETS.iter().zip(&times) {
        let ratios: Vec<f64> = times.iter().zip(others).map(|(a, b)| a / b).collect();
        println!(
          "ratio,{threads},{row},own,{name},{other},{:.4}",
          quantile(&ratios, 0.5)
        );
      }
    }
  }
}

fn main() {
  let args: Vec<String> = std::env::args()
    .skip(1)
    .filter(|arg| arg != "--bench")
    .collect();
  let args: Vec<&str> = args.iter().map(String::as_str).collect();
  match args[..] {
    ["--steady", rounds, pairs] => run_steady(rounds.parse().unwrap(), pairs.parse().unwrap()),
    _ => {
      run_steady(3, 2_000);
      println!("everything holds");
    }
  }
}
