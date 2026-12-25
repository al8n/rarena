//! A spike: a local arena with a stack of freed blocks for each size class, against mimalloc and jemalloc.
//!
//! - `--steady [targets]`: every row for all targets in turns, in one process.
//! - `--count <target> <row> <units>`: one row for Callgrind.
//! - `--fill <target> <MiB>`: how much of an arena the program has when it is first refused.
//! - `--verify`: a short run of everything.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  hint::black_box,
  ptr::NonNull,
};
use std::time::Instant;

use rarena_allocator::mem::{
  BackingKind, Config, EpochOptions, Hybrid, LocalArena, MemoryOptions, NoMetrics, Options,
  PreFault, TlsfOptions,
};

/// Stacks of `N` blocks in front of the engines, and a rule for a page whose used slots all lie in one:
/// nothing (0), it begins anew (1), it is empty (2).
struct Front<const N: usize, const RULE: u8>;

impl<const N: usize, const RULE: u8> Config for Front<N, RULE> {
  type Engines = Hybrid;
  type Metrics = NoMetrics;
  const SPIKE_FRONT: usize = N;
  const SPIKE_RULE: u8 = RULE;
}

/// No stacks. A page takes a slot at the end of the ones that it has handed out back without its list.
struct Rewind;

impl Config for Rewind {
  type Engines = Hybrid;
  type Metrics = NoMetrics;
  const SPIKE_REWIND: bool = true;
}

/// Stacks of `N` blocks that give their oldest one away when they are full, over such pages. They have up to a
/// whole page of slots if `PAGE`, otherwise half of one.
struct Ring<const N: usize, const PAGE: bool>;

impl<const N: usize, const PAGE: bool> Config for Ring<N, PAGE> {
  type Engines = Hybrid;
  type Metrics = NoMetrics;
  const SPIKE_FRONT: usize = N;
  const SPIKE_RULE: u8 = 3;
  const SPIKE_REWIND: bool = true;
  const SPIKE_PAGE: bool = PAGE;
}

const TARGETS: [&str; 9] = [
  "today",
  "rewind",
  "front-64",
  "front-64-keep",
  "ring-64",
  "ring-64-page",
  "ring-32",
  "mimalloc3",
  "jemalloc",
];

const ROWS: [&str; 9] = [
  "own-512",
  "own-4096",
  "small-4096",
  "queue-1024",
  "burst-32",
  "burst-1000",
  "deep-10000",
  "fifo-10000",
  "random-10000",
];

fn arena<C: Config>(bytes: usize) -> LocalArena<'static, C> {
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(bytes)
        .with_prefault(PreFault::All),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(1 << 20))
    .with_tlsf(TlsfOptions::new().with_span_size(1 << 20));
  LocalArena::try_new(opts).unwrap()
}

/// A way to an allocator.
trait Target {
  fn try_alloc(&mut self, layout: Layout) -> Option<NonNull<u8>>;
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> NonNull<u8> {
    self.try_alloc(layout).unwrap()
  }
  /// # Safety
  /// `ptr` is live with this layout, in the same allocator.
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout);
  /// The live blocks, if it knows them.
  fn live(&self) -> usize {
    0
  }
  fn data_bytes(&self) -> usize {
    0
  }
}

impl<C: Config> Target for LocalArena<'static, C> {
  #[inline(always)]
  fn try_alloc(&mut self, layout: Layout) -> Option<NonNull<u8>> {
    self.allocate(layout).ok().map(NonNull::cast)
  }
  #[inline(always)]
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: The caller promises the same.
    unsafe { self.deallocate(ptr, layout) }
  }
  fn live(&self) -> usize {
    self.stats().region_live_allocs()
  }
  fn data_bytes(&self) -> usize {
    self.stats().pool().data_bytes()
  }
}

struct Foreign<G>(G);
impl<G: GlobalAlloc> Target for Foreign<G> {
  #[inline(always)]
  fn try_alloc(&mut self, layout: Layout) -> Option<NonNull<u8>> {
    // SAFETY: No layout here is empty.
    NonNull::new(unsafe { self.0.alloc(layout) })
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
  fn finish(self: Box<Self>) -> usize;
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

  fn finish(mut self: Box<Self>) -> usize {
    for block in self.blocks.drain(..) {
      // SAFETY: Each block of the table is live once.
      unsafe { block.free(&mut self.target) };
    }
    self.target.live()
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

  fn finish(self: Box<Self>) -> usize {
    self.target.live()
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

fn work<T: Target + 'static>(row: &str, target: T) -> Box<dyn Work> {
  match row {
    "own-512" => Box::new(Table::<T, false, false>::new(target, 512)),
    "own-4096" => Box::new(Table::<T, false, false>::new(target, 4096)),
    "small-4096" => Box::new(Table::<T, false, true>::new(target, 4096)),
    "queue-1024" => Box::new(Table::<T, true, false>::new(target, 1024)),
    "burst-32" => Box::new(burst::<T, REVERSE, false>(target, 32)),
    "burst-1000" => Box::new(burst::<T, SAME, false>(target, 1000)),
    "deep-10000" => Box::new(burst::<T, REVERSE, true>(target, 10_000)),
    "fifo-10000" => Box::new(burst::<T, SAME, true>(target, 10_000)),
    "random-10000" => Box::new(burst::<T, RANDOM, true>(target, 10_000)),
    other => panic!("no row {other}"),
  }
}

macro_rules! with_target {
  ($name:expr, $bytes:expr, |$target:ident| $run:expr) => {
    match $name {
      "today" => {
        let $target = arena::<Hybrid>($bytes);
        $run
      }
      "front-64" => {
        let $target = arena::<Front<64, 1>>($bytes);
        $run
      }
      "front-64-keep" => {
        let $target = arena::<Front<64, 0>>($bytes);
        $run
      }
      "rewind" => {
        let $target = arena::<Rewind>($bytes);
        $run
      }
      "ring-64" => {
        let $target = arena::<Ring<64, false>>($bytes);
        $run
      }
      "ring-64-page" => {
        let $target = arena::<Ring<64, true>>($bytes);
        $run
      }
      "ring-32" => {
        let $target = arena::<Ring<32, false>>($bytes);
        $run
      }
      "mimalloc3" => {
        let $target = Foreign(mimalloc::MiMalloc);
        $run
      }
      "jemalloc" => {
        let $target = Foreign(tikv_jemallocator::Jemalloc);
        $run
      }
      other => panic!("no target {other}"),
    }
  };
}

fn start(name: &str, row: &str) -> Box<dyn Work> {
  with_target!(name, 128 << 20, |target| work(row, target))
}

/// The time of each round for each target, in nanoseconds for a free and an allocation.
fn steady(names: &[&str], row: &str, rounds: usize, pairs: usize) -> Vec<Vec<f64>> {
  let mut works: Vec<Box<dyn Work>> = names.iter().map(|name| start(name, row)).collect();
  let mut times = vec![vec![0f64; rounds]; names.len()];
  let warm = rounds / 5 + 1;
  for round in 0..warm + rounds {
    for turn in 0..names.len() {
      // Every target follows every other one, forwards and backwards.
      let turn = (turn + round / 2) % names.len();
      let target = if round % 2 == 0 {
        turn
      } else {
        names.len() - 1 - turn
      };
      let start = Instant::now();
      works[target].run(pairs);
      let time = start.elapsed();
      if round >= warm {
        times[target][round - warm] = time.as_secs_f64() * 1e9 / pairs as f64;
      }
    }
  }
  for (name, work) in names.iter().zip(works) {
    assert_eq!(work.finish(), 0, "{name}");
  }
  times
}

fn quantile(values: &[f64], q: f64) -> f64 {
  let mut sorted = values.to_vec();
  sorted.sort_by(f64::total_cmp);
  sorted[((sorted.len() - 1) as f64 * q).round() as usize]
}

/// Prints `steady,row,target,median,p10,p90` for each target, and `ratio,row,target,other,ratio` for each
/// pair with mimalloc, jemalloc and the arena of today: the median of the ratios of all rounds.
fn run_steady(names: &[&str], rounds: usize, pairs: usize) {
  for row in ROWS {
    let times = steady(names, row, rounds, pairs);
    for (name, times) in names.iter().zip(&times) {
      let [low, median, high] = [0.1, 0.5, 0.9].map(|q| quantile(times, q));
      println!("steady,{row},{name},{median:.2},{low:.2},{high:.2}");
    }
    for (other, others) in names.iter().zip(&times) {
      if !matches!(*other, "today" | "mimalloc3" | "jemalloc") {
        continue;
      }
      for (name, times) in names.iter().zip(&times) {
        let ratios: Vec<f64> = times.iter().zip(others).map(|(a, b)| a / b).collect();
        println!("ratio,{row},{name},{other},{:.4}", quantile(&ratios, 0.5));
      }
    }
  }
}

/// Fills an arena until it refuses, and returns the bytes that the program has then. One block of four is
/// freed again.
fn fill(target: &mut impl Target) -> usize {
  let mut rng = SplitMix64(0x5241_5245_4E41_0009);
  let mut blocks: Vec<(NonNull<u8>, usize)> = Vec::with_capacity(1 << 20);
  let mut live = 0;
  for step in 0.. {
    let size = wide(rng.next());
    let Some(ptr) = target.try_alloc(Layout::from_size_align(size, 8).unwrap()) else {
      break;
    };
    blocks.push((ptr, size));
    live += size;
    if step & 3 == 3 {
      let at = rng.next() as usize % blocks.len();
      let (ptr, size) = blocks.swap_remove(at);
      live -= size;
      // SAFETY: Each block is live once.
      unsafe { target.free(ptr, Layout::from_size_align(size, 8).unwrap()) };
    }
  }
  for (ptr, size) in blocks {
    // SAFETY: Each block is live once.
    unsafe { target.free(ptr, Layout::from_size_align(size, 8).unwrap()) };
  }
  live
}

fn run_fill(name: &str, mib: usize) {
  let share = with_target!(name, mib << 20, |target| {
    let mut target = target;
    let live = fill(&mut target);
    assert_eq!(target.live(), 0, "{name}");
    live as f64 / target.data_bytes() as f64
  });
  println!("fill,{mib},{name},{share:.4}");
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn counted(work: &mut dyn Work, pairs: usize) {
  work.run(black_box(pairs));
}

fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  let arg = |at: usize| args.get(at).map(String::as_str);
  match arg(0) {
    Some("--steady") => {
      let names: Vec<&str> = if args.len() > 1 {
        args[1..].iter().map(String::as_str).collect()
      } else {
        TARGETS.to_vec()
      };
      run_steady(&names, 300, 65_536);
    }
    Some("--count") => {
      let mut work = start(arg(1).unwrap(), arg(2).unwrap());
      work.run(20_000);
      counted(&mut *work, arg(3).unwrap().parse().unwrap());
      assert_eq!(work.finish(), 0);
    }
    Some("--fill") => run_fill(arg(1).unwrap(), arg(2).unwrap().parse().unwrap()),
    _ => {
      run_steady(&TARGETS, 3, 2_000);
      for name in &TARGETS[..7] {
        run_fill(name, 4);
      }
      println!("everything holds");
    }
  }
}
