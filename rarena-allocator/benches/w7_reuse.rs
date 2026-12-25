//! W7: blocks that are freed and allocated again, in nine patterns on one thread.
//!
//! - `own-512`, `own-4096`: a table of so many blocks. Each step frees a random one and allocates another.
//!   The sizes are those of W2, 16 bytes to 4 KiB with each power of two equally often.
//! - `small-4096`: the same with blocks of 8 to 32 bytes.
//! - `queue-1024`: the same as `own`, but the oldest block goes.
//! - `burst-32`, `burst-1000`: so many blocks are allocated and then freed, the last one first and in the
//!   order of allocation.
//! - `deep-10000`, `fifo-10000`, `random-10000`: bursts of 10,000 blocks with the sizes of W1, freed the last
//!   one first, in the order of allocation, and in a random one.
//!
//! A step is a free and an allocation. The program writes the first and the last word of each block and
//! checks them before it frees the block.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  ptr::NonNull,
};
use std::{
  alloc::System,
  sync::atomic::{AtomicUsize, Ordering},
  time::Instant,
};

use rarena_allocator::mem::{
  BackingKind, EpochOptions, LocalHybridArena, MemoryOptions, Options, TlsfOptions,
};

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

/// Every sample has so many steps. That is a millisecond or two, so an interrupt does not weigh much.
const STEPS: usize = 100_000;

/// The blocks that somebody else has written to.
static OVERWRITTEN: AtomicUsize = AtomicUsize::new(0);

trait Target {
  fn alloc(&mut self, layout: Layout) -> NonNull<u8>;
  /// # Safety
  /// `ptr` is a live block of this target with this layout.
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout);
  /// How many blocks are live, if the target knows it.
  fn live(&self) -> usize {
    0
  }
}

struct Arena(LocalHybridArena<'static>);

impl Arena {
  fn new() -> Self {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AnonymousMmap)
          .with_virtual_capacity(64 << 20),
      )
      .with_epoch(EpochOptions::new().with_chunk_size(64 << 10))
      .with_tlsf(TlsfOptions::new().with_span_size(1 << 20));
    Self(LocalHybridArena::try_new(opts).expect("an arena of 64 MiB"))
  }
}

impl Target for Arena {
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

  fn live(&self) -> usize {
    self.0.stats().total_live_allocs()
  }
}

/// An allocator that knows no arena.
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
  /// The block came from `target`, and nobody frees it again.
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

trait Row {
  /// Takes `steps` steps, or a few more to end with a whole burst. Returns how many it were.
  fn run(&mut self, steps: usize) -> usize;
  /// Frees everything, and returns how many blocks are live then.
  fn finish(self: Box<Self>) -> usize;
}

/// Replaces random blocks of a table, or the oldest one if `QUEUE`.
struct Table<T, const SIZES: u8, const QUEUE: bool> {
  target: T,
  blocks: Vec<Block>,
  random: SplitMix64,
  next: usize,
}

impl<T: Target, const SIZES: u8, const QUEUE: bool> Table<T, SIZES, QUEUE> {
  /// `len` is a power of two.
  fn new(mut target: T, len: usize) -> Self {
    let mut random = SplitMix64(0x5241_5245_4E41_0007);
    let blocks = (0..len)
      .map(|_| Block::new::<SIZES>(&mut target, &mut random))
      .collect();
    Self {
      target,
      blocks,
      random,
      next: 0,
    }
  }
}

impl<T: Target, const SIZES: u8, const QUEUE: bool> Row for Table<T, SIZES, QUEUE> {
  #[inline(never)]
  fn run(&mut self, steps: usize) -> usize {
    let mask = self.blocks.len() - 1;
    for _ in 0..steps {
      let at = if QUEUE {
        self.next += 1;
        self.next
      } else {
        self.random.next() as usize
      } & mask;
      // SAFETY: Another block takes the place of this one.
      unsafe { self.blocks[at].free(&mut self.target) };
      self.blocks[at] = Block::new::<SIZES>(&mut self.target, &mut self.random);
    }
    steps
  }

  fn finish(mut self: Box<Self>) -> usize {
    for block in self.blocks.drain(..) {
      // SAFETY: Each block of the table is live once.
      unsafe { block.free(&mut self.target) };
    }
    self.target.live()
  }
}

/// The order of the frees in a burst: the last block first, the first one first, or a random one, which is
/// the same each time.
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
  fn new(target: T, len: usize) -> Self {
    let mut random = SplitMix64(0x5241_5245_4E41_0011);
    let mut order: Vec<u32> = (0..len as u32).collect();
    for at in (1..len).rev() {
      order.swap(at, random.next() as usize % (at + 1));
    }
    Self {
      target,
      blocks: Vec::with_capacity(len),
      order,
      random: SplitMix64(0x5241_5245_4E41_0007),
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

  fn finish(self: Box<Self>) -> usize {
    self.target.live()
  }
}

fn row_of<T: Target + 'static>(row: &str, target: T) -> Box<dyn Row> {
  match row {
    "own-512" => Box::new(Table::<T, WIDE, false>::new(target, 512)),
    "own-4096" => Box::new(Table::<T, WIDE, false>::new(target, 4096)),
    "small-4096" => Box::new(Table::<T, SMALL, false>::new(target, 4096)),
    "queue-1024" => Box::new(Table::<T, WIDE, true>::new(target, 1024)),
    "burst-32" => Box::new(Burst::<T, WIDE, REVERSE>::new(target, 32)),
    "burst-1000" => Box::new(Burst::<T, WIDE, SAME>::new(target, 1000)),
    "deep-10000" => Box::new(Burst::<T, POWERS, REVERSE>::new(target, 10_000)),
    "fifo-10000" => Box::new(Burst::<T, POWERS, SAME>::new(target, 10_000)),
    "random-10000" => Box::new(Burst::<T, POWERS, RANDOM>::new(target, 10_000)),
    other => panic!("there is no row {other}"),
  }
}

/// The row with another allocator, if this system has it.
fn contender(name: &str, row: &str) -> Option<Box<dyn Row>> {
  match name {
    "system" => Some(row_of(row, Global(System))),
    #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
    "mimalloc3" => Some(row_of(row, Global(mimalloc::MiMalloc))),
    #[cfg(all(
      not(miri),
      unix,
      not(target_family = "wasm"),
      not(target_os = "android")
    ))]
    "jemalloc" => Some(row_of(row, Global(tikv_jemallocator::Jemalloc))),
    _ => None,
  }
}

fn run_verify() {
  for row in ROWS {
    let mut rows = vec![("rarena", row_of(row, Arena::new()))];
    for name in ["system", "mimalloc3", "jemalloc"] {
      rows.extend(contender(name, row).map(|row| (name, row)));
    }
    for (name, mut work) in rows {
      for _ in 0..3 {
        assert!(work.run(STEPS) >= STEPS);
      }
      assert_eq!(work.finish(), 0, "{row}, {name}");
      assert_eq!(OVERWRITTEN.load(Ordering::Relaxed), 0, "{row}, {name}");
    }
  }

  // The control: somebody writes to a block of the table.
  let table = Table::<_, SMALL, false>::new(Arena::new(), 8);
  // SAFETY: The block is live, and it has at least 8 bytes.
  unsafe {
    let word = table.blocks[3].ptr.cast::<u64>();
    word.write(!word.read());
  }
  assert_eq!(Box::new(table).finish(), 0);
  assert_eq!(OVERWRITTEN.load(Ordering::Relaxed), 1);
  println!("w7_reuse --verify: PASS");
}

/// The time of a step in nanoseconds, for each sample.
fn time_half_block(row: &mut dyn Row, samples: usize) -> Vec<f64> {
  (0..samples)
    .map(|_| {
      let start = Instant::now();
      let steps = row.run(STEPS);
      start.elapsed().as_nanos() as f64 / steps as f64
    })
    .collect()
}

fn run_abba(row: &str, name: &str, max_blocks: usize, samples: usize) {
  let mut ours = row_of(row, Arena::new());
  let mut theirs = contender(name, row).unwrap_or_else(|| panic!("no contender {name} here"));
  for _ in 0..5 {
    ours.run(STEPS);
    theirs.run(STEPS);
  }
  let blocks: Vec<String> = (0..max_blocks)
    .map(|_| {
      let halves = [
        ("a1", time_half_block(&mut *ours, samples)),
        ("b1", time_half_block(&mut *theirs, samples)),
        ("b2", time_half_block(&mut *theirs, samples)),
        ("a2", time_half_block(&mut *ours, samples)),
      ]
      .map(|(half, times)| {
        let times: Vec<String> = times.iter().map(|time| format!("{time:.4}")).collect();
        format!("\"{half}\":[{}]", times.join(","))
      });
      format!("{{{}}}", halves.join(","))
    })
    .collect();
  assert_eq!(ours.finish(), 0);
  assert_eq!(theirs.finish(), 0);
  assert_eq!(OVERWRITTEN.load(Ordering::Relaxed), 0);
  println!("{{\"blocks\":[{}]}}", blocks.join(","));
}

fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if !args.iter().any(|arg| arg == "--abba-json") {
    run_verify();
    return;
  }
  let value = |name: &str, default: &str| -> String {
    let at = args.iter().position(|arg| arg == name);
    at.and_then(|at| args.get(at + 1))
      .map_or(default, String::as_str)
      .to_owned()
  };
  run_abba(
    &value("--variant", "own-4096"),
    &value("--contender", "mimalloc3"),
    value("--max-blocks", "14")
      .parse()
      .expect("valid --max-blocks"),
    value("--samples", "100").parse().expect("valid --samples"),
  );
}
