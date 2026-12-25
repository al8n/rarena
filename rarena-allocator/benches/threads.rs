//! A spike: several threads on a shared arena against mimalloc and jemalloc, once the memory is there.
//!
//! - `--steady`: each thread replaces random blocks in a table of its own. Every fourth old block goes to
//!   the next thread and is freed there, if the row says so.
//! - `--grow <target> <threads>`: from empty, every single allocation is timed. One target for a process.
//! - `--count <target> <table> <steps>`: one thread, for Callgrind.
//! - `--spin <target> <threads> <table> <own|quarter> <ms>`: one target alone, for a profile.
//! - `--fill <target> <threads> <MiB>`: how much of an arena the program has when it is first refused.
//! - `--verify [targets]`: a short run of everything.

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  cell::UnsafeCell,
  hint::black_box,
  mem::MaybeUninit,
  ptr::NonNull,
  sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
};
use std::{sync::Mutex, thread, time::Duration, time::Instant};

use rarena_allocator::mem::{
  BackingKind, EpochOptions, Hybrid, MemoryOptions, Options, PreFault, SyncHybridArena,
  SyncOptions, TlsfOptions,
  threads::{Drawered, ThreadHandle, Threaded, Way},
};

type Arena = SyncHybridArena<'static>;

/// A shard of its own, and no drawers.
type Alone = Drawered<0, false, true>;
/// Drawers of up to 64 blocks and 64 KiB. A free knows the class from the layout.
type Drawers = Drawered<65536, false, false>;
/// The same, and a free looks the class up.
type DrawersMap = Drawered<65536, true, false>;
/// The same as `Drawers`, over a shard whose lock is held.
type DrawersHeld = Drawered<65536, false, true>;
/// Drawers of up to 16 KiB.
type DrawersSmall = Drawered<16384, false, false>;

/// Drawers of up to 32 KiB.
type DrawersMiddle = Drawered<32768, false, false>;

const TARGETS: [&str; 11] = [
  "S0",
  "S1",
  "S2",
  "S2-map",
  "S2-held",
  "S2-32k",
  "S2-16k",
  "S3",
  "S3-map",
  "mimalloc3",
  "jemalloc",
];

fn arena(bytes: usize) -> Arena {
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(bytes)
        .with_prefault(PreFault::All),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(1 << 20))
    .with_tlsf(TlsfOptions::new().with_span_size(4 << 20))
    .with_sync(SyncOptions::new().with_max_shards(8));
  SyncHybridArena::try_new(opts).unwrap()
}

/// One thread's way to an allocator.
trait Local {
  fn alloc(&mut self, layout: Layout) -> NonNull<u8>;
  /// `None` if the arena refuses.
  fn try_alloc(&mut self, layout: Layout) -> Option<NonNull<u8>> {
    Some(self.alloc(layout))
  }
  /// # Safety
  /// `ptr` is live with this layout, in the same allocator.
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout);
  /// The bytes of the blocks in its drawers, and the most that they can have.
  fn held(&self) -> (usize, usize) {
    (0, 0)
  }
  /// The thread is done with it.
  fn leave(&mut self) {}
}

struct Direct<'a>(&'a Arena);
impl Local for Direct<'_> {
  fn try_alloc(&mut self, layout: Layout) -> Option<NonNull<u8>> {
    self.0.allocate(layout).ok().map(NonNull::cast)
  }
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> NonNull<u8> {
    self.0.allocate(layout).unwrap().cast()
  }
  #[inline(always)]
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: The caller promises the same.
    unsafe { self.0.deallocate(ptr, layout) }
  }
}

struct Handle<'a, W: Way>(ThreadHandle<'a, Hybrid, W>);
impl<W: Way> Local for Handle<'_, W> {
  fn try_alloc(&mut self, layout: Layout) -> Option<NonNull<u8>> {
    self.0.allocate(layout).ok().map(NonNull::cast)
  }
  fn held(&self) -> (usize, usize) {
    self.0.held()
  }
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> NonNull<u8> {
    self.0.allocate(layout).unwrap().cast()
  }
  #[inline(always)]
  unsafe fn free(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: The caller promises the same.
    unsafe { self.0.deallocate(ptr, layout) }
  }
}

struct Tls<'a, W: Way>(Threaded<'a, Hybrid, W>);
impl<W: Way> Local for Tls<'_, W> {
  fn try_alloc(&mut self, layout: Layout) -> Option<NonNull<u8>> {
    self.0.allocate(layout).ok().map(NonNull::cast)
  }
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
impl<G: GlobalAlloc> Local for Foreign<G> {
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

/// The sizes of W2 and W6a: 16 bytes to 4 KiB, each power of two equally often.
#[inline(always)]
const fn size(u: u64) -> usize {
  let exp = 4 + ((u >> 56) as u32 % 9);
  let raw = if exp == 12 {
    4096
  } else {
    (1usize << exp) + (((1usize << exp) * (u & 0xFFFF) as usize) >> 16)
  };
  (raw + 7) & !7
}

#[derive(Clone, Copy)]
struct Block {
  ptr: NonNull<u8>,
  size: usize,
  tag: u64,
}

impl Block {
  #[inline(always)]
  fn new(local: &mut impl Local, rng: &mut SplitMix64) -> Self {
    let size = size(rng.next());
    let tag = rng.next();
    // SAFETY: The size is a multiple of 8, and small.
    let ptr = local.alloc(unsafe { Layout::from_size_align_unchecked(size, 8) });
    // SAFETY: The block has at least 16 bytes and is aligned to 8.
    unsafe {
      ptr.cast::<u64>().write(tag);
      ptr.byte_add(size - 8).cast::<u64>().write(!tag);
    }
    Self { ptr, size, tag }
  }

  /// # Safety
  /// The block came from the same allocator, and nobody else has it.
  #[inline(always)]
  unsafe fn free(self, local: &mut impl Local) {
    // SAFETY: `new` has written both words.
    let (first, last) = unsafe {
      let last = self.ptr.byte_add(self.size - 8).cast::<u64>();
      (self.ptr.cast::<u64>().read(), last.read())
    };
    if first != self.tag || last != !self.tag {
      overwritten(self.size);
    }
    // SAFETY: As the caller promises.
    unsafe { local.free(self.ptr, Layout::from_size_align_unchecked(self.size, 8)) };
  }
}

#[cold]
#[inline(never)]
fn overwritten(size: usize) -> ! {
  println!("a block of {size} bytes was overwritten");
  std::process::exit(1);
}

#[repr(align(128))]
struct Padded<T>(T);

const RING: usize = 8192;

/// Blocks on their way to the next thread.
struct Ring {
  head: Padded<AtomicUsize>,
  tail: Padded<AtomicUsize>,
  blocks: Box<[UnsafeCell<MaybeUninit<Block>>]>,
}

// SAFETY: One thread writes at the tail and one reads at the head, and both publish with a release.
unsafe impl Sync for Ring {}
// SAFETY: The blocks change hands completely.
unsafe impl Send for Ring {}

impl Ring {
  fn new() -> Self {
    Self {
      head: Padded(AtomicUsize::new(0)),
      tail: Padded(AtomicUsize::new(0)),
      blocks: (0..RING)
        .map(|_| UnsafeCell::new(MaybeUninit::uninit()))
        .collect(),
    }
  }

  #[inline(always)]
  fn push(&self, block: Block) -> bool {
    let tail = self.tail.0.load(Ordering::Relaxed);
    if tail.wrapping_sub(self.head.0.load(Ordering::Acquire)) == RING {
      return false;
    }
    // SAFETY: The slot belongs to the thread that pushes until the store below.
    unsafe { (*self.blocks[tail & (RING - 1)].get()).write(block) };
    self.tail.0.store(tail.wrapping_add(1), Ordering::Release);
    true
  }

  #[inline(always)]
  fn pop(&self) -> Option<Block> {
    let head = self.head.0.load(Ordering::Relaxed);
    if head == self.tail.0.load(Ordering::Acquire) {
      return None;
    }
    // SAFETY: The push has written the slot.
    let block = unsafe { (*self.blocks[head & (RING - 1)].get()).assume_init_read() };
    self.head.0.store(head.wrapping_add(1), Ordering::Release);
    Some(block)
  }
}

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

trait Work {
  fn run(&mut self, steps: usize);
  fn held(&self) -> (usize, usize);
  /// Frees the table.
  fn clear(&mut self);
  /// Frees what the other thread has sent, and leaves.
  fn leave(&mut self);
}

struct Worker<'a, L> {
  local: L,
  table: Vec<Block>,
  rng: SplitMix64,
  /// The ring to the next thread, and the one from the thread before.
  rings: Option<(&'a Ring, &'a Ring)>,
}

impl<'a, L: Local> Worker<'a, L> {
  fn new(mut local: L, thread: usize, table: usize, rings: Option<(&'a Ring, &'a Ring)>) -> Self {
    let mut rng = SplitMix64(0x5241_5245_4E41_0007 ^ (thread as u64).wrapping_mul(0x9E37_79B9));
    let table = (0..table)
      .map(|_| Block::new(&mut local, &mut rng))
      .collect();
    Self {
      local,
      table,
      rng,
      rings,
    }
  }
}

impl<L: Local> Work for Worker<'_, L> {
  #[inline(never)]
  fn run(&mut self, steps: usize) {
    let mask = self.table.len() - 1;
    for step in 0..steps {
      let at = self.rng.next() as usize & mask;
      let old = self.table[at];
      match self.rings {
        Some((out, into)) if step & 3 == 0 => {
          if !out.push(old) {
            // SAFETY: The block leaves the table below.
            unsafe { old.free(&mut self.local) };
          }
          for _ in 0..2 {
            let Some(block) = into.pop() else { break };
            // SAFETY: The other thread has given it up.
            unsafe { block.free(&mut self.local) };
          }
        }
        // SAFETY: The block leaves the table below.
        _ => unsafe { old.free(&mut self.local) },
      }
      self.table[at] = Block::new(&mut self.local, &mut self.rng);
    }
  }

  fn held(&self) -> (usize, usize) {
    self.local.held()
  }

  fn clear(&mut self) {
    for block in self.table.drain(..) {
      // SAFETY: Each block of the table is live once.
      unsafe { block.free(&mut self.local) };
    }
  }

  fn leave(&mut self) {
    if let Some((_, into)) = self.rings {
      while let Some(block) = into.pop() {
        // SAFETY: The other thread has given it up.
        unsafe { block.free(&mut self.local) };
      }
    }
    self.local.leave();
  }
}

/// Calls `$run` with what `$name` names for this thread.
macro_rules! with_target {
  ($name:expr, $arena:expr, |$local:ident| $run:expr) => {
    match $name {
      "S0" => {
        let $local = Direct($arena);
        $run
      }
      "S1" => {
        let $local = Handle::<Alone>(ThreadHandle::new($arena).unwrap());
        $run
      }
      "S2" => {
        let $local = Handle::<Drawers>(ThreadHandle::new($arena).unwrap());
        $run
      }
      "S2-map" => {
        let $local = Handle::<DrawersMap>(ThreadHandle::new($arena).unwrap());
        $run
      }
      "S2-held" => {
        let $local = Handle::<DrawersHeld>(ThreadHandle::new($arena).unwrap());
        $run
      }
      "S2-32k" => {
        let $local = Handle::<DrawersMiddle>(ThreadHandle::new($arena).unwrap());
        $run
      }
      "S2-16k" => {
        let $local = Handle::<DrawersSmall>(ThreadHandle::new($arena).unwrap());
        $run
      }
      "S3" => {
        let $local = Tls::<Drawers>(Threaded::new($arena));
        $run
      }
      "S3-map" => {
        let $local = Tls::<DrawersMap>(Threaded::new($arena));
        $run
      }
      "mimalloc3" => {
        let $local = Foreign(mimalloc::MiMalloc);
        $run
      }
      "jemalloc" => {
        let $local = Foreign(tikv_jemallocator::Jemalloc);
        $run
      }
      other => panic!("no target {other}"),
    }
  };
}

fn work<'a>(
  name: &str,
  arena: &'a Arena,
  thread: usize,
  table: usize,
  rings: Option<(&'a Ring, &'a Ring)>,
) -> Box<dyn Work + 'a> {
  with_target!(name, arena, |local| Box::new(Worker::new(
    local, thread, table, rings
  )))
}

/// Runs targets in turns on the same threads, and returns the time of each round for each target, in
/// nanoseconds for a step of one thread: a free and an allocation.
fn steady(
  names: &[&str],
  threads: usize,
  table: usize,
  quarter: bool,
  rounds: usize,
  steps: usize,
) -> Vec<Vec<f64>> {
  let arenas: Vec<Arena> = names.iter().map(|_| arena(128 << 20)).collect();
  let rings: Vec<Vec<Ring>> = names
    .iter()
    .map(|_| (0..threads).map(|_| Ring::new()).collect())
    .collect();
  let barrier = Barrier::new(threads);
  let times = Mutex::new(vec![vec![0f64; rounds]; names.len()]);
  thread::scope(|scope| {
    for me in 0..threads {
      let (arenas, rings, barrier, times) = (&arenas, &rings, &barrier, &times);
      scope.spawn(move || {
        let mut workers: Vec<Box<dyn Work + '_>> = names
          .iter()
          .zip(arenas)
          .zip(rings)
          .map(|((name, arena), rings)| {
            let rings = quarter.then(|| (&rings[me], &rings[(me + threads - 1) % threads]));
            work(name, arena, me, table, rings)
          })
          .collect();
        let mut mine = vec![vec![0f64; rounds]; names.len()];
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
            barrier.wait();
            let start = Instant::now();
            workers[target].run(steps);
            let time = start.elapsed();
            if round >= warm {
              mine[target][round - warm] = time.as_secs_f64() * 1e9 / steps as f64;
            }
          }
        }
        barrier.wait();
        if me == 0 {
          for (name, worker) in names.iter().zip(&workers) {
            let (held, most) = worker.held();
            if most != 0 {
              println!("held,{threads},{table},{name},{held},{most}");
            }
          }
        }
        workers.iter_mut().for_each(|worker| worker.clear());
        barrier.wait();
        workers.iter_mut().for_each(|worker| worker.leave());
        drop(workers);
        // The slowest thread decides.
        let mut times = times.lock().unwrap();
        for (all, mine) in times.iter_mut().flatten().zip(mine.iter().flatten()) {
          *all = all.max(*mine);
        }
      });
    }
  });
  for (name, arena) in names.iter().zip(&arenas) {
    assert_eq!(arena.stats().region_live_allocs(), 0, "{name}");
  }
  times.into_inner().unwrap()
}

fn quantile(values: &[f64], q: f64) -> f64 {
  let mut sorted = values.to_vec();
  sorted.sort_by(f64::total_cmp);
  sorted[((sorted.len() - 1) as f64 * q).round() as usize]
}

/// Prints a line for each target: `steady,threads,table,frees,target,median,p10,p90`, and one for each
/// pair with mimalloc and jemalloc, the median of the ratios of all rounds: `ratio,threads,table,frees,
/// target,other,ratio`.
fn run_steady(names: &[&str], rounds: usize, steps: usize) {
  for table in [512, 4096] {
    for (threads, quarter) in [(1, false), (2, false), (4, false), (2, true), (4, true)] {
      let times = steady(names, threads, table, quarter, rounds, steps);
      let row = format!(
        "{threads},{table},{}",
        if quarter { "quarter" } else { "own" }
      );
      for (name, times) in names.iter().zip(&times) {
        let [low, median, high] = [0.1, 0.5, 0.9].map(|q| quantile(times, q));
        println!("steady,{row},{name},{median:.2},{low:.2},{high:.2}");
      }
      for (other, others) in names.iter().zip(&times) {
        if !matches!(*other, "mimalloc3" | "jemalloc") {
          continue;
        }
        for (name, times) in names.iter().zip(&times) {
          let ratios: Vec<f64> = times.iter().zip(others).map(|(a, b)| a / b).collect();
          println!("ratio,{row},{name},{other},{:.4}", quantile(&ratios, 0.5));
        }
      }
    }
  }
}

/// The processor's own clock.
#[inline(always)]
fn ticks() -> u64 {
  #[cfg(target_arch = "x86_64")]
  // SAFETY: Every x86-64 has these instructions.
  unsafe {
    core::arch::x86_64::_mm_lfence();
    let now = core::arch::x86_64::_rdtsc();
    core::arch::x86_64::_mm_lfence();
    now
  }
  #[cfg(target_arch = "aarch64")]
  // SAFETY: Reading the virtual counter has no effect.
  unsafe {
    let now: u64;
    core::arch::asm!("isb", "mrs {}, cntvct_el0", "isb", out(reg) now, options(nomem, nostack));
    now
  }
}

fn ticks_per_ns() -> f64 {
  let (start, first) = (Instant::now(), ticks());
  while start.elapsed() < Duration::from_millis(50) {
    core::hint::spin_loop();
  }
  (ticks() - first) as f64 / start.elapsed().as_nanos() as f64
}

/// How long each of `count` allocations took, alone and with the first write to the block, in ticks.
fn grow(local: &mut impl Local, thread: usize, count: usize, barrier: &Barrier) -> [Vec<u32>; 2] {
  let mut rng = SplitMix64(0x5241_5245_4E41_0008 ^ (thread as u64).wrapping_mul(0x9E37_79B9));
  let mut alone = vec![1u32; count];
  let mut written = vec![1u32; count];
  let mut blocks = vec![(NonNull::<u8>::dangling(), 1usize); count];
  // Whatever an allocator does for a new thread, it does here.
  let first = Block::new(local, &mut rng);
  // SAFETY: Nobody else has it.
  unsafe { first.free(local) };
  barrier.wait();
  for ((alone, written), block) in alone.iter_mut().zip(&mut written).zip(&mut blocks) {
    let size = size(rng.next());
    // SAFETY: The size is a multiple of 8, and small.
    let layout = unsafe { Layout::from_size_align_unchecked(size, 8) };
    let start = ticks();
    let ptr = black_box(local.alloc(black_box(layout)));
    let there = ticks();
    // SAFETY: The block has at least 16 bytes.
    unsafe {
      ptr.cast::<u64>().write_volatile(1);
      ptr.byte_add(size - 8).cast::<u64>().write_volatile(1);
    }
    let end = ticks();
    *alone = (there - start).min(u32::MAX as u64) as u32;
    *written = (end - start).min(u32::MAX as u64) as u32;
    *block = (ptr, size);
  }
  barrier.wait();
  for (ptr, size) in blocks {
    // SAFETY: Each block is live once.
    unsafe { local.free(ptr, Layout::from_size_align_unchecked(size, 8)) };
  }
  barrier.wait();
  local.leave();
  [alone, written]
}

/// Prints `grow,threads,target,what,p50,p99,p99.9,max,mean` in nanoseconds. The cost of reading the clock is in
/// them, and the line `clock` says how much that is.
fn run_grow(name: &str, threads: usize, count: usize) {
  let rate = ticks_per_ns();
  let mut empty: Vec<f64> = (0..10_000)
    .map(|_| {
      let a = ticks();
      (ticks() - a) as f64 / rate
    })
    .collect();
  empty.sort_by(f64::total_cmp);
  println!(
    "clock,{:.3} ticks per ns,{:.1} ns for an empty measurement",
    rate, empty[5_000]
  );
  let arena = arena(512 << 20);
  let barrier = Barrier::new(threads);
  let all: Mutex<[Vec<u32>; 2]> = Mutex::new([Vec::new(), Vec::new()]);
  thread::scope(|scope| {
    for me in 0..threads {
      let (arena, barrier, all) = (&arena, &barrier, &all);
      scope.spawn(move || {
        let mine = with_target!(name, arena, |local| {
          let mut local = local;
          grow(&mut local, me, count, barrier)
        });
        let mut all = all.lock().unwrap();
        for (all, mine) in all.iter_mut().zip(mine) {
          all.extend(mine);
        }
      });
    }
  });
  assert_eq!(arena.stats().region_live_allocs(), 0, "{name}");
  for (what, mut times) in ["alone", "written"]
    .into_iter()
    .zip(all.into_inner().unwrap())
  {
    times.sort_unstable();
    let at = |q: f64| times[((times.len() - 1) as f64 * q) as usize] as f64 / rate;
    let mean = times.iter().map(|&t| t as f64).sum::<f64>() / times.len() as f64 / rate;
    println!(
      "grow,{threads},{name},{what},{:.1},{:.1},{:.1},{:.1},{:.1}",
      at(0.5),
      at(0.99),
      at(0.999),
      at(1.0),
      mean
    );
  }
}

/// Fills an arena until it refuses the first thread, and returns the bytes that the program has then. One
/// block of four is freed again.
fn fill(local: &mut impl Local, thread: usize, full: &AtomicBool, barrier: &Barrier) -> usize {
  let mut rng = SplitMix64(0x5241_5245_4E41_0009 ^ (thread as u64).wrapping_mul(0x9E37_79B9));
  let mut blocks: Vec<(NonNull<u8>, usize)> = Vec::with_capacity(1 << 20);
  let mut live = 0;
  barrier.wait();
  for step in 0.. {
    if full.load(Ordering::Relaxed) {
      break;
    }
    let size = size(rng.next());
    // SAFETY: The size is a multiple of 8, and small.
    let layout = unsafe { Layout::from_size_align_unchecked(size, 8) };
    let Some(ptr) = local.try_alloc(layout) else {
      full.store(true, Ordering::Relaxed);
      break;
    };
    blocks.push((ptr, size));
    live += size;
    if step & 3 == 3 {
      let at = rng.next() as usize % blocks.len();
      let (ptr, size) = blocks.swap_remove(at);
      live -= size;
      // SAFETY: Each block is live once.
      unsafe { local.free(ptr, Layout::from_size_align_unchecked(size, 8)) };
    }
  }
  barrier.wait();
  for (ptr, size) in blocks {
    // SAFETY: Each block is live once.
    unsafe { local.free(ptr, Layout::from_size_align_unchecked(size, 8)) };
  }
  barrier.wait();
  local.leave();
  live
}

/// Prints `fill,threads,MiB,target,share`: the bytes that the program has, of those that are there for blocks.
fn run_fill(name: &str, threads: usize, mib: usize) {
  let arena = arena(mib << 20);
  let (barrier, full, live) = (
    Barrier::new(threads),
    AtomicBool::new(false),
    AtomicUsize::new(0),
  );
  thread::scope(|scope| {
    for me in 0..threads {
      let (arena, barrier, full, live) = (&arena, &barrier, &full, &live);
      scope.spawn(move || {
        let mine = with_target!(name, arena, |local| {
          let mut local = local;
          fill(&mut local, me, full, barrier)
        });
        live.fetch_add(mine, Ordering::Relaxed);
      });
    }
  });
  let stats = arena.stats();
  assert_eq!(stats.region_live_allocs(), 0, "{name}");
  let share = live.into_inner() as f64 / stats.pool().data_bytes() as f64;
  println!("fill,{threads},{mib},{name},{share:.4}");
}

fn run_spin(name: &str, threads: usize, table: usize, quarter: bool, time: Duration) {
  let arena = arena(128 << 20);
  let rings: Vec<Ring> = (0..threads).map(|_| Ring::new()).collect();
  let (barrier, stop, steps) = (
    Barrier::new(threads),
    AtomicBool::new(false),
    AtomicU64::new(0),
  );
  let start = Instant::now();
  thread::scope(|scope| {
    for me in 0..threads {
      let (arena, rings, barrier, stop, steps) = (&arena, &rings, &barrier, &stop, &steps);
      scope.spawn(move || {
        let rings = quarter.then(|| (&rings[me], &rings[(me + threads - 1) % threads]));
        let mut worker = work(name, arena, me, table, rings);
        barrier.wait();
        while !stop.load(Ordering::Relaxed) {
          worker.run(4096);
          steps.fetch_add(4096, Ordering::Relaxed);
          if start.elapsed() > time {
            stop.store(true, Ordering::Relaxed);
          }
        }
        barrier.wait();
        worker.clear();
        barrier.wait();
        worker.leave();
      });
    }
  });
  let steps = steps.into_inner();
  println!(
    "spin,{name},{threads},{table},{:.2} ns",
    start.elapsed().as_nanos() as f64 * threads as f64 / steps as f64
  );
}

fn main() {
  let args: Vec<String> = std::env::args()
    .skip(1)
    .filter(|arg| arg != "--bench")
    .collect();
  let args: Vec<&str> = args.iter().map(String::as_str).collect();
  let number = |text: &str| text.parse::<usize>().unwrap();
  match args[..] {
    ["--steady", rounds, steps] => run_steady(&TARGETS, number(rounds), number(steps)),
    ["--grow", name, threads, count] => run_grow(name, number(threads), number(count)),
    ["--count", name, table, steps] => {
      let arena = arena(64 << 20);
      let mut worker = work(name, &arena, 0, number(table), None);
      worker.run(number(steps));
      worker.clear();
      worker.leave();
    }
    ["--spin", name, threads, table, frees, ms] => run_spin(
      name,
      number(threads),
      number(table),
      frees == "quarter",
      Duration::from_millis(number(ms) as u64),
    ),
    ["--fill", name, threads, mib] => run_fill(name, number(threads), number(mib)),
    ["--targets"] => println!("{}", TARGETS.join(" ")),
    // The targets that are named, or all.
    ["--verify", ref names @ ..] => {
      let names = if names.is_empty() {
        &TARGETS[..]
      } else {
        names
      };
      run_steady(names, 3, 2048);
      for name in names {
        run_grow(name, 2, 2000);
        if name.starts_with('S') {
          run_fill(name, 2, 16);
        }
      }
      println!("everything holds");
    }
    _ => println!("see the head of this file"),
  }
}
