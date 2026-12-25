use core::{
  alloc::{AllocError, Allocator, GlobalAlloc, Layout},
  hint::black_box,
  mem::{MaybeUninit, size_of},
  ptr::NonNull,
};
use std::{alloc::Global, time::Instant};

use rarena_allocator::mem::keep::{Arrays, Keep, Keeping, Lists};
use rarena_allocator::mem::{
  BackingKind, Config, EpochOptions, Hybrid, LocalArena, LocalHybridArena, LocalSlabArena,
  MemoryOptions, MetricsSnapshot, Options, Slab, TlsfOptions,
};

#[path = "../tests/support/mod.rs"]
mod support;

use support::config::{Bits, Detailed, Tracked};

const W1_SEED: u64 = 0x5241_5245_4E41_0001;
const W1_ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;
const W1_REF_CHECKSUM: u64 = 0xDF29_BC3E_D126_0E49;
const W1_POOL_BYTES: usize = 64 * 1024 * 1024;
const W1_DEPTH: usize = 10_000;
const W1_SIZES: [usize; 6] = [16, 32, 64, 128, 256, 512];
const W1_OPS_PER_ITER: f64 = W1_DEPTH as f64;

#[cfg(target_pointer_width = "64")]
type RlsfPool<'a> = rlsf::Tlsf<'a, u32, u32, 28, 32>;
#[cfg(target_pointer_width = "32")]
type RlsfPool<'a> = rlsf::Tlsf<'a, u32, u32, 25, 32>;

#[derive(Clone, Copy)]
struct SplitMix64 {
  state: u64,
}

impl SplitMix64 {
  #[inline]
  const fn new(seed: u64) -> Self {
    Self { state: seed }
  }

  #[inline]
  fn next(&mut self) -> u64 {
    self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = self.state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
  }
}

#[inline]
const fn fold(acc: u64, tag: u64) -> u64 {
  acc
    .rotate_left(7)
    .wrapping_add(tag)
    .wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

#[inline]
unsafe fn write_u64(ptr: NonNull<u8>, offset: usize, val: u64) {
  // SAFETY: caller guarantees [offset, offset + 8) lies within a live 8-byte aligned block.
  unsafe { ptr.byte_add(offset).cast::<u64>().as_ptr().write(val) };
}

#[inline]
unsafe fn read_u64(ptr: NonNull<u8>, offset: usize) -> u64 {
  // SAFETY: caller guarantees [offset, offset + 8) is initialized and 8-byte aligned.
  unsafe { ptr.byte_add(offset).cast::<u64>().as_ptr().read() }
}

pub struct W1Entry {
  ptr: NonNull<u8>,
  layout: Layout,
  tag: u64,
}

trait W1Target {
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError>;
  /// # Safety
  /// `ptr` must be a live block allocated from `self` with `layout`.
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout);
}

impl<K: Keep> W1Target for Keeping<'_, Hybrid, K> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

impl<C: Config> W1Target for LocalArena<'_, C> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to LocalArena::deallocate.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
struct MimallocTarget;

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
impl W1Target for MimallocTarget {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: layout has nonzero size and power-of-two alignment.
    let ptr = unsafe { mimalloc::MiMalloc.alloc(layout) };
    NonNull::new(ptr).ok_or(AllocError)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: ptr was allocated from MiMalloc with layout.
    unsafe { mimalloc::MiMalloc.dealloc(ptr.as_ptr(), layout) };
  }
}

#[cfg(all(
  not(miri),
  unix,
  not(target_family = "wasm"),
  not(target_os = "android")
))]
struct JemallocTarget;

#[cfg(all(
  not(miri),
  unix,
  not(target_family = "wasm"),
  not(target_os = "android")
))]
impl W1Target for JemallocTarget {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: layout has nonzero size and power-of-two alignment.
    let ptr = unsafe { tikv_jemallocator::Jemalloc.alloc(layout) };
    NonNull::new(ptr).ok_or(AllocError)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: ptr was allocated from Jemalloc with layout.
    unsafe { tikv_jemallocator::Jemalloc.dealloc(ptr.as_ptr(), layout) };
  }
}

struct RlsfTarget<'a>(RlsfPool<'a>);

impl W1Target for RlsfTarget<'_> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    self.0.allocate(layout).ok_or(AllocError)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: ptr was allocated from this rlsf pool with layout.align().
    unsafe { self.0.deallocate(ptr, layout.align()) };
  }
}

struct SystemTarget;

impl W1Target for SystemTarget {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Global.allocate(layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: ptr was allocated from Global with layout.
    unsafe { Global.deallocate(ptr, layout) };
  }
}

fn free_remaining<T: W1Target>(target: &mut T, stack: &mut Vec<W1Entry>) {
  while let Some(entry) = stack.pop() {
    // SAFETY: every entry on stack is live with its recorded layout.
    unsafe { target.dealloc(entry.ptr, entry.layout) };
  }
}

fn run_w1_iter<T: W1Target, const DEPTH: usize, const CORRUPT_FIRST: bool>(
  target: &mut T,
  stack: &mut Vec<W1Entry>,
) -> Result<u64, String> {
  let mut rng = SplitMix64::new(W1_SEED);
  let mut acc = W1_ACC_INIT;
  stack.clear();

  for seq in 1u64..=(DEPTH as u64) {
    let sz = W1_SIZES[(rng.next() % 6) as usize];
    let layout = Layout::from_size_align(sz, 8).unwrap();
    let tag = seq.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_5A5A_A5A5;
    let ptr = target.alloc(layout).map_err(|_| {
      free_remaining(target, stack);
      format!("W1 alloc failed at seq {seq} (size={sz})")
    })?;
    let written = if CORRUPT_FIRST && seq == 1 {
      tag ^ 1
    } else {
      tag
    };
    // SAFETY: ptr is live with sz >= 16 bytes aligned to 8.
    unsafe { write_u64(ptr, 0, written) };
    stack.push(W1Entry { ptr, layout, tag });
  }

  while let Some(entry) = stack.pop() {
    // SAFETY: 0..8 was written in Phase 1 and entry.ptr is live.
    let got = unsafe { read_u64(entry.ptr, 0) };
    if got != entry.tag {
      // Detect corruption before deallocating this entry, then release all live blocks.
      // SAFETY: entry.ptr is live with entry.layout.
      unsafe { target.dealloc(entry.ptr, entry.layout) };
      free_remaining(target, stack);
      return Err(format!(
        "W1 tag corruption detected before deallocation: got={got:#018x}, exp={:#018x}",
        entry.tag
      ));
    }
    acc = fold(acc, entry.tag);
    // SAFETY: entry.ptr is live with entry.layout.
    unsafe { target.dealloc(entry.ptr, entry.layout) };
  }

  Ok(acc)
}

fn make_rarena_opts() -> Options {
  Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(W1_POOL_BYTES),
  )
}

fn verify_slab_variant<const BITMAP: bool>(name: &str, stack: &mut Vec<W1Entry>) {
  let mut arena =
    LocalArena::<Tracked<Slab, BITMAP>>::try_new(make_rarena_opts()).expect("rarena slab init");
  let cks = run_w1_iter::<_, W1_DEPTH, false>(&mut arena, stack).expect("rarena W1 run");
  assert_eq!(cks, W1_REF_CHECKSUM, "{name} W1 checksum mismatch");
  let st = arena.stats();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.fallback_live_allocs(), 0);
  let diag = arena.take_diagnostics();
  assert_eq!(diag.oom_events(), 0);
  assert_eq!(diag.fallback_events(), 0);

  // Corrupted-trace negative control must reject and leak 0 allocations.
  let neg = run_w1_iter::<_, W1_DEPTH, true>(&mut arena, stack);
  assert!(neg.is_err(), "{name} corrupted W1 trace MUST be rejected");
  assert_eq!(arena.stats().region_live_allocs(), 0);

  let sz_no = size_of::<LocalArena<'static, Tracked<Slab, BITMAP>>>();
  let sz_det = size_of::<LocalArena<'static, Detailed<Tracked<Slab, BITMAP>>>>();
  assert_eq!(
    sz_det - sz_no,
    size_of::<MetricsSnapshot>(),
    "{name} NoMetrics must add exactly 0 bytes compared to DetailedMetrics - MetricsSnapshot"
  );
}

fn make_hybrid_opts() -> Options {
  Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(W1_POOL_BYTES),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(1024 * 1024))
}

fn verify_hybrid_variant<const BITMAP: bool>(name: &str, stack: &mut Vec<W1Entry>) {
  let mut arena =
    LocalArena::<Tracked<Hybrid, BITMAP>>::try_new(make_hybrid_opts()).expect("rarena hybrid init");
  let cks = run_w1_iter::<_, W1_DEPTH, false>(&mut arena, stack).expect("rarena hybrid W1 run");
  assert_eq!(cks, W1_REF_CHECKSUM, "{name} W1 checksum mismatch");
  let st = arena.stats();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.fallback_live_allocs(), 0);
  let diag = arena.take_diagnostics();
  assert_eq!(diag.oom_events(), 0);
  assert_eq!(diag.fallback_events(), 0);

  let neg = run_w1_iter::<_, W1_DEPTH, true>(&mut arena, stack);
  assert!(neg.is_err(), "{name} corrupted W1 trace MUST be rejected");
  assert_eq!(arena.stats().region_live_allocs(), 0);

  let sz_no = size_of::<LocalArena<'static, Tracked<Hybrid, BITMAP>>>();
  let sz_det = size_of::<LocalArena<'static, Detailed<Tracked<Hybrid, BITMAP>>>>();
  assert_eq!(
    sz_det - sz_no,
    size_of::<MetricsSnapshot>(),
    "{name} NoMetrics must add exactly 0 bytes compared to DetailedMetrics - MetricsSnapshot"
  );
}

fn run_verify() {
  let mut stack = Vec::with_capacity(W1_DEPTH);

  verify_slab_variant::<false>("LocalSlab[Freelist]", &mut stack);
  verify_slab_variant::<true>("LocalSlab[Bitmap]", &mut stack);
  verify_hybrid_variant::<false>("LocalHybrid[Freelist]", &mut stack);
  verify_hybrid_variant::<true>("LocalHybrid[Bitmap]", &mut stack);

  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  {
    let mut mi = MimallocTarget;
    let cks = run_w1_iter::<_, W1_DEPTH, false>(&mut mi, &mut stack).expect("mimalloc3 W1 run");
    assert_eq!(cks, W1_REF_CHECKSUM, "mimalloc3 W1 checksum mismatch");
  }

  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  {
    let mut je = JemallocTarget;
    let cks = run_w1_iter::<_, W1_DEPTH, false>(&mut je, &mut stack).expect("jemalloc W1 run");
    assert_eq!(cks, W1_REF_CHECKSUM, "jemalloc W1 checksum mismatch");
  }

  let mut rlsf_backing = vec![MaybeUninit::<u8>::uninit(); W1_POOL_BYTES];
  {
    let mut pool = RlsfPool::new();
    pool.insert_free_block(&mut rlsf_backing);
    let mut target = RlsfTarget(pool);
    let cks = run_w1_iter::<_, W1_DEPTH, false>(&mut target, &mut stack).expect("rlsf W1 run");
    assert_eq!(cks, W1_REF_CHECKSUM, "rlsf W1 checksum mismatch");
  }
  drop(rlsf_backing);

  let mut sys = SystemTarget;
  let cks = run_w1_iter::<_, W1_DEPTH, false>(&mut sys, &mut stack).expect("system W1 run");
  assert_eq!(cks, W1_REF_CHECKSUM, "system W1 checksum mismatch");

  let sz_fl = size_of::<LocalSlabArena<'static>>();
  let sz_bm = size_of::<LocalArena<'static, Bits<Slab>>>();
  println!(
    "w1_slab --verify: PASS (checksum={W1_REF_CHECKSUM:#018X}, size_of(Freelist)={sz_fl}, size_of(Bitmap)={sz_bm})"
  );
}

fn time_half_block<T: W1Target>(
  target: &mut T,
  stack: &mut Vec<W1Entry>,
  samples: usize,
) -> Vec<f64> {
  let mut out = Vec::with_capacity(samples);
  for _ in 0..samples {
    let t0 = Instant::now();
    let cks = run_w1_iter::<_, W1_DEPTH, false>(target, stack).expect("W1 timed iter");
    let dt = t0.elapsed();
    let cks = black_box(cks);
    assert_eq!(cks, W1_REF_CHECKSUM);
    out.push(dt.as_nanos() as f64 / W1_OPS_PER_ITER);
  }
  out
}

fn run_abba_target<A: W1Target>(
  rarena: &mut A,
  check_clean: impl FnOnce(&mut A),
  contender: &str,
  max_blocks: usize,
  samples: usize,
) {
  let mut stack = Vec::with_capacity(W1_DEPTH);

  let mut system = SystemTarget;
  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  let mut mimalloc = MimallocTarget;
  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  let mut jemalloc = JemallocTarget;
  let mut rlsf_backing = if contender == "rlsf" {
    vec![MaybeUninit::<u8>::uninit(); W1_POOL_BYTES]
  } else {
    Vec::new()
  };
  let mut rlsf_target = if contender == "rlsf" {
    let mut pool = RlsfPool::new();
    pool.insert_free_block(&mut rlsf_backing);
    Some(RlsfTarget(pool))
  } else {
    None
  };

  for _ in 0..5 {
    assert_eq!(
      run_w1_iter::<_, W1_DEPTH, false>(rarena, &mut stack).unwrap(),
      W1_REF_CHECKSUM
    );
    match contender {
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => assert_eq!(
        run_w1_iter::<_, W1_DEPTH, false>(&mut mimalloc, &mut stack).unwrap(),
        W1_REF_CHECKSUM
      ),
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => assert_eq!(
        run_w1_iter::<_, W1_DEPTH, false>(&mut jemalloc, &mut stack).unwrap(),
        W1_REF_CHECKSUM
      ),
      "rlsf" => assert_eq!(
        run_w1_iter::<_, W1_DEPTH, false>(rlsf_target.as_mut().unwrap(), &mut stack).unwrap(),
        W1_REF_CHECKSUM
      ),
      "system" => assert_eq!(
        run_w1_iter::<_, W1_DEPTH, false>(&mut system, &mut stack).unwrap(),
        W1_REF_CHECKSUM
      ),
      other => panic!("unsupported contender: {other}"),
    }
  }

  let mut json = String::new();
  json.push_str(&format!(
    "{{\"checksum\":\"{W1_REF_CHECKSUM:#018X}\",\"blocks\":["
  ));

  for blk in 0..max_blocks {
    if blk > 0 {
      json.push(',');
    }
    let a1 = time_half_block(rarena, &mut stack, samples);
    let (b1, b2) = match contender {
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => (
        time_half_block(&mut mimalloc, &mut stack, samples),
        time_half_block(&mut mimalloc, &mut stack, samples),
      ),
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => (
        time_half_block(&mut jemalloc, &mut stack, samples),
        time_half_block(&mut jemalloc, &mut stack, samples),
      ),
      "rlsf" => {
        let r = rlsf_target.as_mut().unwrap();
        (
          time_half_block(r, &mut stack, samples),
          time_half_block(r, &mut stack, samples),
        )
      }
      "system" => (
        time_half_block(&mut system, &mut stack, samples),
        time_half_block(&mut system, &mut stack, samples),
      ),
      other => panic!("unsupported contender: {other}"),
    };
    let a2 = time_half_block(rarena, &mut stack, samples);

    json.push_str("{\"a1\":");
    push_f64_array(&mut json, &a1);
    json.push_str(",\"b1\":");
    push_f64_array(&mut json, &b1);
    json.push_str(",\"b2\":");
    push_f64_array(&mut json, &b2);
    json.push_str(",\"a2\":");
    push_f64_array(&mut json, &a2);
    json.push('}');
  }

  json.push_str("]}");

  check_clean(rarena);

  println!("{json}");
}

fn run_abba_for_tracker<const BITMAP: bool>(contender: &str, max_blocks: usize, samples: usize) {
  let mut rarena =
    LocalArena::<Tracked<Slab, BITMAP>>::try_new(make_rarena_opts()).expect("rarena slab init");
  run_abba_target(
    &mut rarena,
    |a| {
      let st = a.stats();
      assert_eq!(st.region_live_allocs(), 0);
      assert_eq!(st.fallback_live_allocs(), 0);
      let diag = a.take_diagnostics();
      assert_eq!(diag.oom_events(), 0);
      assert_eq!(diag.fallback_events(), 0);
    },
    contender,
    max_blocks,
    samples,
  );
}

/// Stacks of `N` blocks in front of the engines.
struct Front<const N: usize, const BITS: bool>;

impl<const N: usize, const BITS: bool> Config for Front<N, BITS> {
  type Engines = Hybrid;
  type Metrics = rarena_allocator::mem::NoMetrics;
  const SLOT_TRACKER: rarena_allocator::mem::SlotTracker = if BITS {
    rarena_allocator::mem::SlotTracker::Bitmap
  } else {
    rarena_allocator::mem::SlotTracker::Freelist
  };
  const SPIKE_FRONT: usize = N;
}

fn run_abba_with_front<const N: usize, const BITS: bool>(
  contender: &str,
  max_blocks: usize,
  samples: usize,
) {
  run_abba_target(
    &mut LocalArena::<Front<N, BITS>>::try_new(make_hybrid_opts()).expect("rarena hybrid init"),
    |a| assert_eq!(a.stats().region_live_allocs(), 0),
    contender,
    max_blocks,
    samples,
  );
}

fn run_abba_for_keeping<K: Keep>(contender: &str, max_blocks: usize, samples: usize) {
  let arena = LocalHybridArena::try_new(make_hybrid_opts()).expect("rarena hybrid init");
  run_abba_target(
    &mut Keeping::<Hybrid, K>::new(arena),
    |a| assert_eq!(a.stats().region_live_allocs(), 0),
    contender,
    max_blocks,
    samples,
  );
}

fn run_abba_for_hybrid<const BITMAP: bool>(contender: &str, max_blocks: usize, samples: usize) {
  let mut rarena =
    LocalArena::<Tracked<Hybrid, BITMAP>>::try_new(make_hybrid_opts()).expect("rarena hybrid init");
  run_abba_target(
    &mut rarena,
    |a| {
      let st = a.stats();
      assert_eq!(st.region_live_allocs(), 0);
      assert_eq!(st.fallback_live_allocs(), 0);
      let diag = a.take_diagnostics();
      assert_eq!(diag.oom_events(), 0);
      assert_eq!(diag.fallback_events(), 0);
    },
    contender,
    max_blocks,
    samples,
  );
}

fn push_f64_array(out: &mut String, vals: &[f64]) {
  out.push('[');
  for (i, v) in vals.iter().enumerate() {
    if i > 0 {
      out.push(',');
    }
    out.push_str(&format!("{v:.6}"));
  }
  out.push(']');
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w1_freelist_hot_nometrics(
  arena: &mut LocalSlabArena<'_>,
  stack: &mut Vec<W1Entry>,
) -> u64 {
  run_w1_iter::<_, 1_000, false>(arena, stack).expect("callgrind nometrics W1 freelist")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w1_freelist_hot_detailed(
  arena: &mut LocalArena<'_, Detailed<Slab>>,
  stack: &mut Vec<W1Entry>,
) -> u64 {
  run_w1_iter::<_, 1_000, false>(arena, stack).expect("callgrind detailed W1 freelist")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w1_bitmap_hot_nometrics(
  arena: &mut LocalArena<'_, Bits<Slab>>,
  stack: &mut Vec<W1Entry>,
) -> u64 {
  run_w1_iter::<_, 1_000, false>(arena, stack).expect("callgrind nometrics W1 bitmap")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w1_bitmap_hot_detailed(
  arena: &mut LocalArena<'_, Detailed<Bits<Slab>>>,
  stack: &mut Vec<W1Entry>,
) -> u64 {
  run_w1_iter::<_, 1_000, false>(arena, stack).expect("callgrind detailed W1 bitmap")
}

fn run_callgrind_freelist(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let mut stack = Vec::with_capacity(1_000);
  if detailed {
    let mut arena =
      LocalArena::<Detailed<Slab>>::try_from_slice(&mut storage, Options::new()).expect("arena");
    let cks = black_box(rarena_w1_freelist_hot_detailed(&mut arena, &mut stack));
    assert_ne!(cks, 0);
    println!(
      "counted {} allocations",
      arena.stats().metrics().unwrap().alloc_count()
    );
  } else {
    let mut arena = LocalSlabArena::try_from_slice(&mut storage, Options::new()).expect("arena");
    let cks = black_box(rarena_w1_freelist_hot_nometrics(&mut arena, &mut stack));
    assert_ne!(cks, 0);
  }
}

fn run_callgrind_bitmap(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let mut stack = Vec::with_capacity(1_000);
  if detailed {
    let mut arena =
      LocalArena::<Detailed<Bits<Slab>>>::try_from_slice(&mut storage, Options::new())
        .expect("arena");
    let cks = black_box(rarena_w1_bitmap_hot_detailed(&mut arena, &mut stack));
    assert_ne!(cks, 0);
    println!(
      "counted {} allocations",
      arena.stats().metrics().unwrap().alloc_count()
    );
  } else {
    let mut arena =
      LocalArena::<Bits<Slab>>::try_from_slice(&mut storage, Options::new()).expect("arena");
    let cks = black_box(rarena_w1_bitmap_hot_nometrics(&mut arena, &mut stack));
    assert_ne!(cks, 0);
  }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w1_hybrid_hot_nometrics(
  arena: &mut LocalHybridArena<'_>,
  stack: &mut Vec<W1Entry>,
) -> u64 {
  run_w1_iter::<_, 1_000, false>(arena, stack).expect("callgrind nometrics W1 hybrid")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w1_hybrid_hot_detailed(
  arena: &mut LocalArena<'_, Detailed<Hybrid>>,
  stack: &mut Vec<W1Entry>,
) -> u64 {
  run_w1_iter::<_, 1_000, false>(arena, stack).expect("callgrind detailed W1 hybrid")
}

fn run_callgrind_hybrid(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(256 * 1024));
  let mut stack = Vec::with_capacity(1_000);
  if detailed {
    let mut arena =
      LocalArena::<Detailed<Hybrid>>::try_from_slice(&mut storage, opts).expect("hybrid arena");
    let cks = black_box(rarena_w1_hybrid_hot_detailed(&mut arena, &mut stack));
    assert_ne!(cks, 0);
    println!(
      "counted {} allocations",
      arena.stats().metrics().unwrap().alloc_count()
    );
  } else {
    let mut arena = LocalHybridArena::try_from_slice(&mut storage, opts).expect("hybrid arena");
    let cks = black_box(rarena_w1_hybrid_hot_nometrics(&mut arena, &mut stack));
    assert_ne!(cks, 0);
  }
}

/// The same trace through a thread-local handle: what finding the slot costs beside a direct owner.
#[cfg(all(
  target_os = "linux",
  target_pointer_width = "64",
  any(target_env = "gnu", target_env = "musl"),
  any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod tls_handle {
  use super::*;

  rarena_allocator::thread_local_arena! { pub struct HybridTls: Hybrid; }

  impl W1Target for HybridTls {
    #[inline(always)]
    fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
      Allocator::allocate(self, layout).map(NonNull::cast)
    }

    #[inline(always)]
    unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
      // SAFETY: forwarded unchanged to the handle's own slot.
      unsafe { Allocator::deallocate(self, ptr, layout) };
    }
  }

  #[unsafe(no_mangle)]
  #[inline(never)]
  pub fn rarena_w1_tls_hybrid_hot_nometrics(
    handle: &mut HybridTls,
    stack: &mut Vec<W1Entry>,
  ) -> u64 {
    run_w1_iter::<_, 1_000, false>(handle, stack).expect("callgrind nometrics W1 TLS hybrid")
  }

  pub fn run_callgrind() {
    let opts = Options::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(4 * 1024 * 1024 + 65536),
      )
      .with_epoch(
        EpochOptions::new()
          .with_chunk_size(64 * 1024)
          .with_initial_chunks(1),
      )
      .with_tlsf(TlsfOptions::new().with_span_size(256 * 1024));
    HybridTls.init(opts).expect("TLS hybrid arena");
    let mut stack = Vec::with_capacity(1_000);
    let cks = black_box(rarena_w1_tls_hybrid_hot_nometrics(
      &mut HybridTls.clone(),
      &mut stack,
    ));
    assert_ne!(cks, 0);
    HybridTls.try_destroy().expect("every block was freed");
  }
}

fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if args.iter().any(|a| a == "--print-nometrics-size") {
    println!("{}", size_of::<LocalSlabArena<'static>>());
    return;
  }
  if args.iter().any(|a| a == "--print-bitmap-nometrics-size") {
    println!("{}", size_of::<LocalArena<'static, Bits<Slab>>>());
    return;
  }
  if args.iter().any(|a| a == "--print-hybrid-nometrics-size") {
    println!("{}", size_of::<LocalHybridArena<'static>>());
    return;
  }
  if args.iter().any(|a| a == "--callgrind-nometrics") {
    run_callgrind_freelist(false);
    return;
  }
  if args.iter().any(|a| a == "--callgrind-detailed") {
    run_callgrind_freelist(true);
    return;
  }
  if args.iter().any(|a| a == "--callgrind-bitmap-nometrics") {
    run_callgrind_bitmap(false);
    return;
  }
  if args.iter().any(|a| a == "--callgrind-bitmap-detailed") {
    run_callgrind_bitmap(true);
    return;
  }
  if args.iter().any(|a| a == "--callgrind-hybrid-nometrics") {
    run_callgrind_hybrid(false);
    return;
  }
  if args.iter().any(|a| a == "--callgrind-hybrid-detailed") {
    run_callgrind_hybrid(true);
    return;
  }
  #[cfg(all(
    target_os = "linux",
    target_pointer_width = "64",
    any(target_env = "gnu", target_env = "musl"),
    any(target_arch = "x86_64", target_arch = "aarch64")
  ))]
  if args.iter().any(|a| a == "--callgrind-tls-nometrics") {
    tls_handle::run_callgrind();
    return;
  }
  if args.iter().any(|a| a == "--abba-json") {
    let mut contender = String::from("mimalloc3");
    let mut variant = String::from("freelist");
    let mut max_blocks = 14usize;
    let mut samples = 100usize;
    let mut i = 0;
    while i < args.len() {
      match args[i].as_str() {
        "--contender" => {
          i += 1;
          contender = args[i].clone();
        }
        "--variant" => {
          i += 1;
          variant = args[i].clone();
        }
        "--max-blocks" => {
          i += 1;
          max_blocks = args[i].parse().expect("valid --max-blocks");
        }
        "--samples" => {
          i += 1;
          samples = args[i].parse().expect("valid --samples");
        }
        _ => {}
      }
      i += 1;
    }
    match variant.as_str() {
      "freelist" => run_abba_for_tracker::<false>(&contender, max_blocks, samples),
      "bitmap" => run_abba_for_tracker::<true>(&contender, max_blocks, samples),
      "hybrid" => run_abba_for_hybrid::<false>(&contender, max_blocks, samples),
      "arrays-64" => run_abba_for_keeping::<Arrays<64>>(&contender, max_blocks, samples),
      "front-64" => run_abba_with_front::<64, false>(&contender, max_blocks, samples),
      "front-64-bits" => run_abba_with_front::<64, true>(&contender, max_blocks, samples),
      "front-32" => run_abba_with_front::<32, false>(&contender, max_blocks, samples),
      "front-32-bits" => run_abba_with_front::<32, true>(&contender, max_blocks, samples),
      "arrays-16" => run_abba_for_keeping::<Arrays<16>>(&contender, max_blocks, samples),
      "lists-64" => run_abba_for_keeping::<Lists<64>>(&contender, max_blocks, samples),
      "hybrid-bitmap" => run_abba_for_hybrid::<true>(&contender, max_blocks, samples),
      other => panic!("unsupported variant: {other}"),
    }
    return;
  }
  run_verify();
}
