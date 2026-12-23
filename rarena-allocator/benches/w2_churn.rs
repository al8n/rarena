use core::{
  alloc::{AllocError, Allocator, GlobalAlloc, Layout},
  hint::black_box,
  mem::MaybeUninit,
  ptr::NonNull,
};
use std::{alloc::Global, time::Instant};

use rarena_allocator::mem::{
  BackingKind, BitmapTracker, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics,
  DiagnosticsSnapshot, EpochOptions, FallbackGlobal, FreeTracker, IntrusiveFreelist,
  LocalHybridArena, LocalSlabArena, MemoryOptions, MetricsPolicy, NoMetrics, OomPolicy, Options,
  ReturnError, TlsfOptions,
};

const W2_SEED: u64 = 0x5241_5245_4E41_0002;
const W2_ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;
const W2_REF_CHECKSUM: u64 = 0x02E9_E5F6_B45D_B003;
const W2_POOL_BYTES: usize = 64 * 1024 * 1024;
/// About three quarters of what the objects of the trace need.
const W2_FULL_BYTES: usize = 4 * 1024 * 1024;
const W2_TABLE_LEN: usize = 4_096;
const W2_STEPS: usize = 50_000;
const W2_OPS_PER_ITER: f64 = W2_STEPS as f64;
const W2_NEG_VICTIM_IDX: usize = 2_131;
const W2_NEG_VICTIM_SIZE: usize = 4_096;
const W2_NEG_VICTIM_HEAD: u64 = 0x83E6_CEED_E9B5_811A;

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
const fn log_uniform(u: u64, min_exp: u32) -> usize {
  let span = 12 - min_exp + 1;
  let exp = min_exp + ((u >> 56) as u32 % span);
  let frac = (u & 0xFFFF) as usize;
  let raw = if exp == 12 {
    4096
  } else {
    (1usize << exp) + (((1usize << exp) * frac) >> 16)
  };
  (raw + 7) & !7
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

pub struct W2Entry {
  ptr: NonNull<u8>,
  layout: Layout,
  tag: u64,
}

trait W2Target {
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError>;
  /// # Safety
  /// `ptr` must be a live block allocated from `self` with `layout`.
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout);
}

impl<T: FreeTracker, M: MetricsPolicy> W2Target
  for LocalSlabArena<'_, DefaultSlabClasses, T, 16, 13, ReturnError, M>
{
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to LocalSlabArena::deallocate.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

impl<T: FreeTracker, O: OomPolicy, M: MetricsPolicy> W2Target
  for LocalHybridArena<'_, DefaultSlabClasses, T, DefaultTlsfProfile, 16, 13, true, true, O, M>
{
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to LocalHybridArena::deallocate.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
struct MimallocTarget;

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
impl W2Target for MimallocTarget {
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
impl W2Target for JemallocTarget {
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

impl W2Target for RlsfTarget<'_> {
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

impl W2Target for SystemTarget {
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

struct DeallocCountingTarget<'a, T: W2Target> {
  inner: &'a mut T,
  deallocs: usize,
}

impl<T: W2Target> W2Target for DeallocCountingTarget<'_, T> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    self.inner.alloc(layout)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    self.deallocs += 1;
    // SAFETY: forwarded unchanged.
    unsafe { self.inner.dealloc(ptr, layout) };
  }
}

fn free_table<T: W2Target>(target: &mut T, table: &mut Vec<W2Entry>) {
  for entry in table.drain(..) {
    // SAFETY: every entry in table is currently live with its recorded layout.
    unsafe { target.dealloc(entry.ptr, entry.layout) };
  }
}

/// Executes one W2 iteration, timing only the churn loop, and returns `(checksum, churn_nanos)`.
fn run_w2_iter_timed<T: W2Target>(
  target: &mut T,
  table: &mut Vec<W2Entry>,
  table_len: usize,
  steps: usize,
  corrupt_idx_2131_tail: bool,
) -> Result<(u64, u128), String> {
  debug_assert!(table_len.is_power_of_two());
  let mask = table_len - 1;
  let mut rng = SplitMix64::new(W2_SEED);
  let mut acc = W2_ACC_INIT;
  table.clear();

  // Prepopulate table[0..table_len] before starting the timer.
  for idx in 0..table_len {
    let sz = log_uniform(rng.next(), 4);
    let layout = Layout::from_size_align(sz, 8).unwrap();
    let tag = rng.next();
    let ptr = target.alloc(layout).map_err(|_| {
      free_table(target, table);
      format!("W2 prepop alloc failed at idx {idx} (size={sz})")
    })?;
    // SAFETY: ptr is live with sz >= 16 aligned to 8.
    unsafe {
      write_u64(ptr, 0, tag);
      write_u64(ptr, sz - 8, tag.rotate_left(13));
    }
    table.push(W2Entry { ptr, layout, tag });
  }

  if corrupt_idx_2131_tail {
    let (victim_ptr, victim_size, victim_tag) = {
      let entry = &table[W2_NEG_VICTIM_IDX];
      (entry.ptr, entry.layout.size(), entry.tag)
    };
    if victim_size != W2_NEG_VICTIM_SIZE || victim_tag != W2_NEG_VICTIM_HEAD {
      free_table(target, table);
      return Err(format!(
        "W2 index-2131 expected (size={W2_NEG_VICTIM_SIZE}, head={W2_NEG_VICTIM_HEAD:#018x}), got (size={victim_size}, head={victim_tag:#018x})",
      ));
    }
    // Flip bit 0 of the prepopulation tail at index 2131 (first churn victim at step 0).
    // SAFETY: [sz - 8 .. sz) is live and initialized.
    unsafe {
      write_u64(victim_ptr, victim_size - 8, victim_tag.rotate_left(13) ^ 1);
    }
  }

  // Timed churn loop.
  let t0 = Instant::now();
  for step in 0..steps {
    let i = (rng.next() as usize) & mask;
    let entry = &table[i];
    let old_sz = entry.layout.size();
    // SAFETY: both endpoints were written above and entry.ptr is live.
    let (head, tail) = unsafe { (read_u64(entry.ptr, 0), read_u64(entry.ptr, old_sz - 8)) };
    if head != entry.tag || tail != entry.tag.rotate_left(13) {
      // Reject corrupted victim before deallocating it.
      return Err(format!(
        "W2 corruption detected before victim deallocation at step {step} idx {i}"
      ));
    }
    acc = fold(acc, entry.tag);
    let old_ptr = entry.ptr;
    let old_layout = entry.layout;
    // SAFETY: old_ptr is live with old_layout.
    unsafe { target.dealloc(old_ptr, old_layout) };

    let new_sz = log_uniform(rng.next(), 4);
    let new_layout = Layout::from_size_align(new_sz, 8).unwrap();
    let new_tag = rng.next();
    let new_ptr = match target.alloc(new_layout) {
      Ok(p) => p,
      Err(_) => {
        // Remove the already-freed slot before cleaning up the remaining live entries.
        table.swap_remove(i);
        free_table(target, table);
        return Err(format!(
          "W2 churn alloc failed at step {step} idx {i} (size={new_sz})"
        ));
      }
    };
    // SAFETY: new_ptr is live with new_sz >= 16 aligned to 8.
    unsafe {
      write_u64(new_ptr, 0, new_tag);
      write_u64(new_ptr, new_sz - 8, new_tag.rotate_left(13));
    }
    table[i] = W2Entry {
      ptr: new_ptr,
      layout: new_layout,
      tag: new_tag,
    };
  }
  let dt_ns = t0.elapsed().as_nanos();

  // Verify remaining live entries after stopping the timer.
  for (idx, entry) in table.iter().enumerate() {
    let sz = entry.layout.size();
    // SAFETY: both endpoints were written above and entry.ptr is live.
    let (head, tail) = unsafe { (read_u64(entry.ptr, 0), read_u64(entry.ptr, sz - 8)) };
    if head != entry.tag || tail != entry.tag.rotate_left(13) {
      return Err(format!(
        "W2 survivor corruption detected before deallocation at idx {idx}"
      ));
    }
    acc = fold(acc, entry.tag);
  }
  free_table(target, table);

  Ok((acc, dt_ns))
}

/// How the objects of the trace come to an allocator.
#[derive(Clone, Copy)]
enum Trace {
  /// Every object has to fit.
  Whole,
  /// The allocator has too little memory. Whenever it refuses an object, the trace drops others until
  /// the object fits, as a cache does.
  Evicting,
}

/// Executes the trace on an allocator that is full, and returns the time of its second half.
fn run_w2_evicting<T: W2Target>(target: &mut T, table_len: usize, steps: usize) -> u128 {
  debug_assert!(table_len.is_power_of_two());
  let mask = table_len - 1;
  let mut rng = SplitMix64::new(W2_SEED);
  let mut table: Vec<Option<W2Entry>> = (0..table_len).map(|_| None).collect();
  let mut hand = 0;
  let mut start = Instant::now();
  for step in 0..2 * steps {
    if step == steps {
      start = Instant::now();
    }
    let i = (rng.next() as usize) & mask;
    if let Some(old) = table[i].take() {
      drop_object(target, old);
    }
    let size = log_uniform(rng.next(), 4);
    let layout = Layout::from_size_align(size, 8).unwrap();
    let tag = rng.next();
    let ptr = loop {
      if let Ok(ptr) = target.alloc(layout) {
        break ptr;
      }
      let victim = (0..table_len)
        .map(|n| (hand + n) & mask)
        .find(|&n| table[n].is_some())
        .expect("an empty allocator serves an object");
      hand = victim + 1;
      drop_object(target, table[victim].take().unwrap());
    };
    // SAFETY: `ptr` is live with `size >= 16` bytes and aligned to 8.
    unsafe {
      write_u64(ptr, 0, tag);
      write_u64(ptr, size - 8, tag.rotate_left(13));
    }
    table[i] = Some(W2Entry { ptr, layout, tag });
  }
  let nanos = start.elapsed().as_nanos();
  for old in table.into_iter().flatten() {
    drop_object(target, old);
  }
  nanos
}

fn drop_object<T: W2Target>(target: &mut T, old: W2Entry) {
  // SAFETY: Both words were written when the object was made, and it is live.
  let ends = unsafe {
    (
      read_u64(old.ptr, 0),
      read_u64(old.ptr, old.layout.size() - 8),
    )
  };
  assert_eq!(ends, (old.tag, old.tag.rotate_left(13)));
  // SAFETY: The object is live with this layout, and the table no longer has it.
  unsafe { target.dealloc(old.ptr, old.layout) };
}

fn make_rarena_opts() -> Options {
  Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(W2_POOL_BYTES),
  )
}

fn verify_slab_variant<T: FreeTracker>(name: &str, table: &mut Vec<W2Entry>) {
  let mut arena = LocalSlabArena::<DefaultSlabClasses, T, 16, 13, ReturnError, NoMetrics>::try_new(
    make_rarena_opts(),
  )
  .expect("rarena slab init");
  let (cks, _) =
    run_w2_iter_timed(&mut arena, table, W2_TABLE_LEN, W2_STEPS, false).expect("rarena W2 run");
  assert_eq!(cks, W2_REF_CHECKSUM, "{name} W2 checksum mismatch");
  let st = arena.stats().expect("stats");
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.fallback_live_allocs(), 0);
  let diag = arena.take_diagnostics().expect("diag");
  assert_eq!(diag.oom_events(), 0);
  assert_eq!(diag.fallback_events(), 0);

  // Verify W2 index-2131 prepopulation-tail corruption is rejected before any victim deallocation.
  let mut counted = DeallocCountingTarget {
    inner: &mut arena,
    deallocs: 0,
  };
  let neg = run_w2_iter_timed(&mut counted, table, W2_TABLE_LEN, W2_STEPS, true);
  assert!(
    neg.is_err(),
    "{name} index-2131 prepopulation-tail corruption must be rejected"
  );
  assert_eq!(
    counted.deallocs, 0,
    "{name} index-2131 corruption must be rejected before first victim deallocation"
  );
  free_table(&mut arena, table);
  assert_eq!(arena.stats().expect("stats").region_live_allocs(), 0);
}

fn make_hybrid_opts() -> Options {
  Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(W2_POOL_BYTES),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(1024 * 1024))
}

type FullHybrid<O> = LocalHybridArena<
  'static,
  DefaultSlabClasses,
  IntrusiveFreelist,
  DefaultTlsfProfile,
  16,
  13,
  true,
  true,
  O,
  NoMetrics,
>;

fn make_full_hybrid<O: OomPolicy>() -> FullHybrid<O> {
  let opts = make_hybrid_opts().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(W2_FULL_BYTES),
  );
  FullHybrid::<O>::try_new(opts).expect("rarena hybrid init")
}

fn check_full_hybrid<O: OomPolicy>(arena: &FullHybrid<O>) -> DiagnosticsSnapshot {
  assert_eq!(arena.stats().expect("stats").total_live_allocs(), 0);
  let diag = arena.take_diagnostics().expect("diag");
  assert_ne!(diag.oom_events() + diag.fallback_events(), 0);
  diag
}

fn verify_full_hybrid(table: &mut Vec<W2Entry>) {
  let mut arena = make_full_hybrid::<FallbackGlobal>();
  let (cks, _) =
    run_w2_iter_timed(&mut arena, table, W2_TABLE_LEN, W2_STEPS, false).expect("full hybrid W2");
  assert_eq!(cks, W2_REF_CHECKSUM, "full hybrid W2 checksum mismatch");
  println!("full, with a fallback: {:?}", check_full_hybrid(&arena));

  let mut arena = make_full_hybrid::<ReturnError>();
  run_w2_evicting(&mut arena, W2_TABLE_LEN, W2_STEPS);
  println!("full, evicting: {:?}", check_full_hybrid(&arena));
}

fn verify_hybrid_variant<T: FreeTracker>(name: &str, table: &mut Vec<W2Entry>) {
  let mut arena = LocalHybridArena::<
    DefaultSlabClasses,
    T,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    NoMetrics,
  >::try_new(make_hybrid_opts())
  .expect("rarena hybrid init");
  let (cks, _) =
    run_w2_iter_timed(&mut arena, table, W2_TABLE_LEN, W2_STEPS, false).expect("rarena hybrid W2");
  assert_eq!(cks, W2_REF_CHECKSUM, "{name} W2 checksum mismatch");
  let st = arena.stats().expect("stats");
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.fallback_live_allocs(), 0);
  let diag = arena.take_diagnostics().expect("diag");
  assert_eq!(diag.oom_events(), 0);
  assert_eq!(diag.fallback_events(), 0);

  let mut counted = DeallocCountingTarget {
    inner: &mut arena,
    deallocs: 0,
  };
  let neg = run_w2_iter_timed(&mut counted, table, W2_TABLE_LEN, W2_STEPS, true);
  assert!(
    neg.is_err(),
    "{name} index-2131 prepopulation-tail corruption must be rejected"
  );
  assert_eq!(
    counted.deallocs, 0,
    "{name} index-2131 corruption must be rejected before first victim deallocation"
  );
  free_table(&mut arena, table);
  assert_eq!(arena.stats().expect("stats").region_live_allocs(), 0);
}

fn run_verify() {
  let mut table = Vec::with_capacity(W2_TABLE_LEN);

  verify_slab_variant::<IntrusiveFreelist>("LocalSlab[Freelist]", &mut table);
  verify_slab_variant::<BitmapTracker>("LocalSlab[Bitmap]", &mut table);
  verify_hybrid_variant::<IntrusiveFreelist>("LocalHybrid[Freelist]", &mut table);
  verify_hybrid_variant::<BitmapTracker>("LocalHybrid[Bitmap]", &mut table);
  verify_full_hybrid(&mut table);

  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  {
    let mut mi = MimallocTarget;
    let (cks, _) =
      run_w2_iter_timed(&mut mi, &mut table, W2_TABLE_LEN, W2_STEPS, false).expect("mimalloc3 W2");
    assert_eq!(cks, W2_REF_CHECKSUM, "mimalloc3 W2 checksum mismatch");
  }

  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  {
    let mut je = JemallocTarget;
    let (cks, _) =
      run_w2_iter_timed(&mut je, &mut table, W2_TABLE_LEN, W2_STEPS, false).expect("jemalloc W2");
    assert_eq!(cks, W2_REF_CHECKSUM, "jemalloc W2 checksum mismatch");
  }

  let mut rlsf_backing = vec![MaybeUninit::<u8>::uninit(); W2_POOL_BYTES];
  {
    let mut pool = RlsfPool::new();
    pool.insert_free_block(&mut rlsf_backing);
    let mut target = RlsfTarget(pool);
    let (cks, _) =
      run_w2_iter_timed(&mut target, &mut table, W2_TABLE_LEN, W2_STEPS, false).expect("rlsf W2");
    assert_eq!(cks, W2_REF_CHECKSUM, "rlsf W2 checksum mismatch");
  }
  drop(rlsf_backing);

  let mut sys = SystemTarget;
  let (cks, _) =
    run_w2_iter_timed(&mut sys, &mut table, W2_TABLE_LEN, W2_STEPS, false).expect("system W2");
  assert_eq!(cks, W2_REF_CHECKSUM, "system W2 checksum mismatch");

  println!(
    "w2_churn --verify: PASS (checksum={W2_REF_CHECKSUM:#018X}, index-2131 negative control rejected with 0 victim deallocs)"
  );
}

fn time_iter<T: W2Target>(target: &mut T, trace: Trace, table: &mut Vec<W2Entry>) -> u128 {
  match trace {
    Trace::Whole => {
      let (cks, dt_ns) =
        run_w2_iter_timed(target, table, W2_TABLE_LEN, W2_STEPS, false).expect("W2 timed iter");
      assert_eq!(black_box(cks), W2_REF_CHECKSUM);
      dt_ns
    }
    Trace::Evicting => run_w2_evicting(target, W2_TABLE_LEN, W2_STEPS),
  }
}

fn time_half_block<T: W2Target>(
  target: &mut T,
  trace: Trace,
  table: &mut Vec<W2Entry>,
  samples: usize,
) -> Vec<f64> {
  (0..samples)
    .map(|_| time_iter(target, trace, table) as f64 / W2_OPS_PER_ITER)
    .collect()
}

fn run_abba_target<A: W2Target>(
  rarena: &mut A,
  trace: Trace,
  check_clean: impl FnOnce(&mut A),
  contender: &str,
  max_blocks: usize,
  samples: usize,
) {
  let mut table = Vec::with_capacity(W2_TABLE_LEN);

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
  let mut rlsf_backing = match (contender, trace) {
    ("rlsf", Trace::Whole) => vec![MaybeUninit::<u8>::uninit(); W2_POOL_BYTES],
    ("rlsf", Trace::Evicting) => vec![MaybeUninit::<u8>::uninit(); W2_FULL_BYTES],
    (_, Trace::Whole) => Vec::new(),
    (_, Trace::Evicting) => panic!("{contender} never refuses"),
  };
  let mut rlsf_target = if contender == "rlsf" {
    let mut pool = RlsfPool::new();
    pool.insert_free_block(&mut rlsf_backing);
    Some(RlsfTarget(pool))
  } else {
    None
  };

  for _ in 0..3 {
    time_iter(rarena, trace, &mut table);
    match contender {
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => time_iter(&mut mimalloc, trace, &mut table),
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => time_iter(&mut jemalloc, trace, &mut table),
      "rlsf" => time_iter(rlsf_target.as_mut().unwrap(), trace, &mut table),
      "system" => time_iter(&mut system, trace, &mut table),
      other => panic!("unsupported contender: {other}"),
    };
  }

  let mut json = String::new();
  json.push_str(&format!(
    "{{\"checksum\":\"{W2_REF_CHECKSUM:#018X}\",\"blocks\":["
  ));

  for blk in 0..max_blocks {
    if blk > 0 {
      json.push(',');
    }
    let a1 = time_half_block(rarena, trace, &mut table, samples);
    let (b1, b2) = match contender {
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => (
        time_half_block(&mut mimalloc, trace, &mut table, samples),
        time_half_block(&mut mimalloc, trace, &mut table, samples),
      ),
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => (
        time_half_block(&mut jemalloc, trace, &mut table, samples),
        time_half_block(&mut jemalloc, trace, &mut table, samples),
      ),
      "rlsf" => {
        let r = rlsf_target.as_mut().unwrap();
        (
          time_half_block(r, trace, &mut table, samples),
          time_half_block(r, trace, &mut table, samples),
        )
      }
      "system" => (
        time_half_block(&mut system, trace, &mut table, samples),
        time_half_block(&mut system, trace, &mut table, samples),
      ),
      other => panic!("unsupported contender: {other}"),
    };
    let a2 = time_half_block(rarena, trace, &mut table, samples);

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

fn run_abba_for_tracker<T: FreeTracker>(contender: &str, max_blocks: usize, samples: usize) {
  let mut rarena =
    LocalSlabArena::<DefaultSlabClasses, T, 16, 13, ReturnError, NoMetrics>::try_new(
      make_rarena_opts(),
    )
    .expect("rarena slab init");
  run_abba_target(
    &mut rarena,
    Trace::Whole,
    |a| {
      let st = a.stats().expect("stats");
      assert_eq!(st.region_live_allocs(), 0);
      assert_eq!(st.fallback_live_allocs(), 0);
      let diag = a.take_diagnostics().expect("diag");
      assert_eq!(diag.oom_events(), 0);
      assert_eq!(diag.fallback_events(), 0);
    },
    contender,
    max_blocks,
    samples,
  );
}

fn run_abba_for_hybrid<T: FreeTracker>(contender: &str, max_blocks: usize, samples: usize) {
  let mut rarena = LocalHybridArena::<
    DefaultSlabClasses,
    T,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    NoMetrics,
  >::try_new(make_hybrid_opts())
  .expect("rarena hybrid init");
  run_abba_target(
    &mut rarena,
    Trace::Whole,
    |a| {
      let st = a.stats().expect("stats");
      assert_eq!(st.region_live_allocs(), 0);
      assert_eq!(st.fallback_live_allocs(), 0);
      let diag = a.take_diagnostics().expect("diag");
      assert_eq!(diag.oom_events(), 0);
      assert_eq!(diag.fallback_events(), 0);
    },
    contender,
    max_blocks,
    samples,
  );
}

fn run_abba_for_full_hybrid<O: OomPolicy>(
  trace: Trace,
  contender: &str,
  max_blocks: usize,
  samples: usize,
) {
  run_abba_target(
    &mut make_full_hybrid::<O>(),
    trace,
    |arena| {
      check_full_hybrid(arena);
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
pub fn rarena_w2_freelist_hot_nometrics(
  arena: &mut LocalSlabArena<
    '_,
    DefaultSlabClasses,
    IntrusiveFreelist,
    16,
    13,
    ReturnError,
    NoMetrics,
  >,
  table: &mut Vec<W2Entry>,
) -> u64 {
  run_w2_iter_timed(arena, table, 512, 2_048, false)
    .expect("callgrind nometrics W2 freelist")
    .0
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w2_freelist_hot_detailed(
  arena: &mut LocalSlabArena<
    '_,
    DefaultSlabClasses,
    IntrusiveFreelist,
    16,
    13,
    ReturnError,
    DetailedMetrics,
  >,
  table: &mut Vec<W2Entry>,
) -> u64 {
  run_w2_iter_timed(arena, table, 512, 2_048, false)
    .expect("callgrind detailed W2 freelist")
    .0
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w2_bitmap_hot_nometrics(
  arena: &mut LocalSlabArena<'_, DefaultSlabClasses, BitmapTracker, 16, 13, ReturnError, NoMetrics>,
  table: &mut Vec<W2Entry>,
) -> u64 {
  run_w2_iter_timed(arena, table, 512, 2_048, false)
    .expect("callgrind nometrics W2 bitmap")
    .0
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w2_bitmap_hot_detailed(
  arena: &mut LocalSlabArena<
    '_,
    DefaultSlabClasses,
    BitmapTracker,
    16,
    13,
    ReturnError,
    DetailedMetrics,
  >,
  table: &mut Vec<W2Entry>,
) -> u64 {
  run_w2_iter_timed(arena, table, 512, 2_048, false)
    .expect("callgrind detailed W2 bitmap")
    .0
}

fn run_callgrind_freelist(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 16 * 1024 * 1024 + 65536];
  let mut table = Vec::with_capacity(512);
  if detailed {
    let mut arena = LocalSlabArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      16,
      13,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(&mut storage, Options::new())
    .expect("arena");
    let cks = black_box(rarena_w2_freelist_hot_detailed(&mut arena, &mut table));
    assert_ne!(cks, 0);
    println!(
      "counted {} allocations",
      arena.stats().unwrap().metrics().unwrap().alloc_count()
    );
  } else {
    let mut arena = LocalSlabArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      16,
      13,
      ReturnError,
      NoMetrics,
    >::try_from_slice(&mut storage, Options::new())
    .expect("arena");
    let cks = black_box(rarena_w2_freelist_hot_nometrics(&mut arena, &mut table));
    assert_ne!(cks, 0);
  }
}

fn run_callgrind_bitmap(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 16 * 1024 * 1024 + 65536];
  let mut table = Vec::with_capacity(512);
  if detailed {
    let mut arena = LocalSlabArena::<
      DefaultSlabClasses,
      BitmapTracker,
      16,
      13,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(&mut storage, Options::new())
    .expect("arena");
    let cks = black_box(rarena_w2_bitmap_hot_detailed(&mut arena, &mut table));
    assert_ne!(cks, 0);
    println!(
      "counted {} allocations",
      arena.stats().unwrap().metrics().unwrap().alloc_count()
    );
  } else {
    let mut arena = LocalSlabArena::<
      DefaultSlabClasses,
      BitmapTracker,
      16,
      13,
      ReturnError,
      NoMetrics,
    >::try_from_slice(&mut storage, Options::new())
    .expect("arena");
    let cks = black_box(rarena_w2_bitmap_hot_nometrics(&mut arena, &mut table));
    assert_ne!(cks, 0);
  }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w2_hybrid_hot_nometrics(
  arena: &mut LocalHybridArena<
    '_,
    DefaultSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    NoMetrics,
  >,
  table: &mut Vec<W2Entry>,
) -> u64 {
  run_w2_iter_timed(arena, table, 512, 2_048, false)
    .expect("callgrind nometrics W2 hybrid")
    .0
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w2_hybrid_hot_detailed(
  arena: &mut LocalHybridArena<
    '_,
    DefaultSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    DetailedMetrics,
  >,
  table: &mut Vec<W2Entry>,
) -> u64 {
  run_w2_iter_timed(arena, table, 512, 2_048, false)
    .expect("callgrind detailed W2 hybrid")
    .0
}

fn run_callgrind_hybrid(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 16 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(512 * 1024));
  let mut table = Vec::with_capacity(512);
  if detailed {
    let mut arena = LocalHybridArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      16,
      13,
      true,
      true,
      ReturnError,
      DetailedMetrics,
    >::try_from_slice(&mut storage, opts)
    .expect("hybrid arena");
    let cks = black_box(rarena_w2_hybrid_hot_detailed(&mut arena, &mut table));
    assert_ne!(cks, 0);
    println!(
      "counted {} allocations",
      arena.stats().unwrap().metrics().unwrap().alloc_count()
    );
  } else {
    let mut arena = LocalHybridArena::<
      DefaultSlabClasses,
      IntrusiveFreelist,
      DefaultTlsfProfile,
      16,
      13,
      true,
      true,
      ReturnError,
      NoMetrics,
    >::try_from_slice(&mut storage, opts)
    .expect("hybrid arena");
    let cks = black_box(rarena_w2_hybrid_hot_nometrics(&mut arena, &mut table));
    assert_ne!(cks, 0);
  }
}

fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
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
      "freelist" => run_abba_for_tracker::<IntrusiveFreelist>(&contender, max_blocks, samples),
      "bitmap" => run_abba_for_tracker::<BitmapTracker>(&contender, max_blocks, samples),
      "hybrid" => run_abba_for_hybrid::<IntrusiveFreelist>(&contender, max_blocks, samples),
      "hybrid-bitmap" => run_abba_for_hybrid::<BitmapTracker>(&contender, max_blocks, samples),
      "hybrid-full-fallback" => {
        run_abba_for_full_hybrid::<FallbackGlobal>(Trace::Whole, &contender, max_blocks, samples);
      }
      "hybrid-full-evicting" => {
        run_abba_for_full_hybrid::<ReturnError>(Trace::Evicting, &contender, max_blocks, samples);
      }
      other => panic!("unsupported variant: {other}"),
    }
    return;
  }
  run_verify();
}
