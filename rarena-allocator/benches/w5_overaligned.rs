use core::{
  alloc::{AllocError, Allocator, GlobalAlloc, Layout},
  hint::black_box,
  mem::MaybeUninit,
  ptr::{self, NonNull},
};
use std::{alloc::Global, time::Instant};

use rarena_allocator::mem::{
  BackingKind, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics, EpochOptions,
  IntrusiveFreelist, LocalHybridArena, LocalTlsfArena, MemoryOptions, MetricsPolicy, NoMetrics,
  Options, ReturnError, TlsfOptions,
};

const W5_SEED: u64 = 0x5241_5245_4E41_0005;
const W5_ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;
const W5_REF_CHECKSUM: u64 = 0x3010_1FF0_38C7_73B8;
const W5_POOL_BYTES: usize = 16 * 1024 * 1024;
const W5_OPS_PER_ITER: usize = 4_096;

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

trait W5Target {
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError>;
  /// # Safety
  /// `ptr` is live with `old` and `new.size() >= old.size()`.
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError>;
  /// # Safety
  /// `ptr` is live with `old` and `new.size() <= old.size()`.
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError>;
  /// # Safety
  /// `ptr` is live with `layout`.
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout);
}

impl<M: MetricsPolicy> W5Target for LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, M> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged to LocalTlsfArena::grow.
    unsafe { Allocator::grow(self, ptr, old, new) }.map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged to LocalTlsfArena::shrink.
    unsafe { Allocator::shrink(self, ptr, old, new) }.map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to LocalTlsfArena::deallocate.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

impl<M: MetricsPolicy> W5Target
  for LocalHybridArena<
    '_,
    DefaultSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    M,
  >
{
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged to LocalHybridArena::grow.
    unsafe { Allocator::grow(self, ptr, old, new) }.map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged to LocalHybridArena::shrink.
    unsafe { Allocator::shrink(self, ptr, old, new) }.map(NonNull::cast)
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
impl MimallocTarget {
  #[inline(always)]
  unsafe fn realign(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    if old.align() == new.align() {
      // SAFETY: alignments match and ptr is live in MiMalloc.
      let next = unsafe { mimalloc::MiMalloc.realloc(ptr.as_ptr(), old, new.size()) };
      return NonNull::new(next).ok_or(AllocError);
    }
    let dst = self.alloc(new)?;
    // SAFETY: ptr and dst are disjoint live blocks covering old.size() and new.size().
    unsafe {
      ptr::copy_nonoverlapping(ptr.as_ptr(), dst.as_ptr(), old.size().min(new.size()));
      self.dealloc(ptr, old);
    }
    Ok(dst)
  }
}

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
impl W5Target for MimallocTarget {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: layout has nonzero size and power-of-two alignment.
    let ptr = unsafe { mimalloc::MiMalloc.alloc(layout) };
    NonNull::new(ptr).ok_or(AllocError)
  }

  #[inline(always)]
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: ptr is live with old and new.size() >= old.size().
    unsafe { self.realign(ptr, old, new) }
  }

  #[inline(always)]
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: ptr is live with old and new.size() <= old.size().
    unsafe { self.realign(ptr, old, new) }
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: ptr was allocated from MiMalloc with layout.
    unsafe { mimalloc::MiMalloc.dealloc(ptr.as_ptr(), layout) };
  }
}

struct RlsfTarget<'a>(RlsfPool<'a>);

impl RlsfTarget<'_> {
  #[inline(always)]
  unsafe fn realign(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // rlsf::Tlsf::reallocate requires old.align() == new.align(). When alignment changes,
    // allocate a fresh block, copy the preserved prefix, and release the previous block.
    if old.align() == new.align() {
      // SAFETY: alignments match and ptr is live in this rlsf pool.
      return unsafe { self.0.reallocate(ptr, new) }.ok_or(AllocError);
    }
    let dst = self.0.allocate(new).ok_or(AllocError)?;
    // SAFETY: ptr and dst are disjoint live blocks covering old.size() and new.size().
    unsafe {
      ptr::copy_nonoverlapping(ptr.as_ptr(), dst.as_ptr(), old.size().min(new.size()));
      self.0.deallocate(ptr, old.align());
    }
    Ok(dst)
  }
}

impl W5Target for RlsfTarget<'_> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    self.0.allocate(layout).ok_or(AllocError)
  }

  #[inline(always)]
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: ptr is live with old and new.size() >= old.size().
    unsafe { self.realign(ptr, old, new) }
  }

  #[inline(always)]
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: ptr is live with old and new.size() <= old.size().
    unsafe { self.realign(ptr, old, new) }
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: ptr is live in this rlsf pool with layout.align().
    unsafe { self.0.deallocate(ptr, layout.align()) };
  }
}

struct SystemTarget;

impl W5Target for SystemTarget {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Global.allocate(layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged to Global::grow.
    unsafe { Global.grow(ptr, old, new) }.map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged to Global::shrink.
    unsafe { Global.shrink(ptr, old, new) }.map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to Global::deallocate.
    unsafe { Global.deallocate(ptr, layout) };
  }
}

fn run_w5_ops<T: W5Target>(
  target: &mut T,
  ops: usize,
  corrupt_op0_after_grow: bool,
) -> Result<u64, String> {
  let mut rng = SplitMix64::new(W5_SEED);
  let mut acc = W5_ACC_INIT;
  const BASE_SIZES: [usize; 4] = [64, 256, 1024, 4096];

  for op in 0..ops {
    let base_sz = BASE_SIZES[(rng.next() % 4) as usize];
    let (a0, a1, a2) = match op % 3 {
      0 => (16usize, 64usize, 16usize),
      1 => (64, 256, 64),
      _ => (256, 4096, 64),
    };
    let grow_sz = base_sz * 4;
    let shrink_sz = base_sz / 2;

    let l0 = Layout::from_size_align(base_sz, a0).unwrap();
    let l1 = Layout::from_size_align(grow_sz, a1).unwrap();
    let l2 = Layout::from_size_align(shrink_sz, a2).unwrap();

    let tag = rng.next();
    let p0 = target
      .alloc(l0)
      .map_err(|_| format!("W5 alloc failed at op {op} ({base_sz}, {a0})"))?;
    if !p0.addr().get().is_multiple_of(a0) {
      // SAFETY: p0 is live with l0.
      unsafe { target.dealloc(p0, l0) };
      return Err(format!("W5 alloc misaligned at op {op} (need {a0})"));
    }
    // SAFETY: p0 has base_sz >= 64 bytes aligned to a0 >= 16.
    unsafe {
      write_u64(p0, 0, tag);
      write_u64(p0, base_sz - 8, tag ^ 0x55);
    }

    // SAFETY: p0 is live with exact fitting layout l0 and l1.size() >= l0.size().
    let p1 = unsafe { target.grow(p0, l0, l1) }.map_err(|_| {
      // SAFETY: failed grow keeps p0 live with l0.
      unsafe { target.dealloc(p0, l0) };
      format!("W5 grow failed at op {op} ({grow_sz}, {a1})")
    })?;
    if !p1.addr().get().is_multiple_of(a1) {
      // SAFETY: p1 is live with l1.
      unsafe { target.dealloc(p1, l1) };
      return Err(format!("W5 grow misaligned at op {op} (need {a1})"));
    }
    if corrupt_op0_after_grow && op == 0 {
      // SAFETY: [0..8) is initialized and writable.
      unsafe { write_u64(p1, 0, tag ^ 1) };
    }
    // SAFETY: grow preserves 0..base_sz and provides 0..grow_sz aligned to a1 >= 64.
    let (h0, e0) = unsafe { (read_u64(p1, 0), read_u64(p1, base_sz - 8)) };
    if h0 != tag || e0 != (tag ^ 0x55) {
      // SAFETY: p1 is live with l1.
      unsafe { target.dealloc(p1, l1) };
      return Err(format!("W5 grow corrupted preserved endpoints at op {op}"));
    }
    // SAFETY: [grow_sz - 8..grow_sz) is within l1.
    unsafe {
      write_u64(p1, grow_sz - 8, tag ^ 0xAA);
    }
    // SAFETY: both endpoints were just verified/written.
    let (vh, vt) = unsafe { (read_u64(p1, 0), read_u64(p1, grow_sz - 8)) };
    if vh != tag || vt != (tag ^ 0xAA) {
      // SAFETY: p1 is live with l1.
      unsafe { target.dealloc(p1, l1) };
      return Err(format!("W5 grow endpoint check failed at op {op}"));
    }
    acc = fold(acc, vh);
    acc = fold(acc, vt);

    // SAFETY: p1 is live with l1 and l2.size() <= l1.size().
    let p2 = unsafe { target.shrink(p1, l1, l2) }.map_err(|_| {
      // SAFETY: failed shrink keeps p1 live with l1.
      unsafe { target.dealloc(p1, l1) };
      format!("W5 shrink failed at op {op} ({shrink_sz}, {a2})")
    })?;
    if !p2.addr().get().is_multiple_of(a2) {
      // SAFETY: p2 is live with l2.
      unsafe { target.dealloc(p2, l2) };
      return Err(format!("W5 shrink misaligned at op {op} (need {a2})"));
    }
    // SAFETY: shrink preserves 0..shrink_sz >= 32.
    let h2 = unsafe { read_u64(p2, 0) };
    if h2 != tag {
      // SAFETY: p2 is live with l2.
      unsafe { target.dealloc(p2, l2) };
      return Err(format!("W5 shrink corrupted head at op {op}"));
    }
    // SAFETY: p2 is live with l2.
    unsafe { target.dealloc(p2, l2) };
  }

  Ok(acc)
}

fn make_rarena_opts() -> Options {
  Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(W5_POOL_BYTES),
  )
}

fn make_hybrid_opts() -> Options {
  Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(W5_POOL_BYTES),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(1024 * 1024))
}

fn run_verify() {
  let mut rarena =
    LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(make_rarena_opts())
      .expect("rarena TLSF init");
  let cks_rarena = run_w5_ops(&mut rarena, W5_OPS_PER_ITER, false).expect("rarena W5 run");
  assert_eq!(cks_rarena, W5_REF_CHECKSUM, "rarena W5 checksum mismatch");
  let st = rarena.stats().expect("stats");
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(st.fallback_live_allocs(), 0);
  let diag = rarena.take_diagnostics().expect("diag");
  assert_eq!(diag.oom_events(), 0);
  assert_eq!(diag.fallback_events(), 0);

  let mut hybrid = LocalHybridArena::<
    DefaultSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    NoMetrics,
  >::try_new(make_hybrid_opts())
  .expect("rarena hybrid init");
  let cks_hybrid = run_w5_ops(&mut hybrid, W5_OPS_PER_ITER, false).expect("rarena hybrid W5 run");
  assert_eq!(
    cks_hybrid, W5_REF_CHECKSUM,
    "rarena hybrid W5 checksum mismatch"
  );
  let h_st = hybrid.stats().expect("hybrid stats");
  assert_eq!(h_st.region_live_allocs(), 0);
  assert_eq!(h_st.fallback_live_allocs(), 0);
  let h_diag = hybrid.take_diagnostics().expect("hybrid diag");
  assert_eq!(h_diag.oom_events(), 0);
  assert_eq!(h_diag.fallback_events(), 0);

  let neg_hybrid = run_w5_ops(&mut hybrid, 1, true);
  assert!(
    neg_hybrid.is_err(),
    "corrupted hybrid W5 trace MUST be rejected before deallocation"
  );
  assert_eq!(
    hybrid
      .stats()
      .expect("hybrid stats after neg")
      .region_live_allocs(),
    0
  );

  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  {
    let mut mi = MimallocTarget;
    let cks_mi = run_w5_ops(&mut mi, W5_OPS_PER_ITER, false).expect("mimalloc3 W5 run");
    assert_eq!(cks_mi, W5_REF_CHECKSUM, "mimalloc3 W5 checksum mismatch");
  }

  let mut rlsf_backing = vec![MaybeUninit::<u8>::uninit(); W5_POOL_BYTES];
  {
    let mut rlsf_pool = RlsfPool::new();
    rlsf_pool.insert_free_block(&mut rlsf_backing);
    let mut rlsf_target = RlsfTarget(rlsf_pool);
    let cks_rlsf = run_w5_ops(&mut rlsf_target, W5_OPS_PER_ITER, false).expect("rlsf W5 run");
    assert_eq!(cks_rlsf, W5_REF_CHECKSUM, "rlsf W5 checksum mismatch");
  }
  drop(rlsf_backing);

  let mut system = SystemTarget;
  let cks_sys = run_w5_ops(&mut system, W5_OPS_PER_ITER, false).expect("system W5 run");
  assert_eq!(cks_sys, W5_REF_CHECKSUM, "system W5 checksum mismatch");

  // Corrupted-trace negative control: must reject before deallocation and leak 0 allocations.
  let neg = run_w5_ops(&mut rarena, 1, true);
  assert!(
    neg.is_err(),
    "corrupted W5 trace MUST be rejected before deallocation"
  );
  assert_eq!(
    rarena
      .stats()
      .expect("stats after neg")
      .region_live_allocs(),
    0
  );

  println!("w5_overaligned --verify: PASS (checksum={W5_REF_CHECKSUM:#018X})");
}

fn time_half_block<T: W5Target>(target: &mut T, samples: usize) -> Vec<f64> {
  let mut out = Vec::with_capacity(samples);
  for _ in 0..samples {
    let t0 = Instant::now();
    let cks = run_w5_ops(target, W5_OPS_PER_ITER, false).expect("W5 timed iter");
    let dt = t0.elapsed();
    let cks = black_box(cks);
    assert_eq!(cks, W5_REF_CHECKSUM);
    out.push(dt.as_nanos() as f64 / W5_OPS_PER_ITER as f64);
  }
  out
}

fn run_abba_target<A: W5Target>(
  rarena: &mut A,
  check_clean: impl FnOnce(&mut A),
  contender: &str,
  max_blocks: usize,
  samples: usize,
) {
  let mut system = SystemTarget;
  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  let mut mimalloc = MimallocTarget;
  let mut rlsf_backing = if contender == "rlsf" {
    vec![MaybeUninit::<u8>::uninit(); W5_POOL_BYTES]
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
      run_w5_ops(rarena, W5_OPS_PER_ITER, false).unwrap(),
      W5_REF_CHECKSUM
    );
    match contender {
      "rlsf" => {
        let r = rlsf_target.as_mut().unwrap();
        assert_eq!(
          run_w5_ops(r, W5_OPS_PER_ITER, false).unwrap(),
          W5_REF_CHECKSUM
        );
      }
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => {
        assert_eq!(
          run_w5_ops(&mut mimalloc, W5_OPS_PER_ITER, false).unwrap(),
          W5_REF_CHECKSUM
        );
      }
      "system" => {
        assert_eq!(
          run_w5_ops(&mut system, W5_OPS_PER_ITER, false).unwrap(),
          W5_REF_CHECKSUM
        );
      }
      other => panic!("unsupported contender: {other}"),
    }
  }

  let mut json = String::new();
  json.push_str(&format!(
    "{{\"checksum\":\"{W5_REF_CHECKSUM:#018X}\",\"blocks\":["
  ));

  for blk in 0..max_blocks {
    if blk > 0 {
      json.push(',');
    }
    let a1 = time_half_block(rarena, samples);
    let (b1, b2) = match contender {
      "rlsf" => {
        let r = rlsf_target.as_mut().unwrap();
        (time_half_block(r, samples), time_half_block(r, samples))
      }
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => (
        time_half_block(&mut mimalloc, samples),
        time_half_block(&mut mimalloc, samples),
      ),
      "system" => (
        time_half_block(&mut system, samples),
        time_half_block(&mut system, samples),
      ),
      other => panic!("unsupported contender: {other}"),
    };
    let a2 = time_half_block(rarena, samples);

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

fn run_abba_json(variant: &str, contender: &str, max_blocks: usize, samples: usize) {
  match variant {
    "tlsf" => {
      let mut rarena =
        LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(make_rarena_opts())
          .expect("rarena TLSF init");
      run_abba_target(
        &mut rarena,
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
    "hybrid" => {
      let mut rarena = LocalHybridArena::<
        DefaultSlabClasses,
        IntrusiveFreelist,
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
    other => panic!("unsupported variant: {other}"),
  }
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
pub fn rarena_w5_hot_nometrics(
  arena: &mut LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, NoMetrics>,
) -> u64 {
  run_w5_ops(arena, 1_024, false).expect("callgrind nometrics W5")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w5_hot_detailed(
  arena: &mut LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, DetailedMetrics>,
) -> u64 {
  run_w5_ops(arena, 1_024, false).expect("callgrind detailed W5")
}

fn run_callgrind_nometrics() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 1024 * 1024];
  let mut arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
    &mut storage,
    Options::new(),
  )
  .expect("arena");
  let cks = black_box(rarena_w5_hot_nometrics(&mut arena));
  assert_ne!(cks, 0);
}

fn run_callgrind_detailed() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 1024 * 1024];
  let mut arena =
    LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_from_slice(
      &mut storage,
      Options::new(),
    )
    .expect("arena");
  let cks = black_box(rarena_w5_hot_detailed(&mut arena));
  assert_ne!(cks, 0);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w5_hybrid_hot_nometrics(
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
) -> u64 {
  run_w5_ops(arena, 1_024, false).expect("callgrind nometrics W5 hybrid")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w5_hybrid_hot_detailed(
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
) -> u64 {
  run_w5_ops(arena, 1_024, false).expect("callgrind detailed W5 hybrid")
}

fn run_callgrind_hybrid(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(512 * 1024));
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
    let cks = black_box(rarena_w5_hybrid_hot_detailed(&mut arena));
    assert_ne!(cks, 0);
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
    let cks = black_box(rarena_w5_hybrid_hot_nometrics(&mut arena));
    assert_ne!(cks, 0);
  }
}

// SPIKE, never merged: the same trace over the composite, named through today's aliases.
use rarena_allocator::mem::spike::bridge;

impl<M: MetricsPolicy> W5Target for bridge::LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, M> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }
  #[inline(always)]
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::grow(self, ptr, old, new) }.map(NonNull::cast)
  }
  #[inline(always)]
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::shrink(self, ptr, old, new) }.map(NonNull::cast)
  }
  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

impl<M: MetricsPolicy> W5Target
  for bridge::LocalHybridArena<
    '_,
    DefaultSlabClasses,
    IntrusiveFreelist,
    DefaultTlsfProfile,
    16,
    13,
    true,
    true,
    ReturnError,
    M,
  >
{
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }
  #[inline(always)]
  unsafe fn grow(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::grow(self, ptr, old, new) }.map(NonNull::cast)
  }
  #[inline(always)]
  unsafe fn shrink(
    &mut self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<u8>, AllocError> {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::shrink(self, ptr, old, new) }.map(NonNull::cast)
  }
  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn spike_w5_tlsf(
  arena: &mut bridge::LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, NoMetrics>,
) -> u64 {
  run_w5_ops(arena, 1_024, false).expect("spike W5")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn spike_w5_hybrid(
  arena: &mut bridge::LocalHybridArena<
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
) -> u64 {
  run_w5_ops(arena, 1_024, false).expect("spike W5")
}

fn spike_tlsf() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 1024 * 1024];
  let opts = Options::new();

  let mut arena =
    bridge::LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
      &mut storage,
      opts,
    )
    .expect("arena");
  let cks = black_box(spike_w5_tlsf(&mut arena));
  assert_ne!(cks, 0);
  println!("size {}", core::mem::size_of_val(&arena));
}

fn spike_hybrid() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(512 * 1024));

  let mut arena = bridge::LocalHybridArena::<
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
  .expect("arena");
  let cks = black_box(spike_w5_hybrid(&mut arena));
  assert_ne!(cks, 0);
  println!("size {}", core::mem::size_of_val(&arena));
}
fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if args.iter().any(|a| a == "--spike-tlsf") {
    spike_tlsf();
    return;
  }
  if args.iter().any(|a| a == "--spike-hybrid") {
    spike_hybrid();
    return;
  }
  if args.iter().any(|a| a == "--callgrind-nometrics") {
    run_callgrind_nometrics();
    return;
  }
  if args.iter().any(|a| a == "--callgrind-detailed") {
    run_callgrind_detailed();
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
    let mut contender = String::from("rlsf");
    let mut variant = String::from("tlsf");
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
    run_abba_json(&variant, &contender, max_blocks, samples);
    return;
  }
  run_verify();
}
