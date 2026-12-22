use core::{
  alloc::{AllocError, Allocator, GlobalAlloc, Layout},
  hint::black_box,
  mem::{MaybeUninit, size_of},
  ptr::NonNull,
};
use std::{alloc::Global, time::Instant};

use rarena_allocator::mem::{
  BackingKind, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics, EpochOptions,
  IntrusiveFreelist, LocalHybridArena, LocalTlsfArena, MemoryOptions, MetricsPolicy,
  MetricsSnapshot, NoMetrics, Options, ReturnError, TlsfOptions,
};

const W4_SEED: u64 = 0x5241_5245_4E41_0004;
const W4_ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;
const W4_REF_CHECKSUM: u64 = 0x72BF_3EF8_90CE_9E4F;
const W4_POOL_BYTES: usize = 256 * 1024 * 1024;
const W4_CYCLES: u64 = 20;
const W4_SMALL_PER_CYCLE: usize = 2_048;
const W4_SNAP_BYTES: usize = 64 * 1024 * 1024;
const W4_SNAP_ALIGN: usize = 64;
const W4_SNAP_PAGES: u64 = 16_384;
const W4_OPS_PER_ITER: f64 = (W4_CYCLES as usize * (W4_SMALL_PER_CYCLE + 1)) as f64;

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

pub struct SmallEntry {
  ptr: NonNull<u8>,
  layout: Layout,
  tag: u64,
}

trait W4Target {
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError>;
  /// # Safety
  /// `ptr` must be a live block allocated from `self` with `layout`.
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout);
}

impl<M: MetricsPolicy> W4Target for LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, M> {
  #[inline(always)]
  fn alloc(&mut self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
    Allocator::allocate(self, layout).map(NonNull::cast)
  }

  #[inline(always)]
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to LocalTlsfArena::deallocate.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

impl<M: MetricsPolicy> W4Target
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
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to LocalHybridArena::deallocate.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
struct MimallocTarget;

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
impl W4Target for MimallocTarget {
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
impl W4Target for JemallocTarget {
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

impl W4Target for RlsfTarget<'_> {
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

impl W4Target for SystemTarget {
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

fn free_remaining<T: W4Target>(target: &mut T, live: &mut Vec<SmallEntry>) {
  for entry in live.drain(..) {
    // SAFETY: every entry in live is currently allocated with its recorded layout.
    unsafe { target.dealloc(entry.ptr, entry.layout) };
  }
}

fn run_w4_cycles<T: W4Target>(
  target: &mut T,
  small_live: &mut Vec<SmallEntry>,
  cycles: u64,
  small_per_cycle: usize,
  snap_bytes: usize,
  snap_pages: u64,
  corrupt_first_small_tail: bool,
) -> Result<u64, String> {
  let mut rng = SplitMix64::new(W4_SEED);
  let mut acc = W4_ACC_INIT;
  let snap_layout = Layout::from_size_align(snap_bytes, W4_SNAP_ALIGN).unwrap();

  for cycle in 0..cycles {
    small_live.clear();

    for i in 0..small_per_cycle {
      let sz = log_uniform(rng.next(), 6);
      let layout = Layout::from_size_align(sz, 8).unwrap();
      let tag = rng.next();
      let ptr = target.alloc(layout).map_err(|_| {
        free_remaining(target, small_live);
        format!("small alloc failed at cycle {cycle} idx {i} (size={sz})")
      })?;
      // SAFETY: ptr is live with sz >= 64 bytes aligned to 8.
      unsafe {
        write_u64(ptr, 0, tag);
        let tail_val = if corrupt_first_small_tail && cycle == 0 && i == 0 {
          (tag ^ 0xFF) ^ 1
        } else {
          tag ^ 0xFF
        };
        write_u64(ptr, sz - 8, tail_val);
      }
      small_live.push(SmallEntry { ptr, layout, tag });
    }

    let snap = target.alloc(snap_layout).map_err(|_| {
      free_remaining(target, small_live);
      format!("snapshot alloc failed at cycle {cycle}")
    })?;
    if !snap.addr().get().is_multiple_of(W4_SNAP_ALIGN) {
      // SAFETY: snap is live with snap_layout.
      unsafe { target.dealloc(snap, snap_layout) };
      free_remaining(target, small_live);
      return Err(format!("snapshot misaligned at cycle {cycle}"));
    }

    for pg in 0..snap_pages {
      let snap_tag = (cycle + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ pg;
      let off = (pg as usize) * 4096;
      // SAFETY: off + 8 <= snap_bytes and snap is 64-byte aligned.
      unsafe {
        write_u64(snap, off, snap_tag);
        let got = read_u64(snap, off);
        if got != snap_tag {
          target.dealloc(snap, snap_layout);
          free_remaining(target, small_live);
          return Err(format!("snapshot corruption at cycle {cycle} page {pg}"));
        }
      }
      acc = fold(acc, snap_tag);
    }

    // SAFETY: snap is live with snap_layout.
    unsafe { target.dealloc(snap, snap_layout) };

    let mut idx = 0usize;
    while idx < small_live.len() {
      let entry = &small_live[idx];
      let sz = entry.layout.size();
      // SAFETY: both endpoints were written above and entry.ptr is live.
      let (head, tail) = unsafe { (read_u64(entry.ptr, 0), read_u64(entry.ptr, sz - 8)) };
      if head != entry.tag || tail != (entry.tag ^ 0xFF) {
        // Detect corruption BEFORE deallocating this object, then clean up all live entries.
        free_remaining(target, small_live);
        return Err(format!(
          "small object corruption detected before deallocation at cycle {cycle} idx {idx}"
        ));
      }
      acc = fold(acc, tail);
      idx += 1;
    }
    for entry in small_live.drain(..) {
      // SAFETY: entry.ptr is live with entry.layout.
      unsafe { target.dealloc(entry.ptr, entry.layout) };
    }
  }

  Ok(acc)
}

fn make_rarena_opts() -> Options {
  Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AnonymousMmap)
      .with_virtual_capacity(W4_POOL_BYTES),
  )
}

fn run_verify() {
  let mut small_live = Vec::with_capacity(W4_SMALL_PER_CYCLE);

  let mut rarena =
    LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_new(make_rarena_opts())
      .expect("rarena TLSF init");
  let cks_rarena = run_w4_cycles(
    &mut rarena,
    &mut small_live,
    W4_CYCLES,
    W4_SMALL_PER_CYCLE,
    W4_SNAP_BYTES,
    W4_SNAP_PAGES,
    false,
  )
  .expect("rarena W4 run");
  assert_eq!(cks_rarena, W4_REF_CHECKSUM, "rarena W4 checksum mismatch");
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
  >::try_new(make_rarena_opts())
  .expect("rarena hybrid init");
  let cks_hybrid = run_w4_cycles(
    &mut hybrid,
    &mut small_live,
    W4_CYCLES,
    W4_SMALL_PER_CYCLE,
    W4_SNAP_BYTES,
    W4_SNAP_PAGES,
    false,
  )
  .expect("rarena hybrid W4 run");
  assert_eq!(
    cks_hybrid, W4_REF_CHECKSUM,
    "rarena hybrid W4 checksum mismatch"
  );
  let h_st = hybrid.stats().expect("hybrid stats");
  assert_eq!(h_st.region_live_allocs(), 0);
  assert_eq!(h_st.fallback_live_allocs(), 0);
  let h_diag = hybrid.take_diagnostics().expect("hybrid diag");
  assert_eq!(h_diag.oom_events(), 0);
  assert_eq!(h_diag.fallback_events(), 0);

  let neg_hybrid = run_w4_cycles(
    &mut hybrid,
    &mut small_live,
    1,
    W4_SMALL_PER_CYCLE,
    W4_SNAP_BYTES,
    W4_SNAP_PAGES,
    true,
  );
  assert!(
    neg_hybrid.is_err(),
    "corrupted hybrid W4 trace MUST be rejected before deallocation"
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
    let cks_mi = run_w4_cycles(
      &mut mi,
      &mut small_live,
      W4_CYCLES,
      W4_SMALL_PER_CYCLE,
      W4_SNAP_BYTES,
      W4_SNAP_PAGES,
      false,
    )
    .expect("mimalloc3 W4 run");
    assert_eq!(cks_mi, W4_REF_CHECKSUM, "mimalloc3 W4 checksum mismatch");
  }

  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  {
    let mut je = JemallocTarget;
    let cks_je = run_w4_cycles(
      &mut je,
      &mut small_live,
      W4_CYCLES,
      W4_SMALL_PER_CYCLE,
      W4_SNAP_BYTES,
      W4_SNAP_PAGES,
      false,
    )
    .expect("jemalloc W4 run");
    assert_eq!(cks_je, W4_REF_CHECKSUM, "jemalloc W4 checksum mismatch");
  }

  let mut rlsf_backing = vec![MaybeUninit::<u8>::uninit(); W4_POOL_BYTES];
  {
    let mut rlsf_pool = RlsfPool::new();
    rlsf_pool.insert_free_block(&mut rlsf_backing);
    let mut rlsf_target = RlsfTarget(rlsf_pool);
    let cks_rlsf = run_w4_cycles(
      &mut rlsf_target,
      &mut small_live,
      W4_CYCLES,
      W4_SMALL_PER_CYCLE,
      W4_SNAP_BYTES,
      W4_SNAP_PAGES,
      false,
    )
    .expect("rlsf W4 run");
    assert_eq!(cks_rlsf, W4_REF_CHECKSUM, "rlsf W4 checksum mismatch");
  }
  drop(rlsf_backing);

  let mut system = SystemTarget;
  let cks_sys = run_w4_cycles(
    &mut system,
    &mut small_live,
    W4_CYCLES,
    W4_SMALL_PER_CYCLE,
    W4_SNAP_BYTES,
    W4_SNAP_PAGES,
    false,
  )
  .expect("system W4 run");
  assert_eq!(cks_sys, W4_REF_CHECKSUM, "system W4 checksum mismatch");

  // Corrupted-trace negative control: must reject before deallocation and leak 0 allocations.
  let neg = run_w4_cycles(
    &mut rarena,
    &mut small_live,
    1,
    W4_SMALL_PER_CYCLE,
    W4_SNAP_BYTES,
    W4_SNAP_PAGES,
    true,
  );
  assert!(
    neg.is_err(),
    "corrupted W4 trace MUST be rejected before deallocation"
  );
  assert_eq!(
    rarena
      .stats()
      .expect("stats after neg")
      .region_live_allocs(),
    0
  );

  // Separate op-counter harness measuring O(1) TLSF ops vs O(n) map-tag writes.
  let mut expected_tlsf_ops = None;
  for granules in [1u32, 4, 16, 64, 256] {
    let (tlsf_ops, map_writes) = rarena_allocator::mem::measure_tlsf_vs_pagemap_ops(granules);
    assert!(tlsf_ops > 0);
    assert_eq!(*expected_tlsf_ops.get_or_insert(tlsf_ops), tlsf_ops);
    assert_eq!(map_writes, 2 * granules as usize);
  }

  let sz_no = size_of::<LocalTlsfArena<'static, DefaultTlsfProfile, ReturnError, NoMetrics>>();
  let sz_det =
    size_of::<LocalTlsfArena<'static, DefaultTlsfProfile, ReturnError, DetailedMetrics>>();
  assert_eq!(
    sz_det - sz_no,
    size_of::<MetricsSnapshot>(),
    "NoMetrics must add exactly 0 bytes compared to DetailedMetrics - MetricsSnapshot"
  );

  println!(
    "w4_tlsf --verify: PASS (checksum={W4_REF_CHECKSUM:#018X}, tlsf_ops={}, size_of(NoMetrics)={sz_no}, size_of(DetailedMetrics)={sz_det})",
    expected_tlsf_ops.unwrap()
  );
}

fn time_half_block<T: W4Target>(
  target: &mut T,
  small_live: &mut Vec<SmallEntry>,
  samples: usize,
) -> Vec<f64> {
  let mut out = Vec::with_capacity(samples);
  for _ in 0..samples {
    let t0 = Instant::now();
    let cks = run_w4_cycles(
      target,
      small_live,
      W4_CYCLES,
      W4_SMALL_PER_CYCLE,
      W4_SNAP_BYTES,
      W4_SNAP_PAGES,
      false,
    )
    .expect("W4 timed iter");
    let dt = t0.elapsed();
    let cks = black_box(cks);
    assert_eq!(cks, W4_REF_CHECKSUM);
    out.push(dt.as_nanos() as f64 / W4_OPS_PER_ITER);
  }
  out
}

fn run_abba_target<A: W4Target>(
  rarena: &mut A,
  check_clean: impl FnOnce(&mut A),
  contender: &str,
  max_blocks: usize,
  samples: usize,
) {
  let mut small_live = Vec::with_capacity(W4_SMALL_PER_CYCLE);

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
    vec![MaybeUninit::<u8>::uninit(); W4_POOL_BYTES]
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

  // Warm-up (outside timed measurement) so both contenders have faulted active pages.
  for _ in 0..3 {
    assert_eq!(
      run_w4_cycles(
        rarena,
        &mut small_live,
        W4_CYCLES,
        W4_SMALL_PER_CYCLE,
        W4_SNAP_BYTES,
        W4_SNAP_PAGES,
        false,
      )
      .unwrap(),
      W4_REF_CHECKSUM
    );
    match contender {
      "rlsf" => {
        let r = rlsf_target.as_mut().unwrap();
        assert_eq!(
          run_w4_cycles(
            r,
            &mut small_live,
            W4_CYCLES,
            W4_SMALL_PER_CYCLE,
            W4_SNAP_BYTES,
            W4_SNAP_PAGES,
            false,
          )
          .unwrap(),
          W4_REF_CHECKSUM
        );
      }
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => {
        assert_eq!(
          run_w4_cycles(
            &mut mimalloc,
            &mut small_live,
            W4_CYCLES,
            W4_SMALL_PER_CYCLE,
            W4_SNAP_BYTES,
            W4_SNAP_PAGES,
            false,
          )
          .unwrap(),
          W4_REF_CHECKSUM
        );
      }
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => {
        assert_eq!(
          run_w4_cycles(
            &mut jemalloc,
            &mut small_live,
            W4_CYCLES,
            W4_SMALL_PER_CYCLE,
            W4_SNAP_BYTES,
            W4_SNAP_PAGES,
            false,
          )
          .unwrap(),
          W4_REF_CHECKSUM
        );
      }
      "system" => {
        assert_eq!(
          run_w4_cycles(
            &mut system,
            &mut small_live,
            W4_CYCLES,
            W4_SMALL_PER_CYCLE,
            W4_SNAP_BYTES,
            W4_SNAP_PAGES,
            false,
          )
          .unwrap(),
          W4_REF_CHECKSUM
        );
      }
      other => panic!("unsupported contender: {other}"),
    }
  }

  let mut json = String::new();
  json.push_str(&format!(
    "{{\"checksum\":\"{W4_REF_CHECKSUM:#018X}\",\"blocks\":["
  ));

  for blk in 0..max_blocks {
    if blk > 0 {
      json.push(',');
    }
    let a1 = time_half_block(rarena, &mut small_live, samples);
    let (b1, b2) = match contender {
      "rlsf" => {
        let r = rlsf_target.as_mut().unwrap();
        (
          time_half_block(r, &mut small_live, samples),
          time_half_block(r, &mut small_live, samples),
        )
      }
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => (
        time_half_block(&mut mimalloc, &mut small_live, samples),
        time_half_block(&mut mimalloc, &mut small_live, samples),
      ),
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => (
        time_half_block(&mut jemalloc, &mut small_live, samples),
        time_half_block(&mut jemalloc, &mut small_live, samples),
      ),
      "system" => (
        time_half_block(&mut system, &mut small_live, samples),
        time_half_block(&mut system, &mut small_live, samples),
      ),
      other => panic!("unsupported contender: {other}"),
    };
    let a2 = time_half_block(rarena, &mut small_live, samples);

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
      >::try_new(make_rarena_opts())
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
pub fn rarena_w4_hot_nometrics(
  arena: &mut LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, NoMetrics>,
  small_live: &mut Vec<SmallEntry>,
) -> u64 {
  run_w4_cycles(arena, small_live, 2, 256, 256 * 1024, 64, false).expect("callgrind nometrics W4")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w4_hot_detailed(
  arena: &mut LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, DetailedMetrics>,
  small_live: &mut Vec<SmallEntry>,
) -> u64 {
  run_w4_cycles(arena, small_live, 2, 256, 256 * 1024, 64, false).expect("callgrind detailed W4")
}

fn run_callgrind_nometrics() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024];
  let mut arena = LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
    &mut storage,
    Options::new(),
  )
  .expect("arena");
  let mut small_live = Vec::with_capacity(256);
  let cks = black_box(rarena_w4_hot_nometrics(&mut arena, &mut small_live));
  assert_ne!(cks, 0);
}

fn run_callgrind_detailed() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024];
  let mut arena =
    LocalTlsfArena::<DefaultTlsfProfile, ReturnError, DetailedMetrics>::try_from_slice(
      &mut storage,
      Options::new(),
    )
    .expect("arena");
  let mut small_live = Vec::with_capacity(256);
  let cks = black_box(rarena_w4_hot_detailed(&mut arena, &mut small_live));
  assert_ne!(cks, 0);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w4_hybrid_hot_nometrics(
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
  small_live: &mut Vec<SmallEntry>,
) -> u64 {
  run_w4_cycles(arena, small_live, 2, 256, 256 * 1024, 64, false)
    .expect("callgrind nometrics W4 hybrid")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w4_hybrid_hot_detailed(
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
  small_live: &mut Vec<SmallEntry>,
) -> u64 {
  run_w4_cycles(arena, small_live, 2, 256, 256 * 1024, 64, false)
    .expect("callgrind detailed W4 hybrid")
}

fn run_callgrind_hybrid(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 8 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(512 * 1024)
        .with_huge_direct_threshold(256 * 1024),
    );
  let mut small_live = Vec::with_capacity(256);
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
    let cks = black_box(rarena_w4_hybrid_hot_detailed(&mut arena, &mut small_live));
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
    let cks = black_box(rarena_w4_hybrid_hot_nometrics(&mut arena, &mut small_live));
    assert_ne!(cks, 0);
  }
}

// SPIKE, never merged: the same trace over the composite, named through today's aliases.
use rarena_allocator::mem::spike::bridge;

impl<M: MetricsPolicy> W4Target for bridge::LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, M> {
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

impl<M: MetricsPolicy> W4Target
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
  unsafe fn dealloc(&mut self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn spike_w4_tlsf(
  arena: &mut bridge::LocalTlsfArena<'_, DefaultTlsfProfile, ReturnError, NoMetrics>,
  small_live: &mut Vec<SmallEntry>,
) -> u64 {
  run_w4_cycles(arena, small_live, 2, 256, 256 * 1024, 64, false).expect("spike W4")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn spike_w4_hybrid(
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
  small_live: &mut Vec<SmallEntry>,
) -> u64 {
  run_w4_cycles(arena, small_live, 2, 256, 256 * 1024, 64, false).expect("spike W4")
}

fn spike_tlsf() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024];
  let opts = Options::new();
  let mut small_live = Vec::with_capacity(256);
  let mut arena =
    bridge::LocalTlsfArena::<DefaultTlsfProfile, ReturnError, NoMetrics>::try_from_slice(
      &mut storage,
      opts,
    )
    .expect("arena");
  let cks = black_box(spike_w4_tlsf(&mut arena, &mut small_live));
  assert_ne!(cks, 0);
  println!("size {}", core::mem::size_of_val(&arena));
}

fn spike_hybrid() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 8 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(512 * 1024)
        .with_huge_direct_threshold(256 * 1024),
    );
  let mut small_live = Vec::with_capacity(256);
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
  let cks = black_box(spike_w4_hybrid(&mut arena, &mut small_live));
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
  if args.iter().any(|a| a == "--print-nometrics-size") {
    println!(
      "{}",
      size_of::<LocalTlsfArena<'static, DefaultTlsfProfile, ReturnError, NoMetrics>>()
    );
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
