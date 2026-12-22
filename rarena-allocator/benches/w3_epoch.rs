use core::{
  alloc::{AllocError, Allocator, GlobalAlloc, Layout},
  hint::black_box,
  mem::{MaybeUninit, size_of},
  ptr::{self, NonNull},
};
use std::{alloc::Global, time::Instant};

use allocator_api2_02::alloc::Allocator as Allocator2;
use bumpalo::Bump;
use rarena_allocator::mem::{
  BackingKind, DefaultSlabClasses, DefaultTlsfProfile, DetailedMetrics, EpochOptions,
  IntrusiveFreelist, LocalEpochArena, LocalHybridArena, LocalHybridRef, MemoryOptions,
  MetricsPolicy, MetricsSnapshot, NoMetrics, Options, ReturnError, TlsfOptions,
};

const W3_SEED: u64 = 0x5241_5245_4E41_0003;
const W3_ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;
const W3_REF_CHECKSUM: u64 = 0x43B4_9C60_D71B_B1B6;
const W3_FRAME0_FIXED0_SIZE: usize = 1376;
const W3_FRAME0_FIXED0_TAG: u64 = 0xFD63_9DA0_075E_DF2C;
const W3_FRAMES_PER_ITER: usize = 1024;
const W3_OPS_PER_ITER: f64 = (W3_FRAMES_PER_ITER * 14) as f64;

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

pub enum FrameBuf {
  Fixed {
    ptr: NonNull<u8>,
    layout: Layout,
    tag: u64,
  },
  Growing {
    ptr: NonNull<u8>,
    layout: Layout,
    t0: u64,
    t2: u64,
  },
}

#[derive(Clone, Copy)]
struct BumpAlloc<'a>(&'a Bump);

// SAFETY: delegates directly to bumpalo's allocator-api2 Allocator implementation.
unsafe impl Allocator for BumpAlloc<'_> {
  #[inline(always)]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    Allocator2::allocate(&self.0, layout).map_err(|_| AllocError)
  }

  #[inline(always)]
  fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    Allocator2::allocate_zeroed(&self.0, layout).map_err(|_| AllocError)
  }

  #[inline(always)]
  unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: forwarded unchanged to bumpalo.
    unsafe { Allocator2::deallocate(&self.0, ptr, layout) }
  }

  #[inline(always)]
  unsafe fn grow(
    &self,
    ptr: NonNull<u8>,
    old_layout: Layout,
    new_layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: forwarded unchanged to bumpalo.
    unsafe { Allocator2::grow(&self.0, ptr, old_layout, new_layout) }.map_err(|_| AllocError)
  }

  #[inline(always)]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old_layout: Layout,
    new_layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: forwarded unchanged to bumpalo.
    unsafe { Allocator2::grow_zeroed(&self.0, ptr, old_layout, new_layout) }.map_err(|_| AllocError)
  }

  #[inline(always)]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old_layout: Layout,
    new_layout: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: forwarded unchanged to bumpalo.
    unsafe { Allocator2::shrink(&self.0, ptr, old_layout, new_layout) }.map_err(|_| AllocError)
  }
}

trait W3Target {
  type Alloc<'a>: Allocator
  where
    Self: 'a;

  fn alloc(&self) -> Self::Alloc<'_>;
  fn epoch_boundary(&mut self);
}

impl<M: MetricsPolicy> W3Target for LocalEpochArena<'_, 16, true, true, ReturnError, M> {
  type Alloc<'a>
    = &'a Self
  where
    Self: 'a;

  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    self
  }

  #[inline(always)]
  fn epoch_boundary(&mut self) {
    let _ = self.advance_epoch();
  }
}

impl<'b, M: MetricsPolicy> W3Target
  for LocalHybridArena<
    'b,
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
  type Alloc<'a>
    = LocalHybridRef<
    'a,
    'b,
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
  where
    Self: 'a;

  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    self.epoch()
  }

  #[inline(always)]
  fn epoch_boundary(&mut self) {
    let _ = self.advance_epoch();
  }
}

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
#[derive(Clone, Copy)]
struct MimallocAlloc;

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
// SAFETY: delegates directly to mimalloc's GlobalAlloc implementation.
unsafe impl Allocator for MimallocAlloc {
  #[inline(always)]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() == 0 {
      return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
    }
    // SAFETY: layout is nonzero.
    let ptr = unsafe { mimalloc::MiMalloc.alloc(layout) };
    NonNull::new(ptr)
      .map(|p| NonNull::slice_from_raw_parts(p, layout.size()))
      .ok_or(AllocError)
  }

  #[inline(always)]
  unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
    if layout.size() != 0 {
      // SAFETY: ptr was allocated from MiMalloc with layout.
      unsafe { mimalloc::MiMalloc.dealloc(ptr.as_ptr(), layout) };
    }
  }

  #[inline(always)]
  unsafe fn grow(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if old.size() == 0 {
      return self.allocate(new);
    }
    if old.align() == new.align() {
      // SAFETY: alignments match and ptr is live in MiMalloc.
      let next = unsafe { mimalloc::MiMalloc.realloc(ptr.as_ptr(), old, new.size()) };
      return NonNull::new(next)
        .map(|p| NonNull::slice_from_raw_parts(p, new.size()))
        .ok_or(AllocError);
    }
    let next = self.allocate(new)?;
    // SAFETY: ptr and next are disjoint live allocations.
    unsafe {
      ptr::copy_nonoverlapping(ptr.as_ptr(), next.cast::<u8>().as_ptr(), old.size());
      self.deallocate(ptr, old);
    }
    Ok(next)
  }
}

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
struct MimallocTarget;

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
impl W3Target for MimallocTarget {
  type Alloc<'a> = MimallocAlloc;

  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    MimallocAlloc
  }

  #[inline(always)]
  fn epoch_boundary(&mut self) {}
}

#[cfg(all(
  not(miri),
  unix,
  not(target_family = "wasm"),
  not(target_os = "android")
))]
#[derive(Clone, Copy)]
struct JemallocAlloc;

#[cfg(all(
  not(miri),
  unix,
  not(target_family = "wasm"),
  not(target_os = "android")
))]
// SAFETY: delegates directly to jemalloc's GlobalAlloc implementation.
unsafe impl Allocator for JemallocAlloc {
  #[inline(always)]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() == 0 {
      return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
    }
    // SAFETY: layout is nonzero.
    let ptr = unsafe { tikv_jemallocator::Jemalloc.alloc(layout) };
    NonNull::new(ptr)
      .map(|p| NonNull::slice_from_raw_parts(p, layout.size()))
      .ok_or(AllocError)
  }

  #[inline(always)]
  unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
    if layout.size() != 0 {
      // SAFETY: ptr was allocated from Jemalloc with layout.
      unsafe { tikv_jemallocator::Jemalloc.dealloc(ptr.as_ptr(), layout) };
    }
  }

  #[inline(always)]
  unsafe fn grow(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if old.size() == 0 {
      return self.allocate(new);
    }
    if old.align() == new.align() {
      // SAFETY: alignments match and ptr is live in Jemalloc.
      let next = unsafe { tikv_jemallocator::Jemalloc.realloc(ptr.as_ptr(), old, new.size()) };
      return NonNull::new(next)
        .map(|p| NonNull::slice_from_raw_parts(p, new.size()))
        .ok_or(AllocError);
    }
    let next = self.allocate(new)?;
    // SAFETY: ptr and next are disjoint live allocations.
    unsafe {
      ptr::copy_nonoverlapping(ptr.as_ptr(), next.cast::<u8>().as_ptr(), old.size());
      self.deallocate(ptr, old);
    }
    Ok(next)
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
impl W3Target for JemallocTarget {
  type Alloc<'a> = JemallocAlloc;

  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    JemallocAlloc
  }

  #[inline(always)]
  fn epoch_boundary(&mut self) {}
}

struct BumpTarget(Bump);

impl W3Target for BumpTarget {
  type Alloc<'a> = BumpAlloc<'a>;

  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    BumpAlloc(&self.0)
  }

  #[inline(always)]
  fn epoch_boundary(&mut self) {
    self.0.reset();
  }
}

struct SystemTarget;

impl W3Target for SystemTarget {
  type Alloc<'a> = Global;

  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    Global
  }

  #[inline(always)]
  fn epoch_boundary(&mut self) {}
}

fn free_remaining<A: Allocator>(alloc: &A, bufs: &mut Vec<FrameBuf>) {
  while let Some(buf) = bufs.pop() {
    match buf {
      FrameBuf::Fixed { ptr, layout, .. } | FrameBuf::Growing { ptr, layout, .. } => {
        // SAFETY: every item on bufs is currently live with its recorded layout.
        unsafe { alloc.deallocate(ptr, layout) };
      }
    }
  }
}

fn run_w3_frames<T: W3Target>(
  target: &mut T,
  bufs: &mut Vec<FrameBuf>,
  frames: usize,
  corrupt_frame0_fixed0_head: bool,
) -> Result<u64, String> {
  let mut rng = SplitMix64::new(W3_SEED);
  let mut acc = W3_ACC_INIT;
  let l0 = Layout::from_size_align(64, 8).unwrap();
  let l1 = Layout::from_size_align(1024, 8).unwrap();
  let l2 = Layout::from_size_align(8192, 8).unwrap();

  for frame in 0..frames {
    bufs.clear();
    {
      let alloc = target.alloc();

      for i in 0..12 {
        let sz = (64 + (rng.next() % 4033) as usize + 7) & !7;
        let layout = Layout::from_size_align(sz, 8).unwrap();
        let tag = rng.next();
        let block = alloc
          .allocate(layout)
          .map_err(|_| format!("fixed allocate failed at frame {frame} idx {i}"))?;
        let ptr = block.cast::<u8>();
        // SAFETY: block has size >= sz and alignment 8; endpoints [0..8) and [sz-8..sz) are valid.
        unsafe {
          write_u64(ptr, 0, tag);
          write_u64(ptr, sz - 8, tag ^ 1);
        }
        if corrupt_frame0_fixed0_head && frame == 0 && i == 0 {
          if sz != W3_FRAME0_FIXED0_SIZE || tag != W3_FRAME0_FIXED0_TAG {
            free_remaining(&alloc, bufs);
            // SAFETY: ptr is live with layout.
            unsafe { alloc.deallocate(ptr, layout) };
            return Err(format!(
              "frame-0 fixed-0 expected ({W3_FRAME0_FIXED0_SIZE}, {W3_FRAME0_FIXED0_TAG:#018x}), got ({sz}, {tag:#018x})"
            ));
          }
          // Flip bit 0 of the head tag to verify detection before deallocation.
          // SAFETY: [0..8) is initialized and writable.
          unsafe { write_u64(ptr, 0, tag ^ 1) };
        }
        bufs.push(FrameBuf::Fixed { ptr, layout, tag });
      }

      for g in 0..2 {
        let t0 = rng.next();
        let t1 = rng.next();
        let t2 = rng.next();

        let p0 = alloc
          .allocate(l0)
          .map_err(|_| format!("growing alloc l0 failed at frame {frame} idx {g}"))?
          .cast::<u8>();
        // SAFETY: p0 has 64 bytes aligned to 8.
        unsafe {
          write_u64(p0, 0, t0);
          write_u64(p0, 56, t0);
        }

        // SAFETY: p0 is live with l0 and l1 >= l0.
        let p1 = unsafe { alloc.grow(p0, l0, l1) }
          .map_err(|_| {
            // SAFETY: failed grow leaves p0 live with l0.
            unsafe { alloc.deallocate(p0, l0) };
            free_remaining(&alloc, bufs);
            format!("growing grow l0->l1 failed at frame {frame} idx {g}")
          })?
          .cast::<u8>();
        // SAFETY: grow preserves [0..64) and provides [0..1024).
        let (h0, e0) = unsafe { (read_u64(p1, 0), read_u64(p1, 56)) };
        if h0 != t0 || e0 != t0 {
          // SAFETY: p1 is live with l1.
          unsafe { alloc.deallocate(p1, l1) };
          free_remaining(&alloc, bufs);
          return Err(format!(
            "grow l0->l1 corrupted preserved endpoints at frame {frame} idx {g}"
          ));
        }
        // SAFETY: [1016..1024) is within l1.
        unsafe { write_u64(p1, 1016, t1) };

        // SAFETY: p1 is live with l1 and l2 >= l1.
        let p2 = unsafe { alloc.grow(p1, l1, l2) }
          .map_err(|_| {
            // SAFETY: failed grow leaves p1 live with l1.
            unsafe { alloc.deallocate(p1, l1) };
            free_remaining(&alloc, bufs);
            format!("growing grow l1->l2 failed at frame {frame} idx {g}")
          })?
          .cast::<u8>();
        // SAFETY: grow preserves [0..1024) and provides [0..8192).
        let (h0, e0, e1) = unsafe { (read_u64(p2, 0), read_u64(p2, 56), read_u64(p2, 1016)) };
        if h0 != t0 || e0 != t0 || e1 != t1 {
          // SAFETY: p2 is live with l2.
          unsafe { alloc.deallocate(p2, l2) };
          free_remaining(&alloc, bufs);
          return Err(format!(
            "grow l1->l2 corrupted preserved endpoints at frame {frame} idx {g}"
          ));
        }
        // SAFETY: [8184..8192) is within l2.
        unsafe { write_u64(p2, 8184, t2) };
        bufs.push(FrameBuf::Growing {
          ptr: p2,
          layout: l2,
          t0,
          t2,
        });
      }

      while let Some(buf) = bufs.pop() {
        match buf {
          FrameBuf::Fixed { ptr, layout, tag } => {
            // SAFETY: both endpoints were written above and ptr is live.
            let (head, tail) = unsafe { (read_u64(ptr, 0), read_u64(ptr, layout.size() - 8)) };
            if head != tag || tail != (tag ^ 1) {
              // Detect corruption BEFORE freeing this buffer, then clean up so no leaks occur.
              // SAFETY: ptr is live with layout.
              unsafe { alloc.deallocate(ptr, layout) };
              free_remaining(&alloc, bufs);
              return Err(format!(
                "fixed buffer corruption detected before deallocation at frame {frame}: head={head:#018x} (exp {tag:#018x}), tail={tail:#018x}"
              ));
            }
            acc = fold(acc, tail);
            // SAFETY: ptr is live with layout.
            unsafe { alloc.deallocate(ptr, layout) };
          }
          FrameBuf::Growing {
            ptr,
            layout,
            t0,
            t2,
          } => {
            // SAFETY: both endpoints were written above and ptr is live.
            let (head, tail) = unsafe { (read_u64(ptr, 0), read_u64(ptr, 8184)) };
            if head != t0 || tail != t2 {
              // SAFETY: ptr is live with layout.
              unsafe { alloc.deallocate(ptr, layout) };
              free_remaining(&alloc, bufs);
              return Err(format!(
                "growing buffer corruption detected before deallocation at frame {frame}"
              ));
            }
            acc = fold(acc, tail);
            // SAFETY: ptr is live with layout.
            unsafe { alloc.deallocate(ptr, layout) };
          }
        }
      }
    }

    if (frame + 1).is_multiple_of(64) {
      target.epoch_boundary();
    }
  }

  Ok(acc)
}

fn make_rarena_opts() -> Options {
  Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(64 * 1024 * 1024),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(1024 * 1024)
        .with_initial_chunks(4)
        .with_release_excess_chunks(true),
    )
}

fn run_verify() {
  let mut bufs = Vec::with_capacity(14);

  let mut rarena =
    LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_new(make_rarena_opts())
      .expect("rarena init");
  let cks_rarena =
    run_w3_frames(&mut rarena, &mut bufs, W3_FRAMES_PER_ITER, false).expect("rarena W3 run");
  assert_eq!(cks_rarena, W3_REF_CHECKSUM, "rarena W3 checksum mismatch");
  let stats = rarena.stats().expect("stats");
  assert_eq!(stats.region_live_allocs(), 0);
  assert_eq!(stats.fallback_live_allocs(), 0);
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
  let cks_hybrid =
    run_w3_frames(&mut hybrid, &mut bufs, W3_FRAMES_PER_ITER, false).expect("rarena hybrid W3 run");
  assert_eq!(
    cks_hybrid, W3_REF_CHECKSUM,
    "rarena hybrid::epoch W3 checksum mismatch"
  );
  let h_stats = hybrid.stats().expect("hybrid stats");
  assert_eq!(h_stats.region_live_allocs(), 0);
  assert_eq!(h_stats.fallback_live_allocs(), 0);
  let h_diag = hybrid.take_diagnostics().expect("hybrid diag");
  assert_eq!(h_diag.oom_events(), 0);
  assert_eq!(h_diag.fallback_events(), 0);

  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  {
    let mut mi = MimallocTarget;
    let cks_mi =
      run_w3_frames(&mut mi, &mut bufs, W3_FRAMES_PER_ITER, false).expect("mimalloc3 W3 run");
    assert_eq!(cks_mi, W3_REF_CHECKSUM, "mimalloc3 W3 checksum mismatch");
  }

  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  {
    let mut je = JemallocTarget;
    let cks_je =
      run_w3_frames(&mut je, &mut bufs, W3_FRAMES_PER_ITER, false).expect("jemalloc W3 run");
    assert_eq!(cks_je, W3_REF_CHECKSUM, "jemalloc W3 checksum mismatch");
  }

  let mut system = SystemTarget;
  let cks_sys =
    run_w3_frames(&mut system, &mut bufs, W3_FRAMES_PER_ITER, false).expect("system W3 run");
  assert_eq!(cks_sys, W3_REF_CHECKSUM, "system W3 checksum mismatch");

  let mut bump = BumpTarget(Bump::with_capacity(64 * 1024 * 1024));
  let cks_bump =
    run_w3_frames(&mut bump, &mut bufs, W3_FRAMES_PER_ITER, false).expect("bumpalo W3 run");
  assert_eq!(cks_bump, W3_REF_CHECKSUM, "bumpalo W3 checksum mismatch");

  // Frame-0 first fixed buffer bit-0 head corruption must fail before deallocation.
  let neg = run_w3_frames(&mut rarena, &mut bufs, 1, true);
  assert!(
    neg.is_err(),
    "frame-0 first fixed buffer head corruption MUST be rejected before deallocation"
  );
  let stats_after_neg = rarena.stats().expect("stats after neg");
  assert_eq!(stats_after_neg.region_live_allocs(), 0);

  let neg_hybrid = run_w3_frames(&mut hybrid, &mut bufs, 1, true);
  assert!(
    neg_hybrid.is_err(),
    "hybrid frame-0 first fixed buffer head corruption MUST be rejected before deallocation"
  );
  assert_eq!(
    hybrid
      .stats()
      .expect("hybrid stats after neg")
      .region_live_allocs(),
    0
  );

  // Verify 0-byte overhead for NoMetrics relative to DetailedMetrics.
  let sz_no = size_of::<LocalEpochArena<'static, 16, true, true, ReturnError, NoMetrics>>();
  let sz_det = size_of::<LocalEpochArena<'static, 16, true, true, ReturnError, DetailedMetrics>>();
  assert_eq!(
    sz_det - sz_no,
    size_of::<MetricsSnapshot>(),
    "NoMetrics must add exactly 0 bytes compared to DetailedMetrics - MetricsSnapshot"
  );

  println!(
    "w3_epoch --verify: PASS (checksum={W3_REF_CHECKSUM:#018X}, size_of(NoMetrics)={sz_no}, size_of(DetailedMetrics)={sz_det})"
  );
}

fn time_half_block<T: W3Target>(
  target: &mut T,
  bufs: &mut Vec<FrameBuf>,
  samples: usize,
) -> Vec<f64> {
  let mut out = Vec::with_capacity(samples);
  for _ in 0..samples {
    let t0 = Instant::now();
    let cks = run_w3_frames(target, bufs, W3_FRAMES_PER_ITER, false).expect("W3 timed iter");
    let dt = t0.elapsed();
    let cks = black_box(cks);
    assert_eq!(cks, W3_REF_CHECKSUM);
    out.push(dt.as_nanos() as f64 / W3_OPS_PER_ITER);
  }
  out
}

fn run_abba_target<A: W3Target>(
  rarena: &mut A,
  check_clean: impl FnOnce(&mut A),
  contender: &str,
  max_blocks: usize,
  samples: usize,
) {
  let mut bufs = Vec::with_capacity(14);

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
  let mut bump = if contender == "bumpalo" {
    Some(BumpTarget(Bump::with_capacity(64 * 1024 * 1024)))
  } else {
    None
  };

  // Warm-up (outside timed measurement).
  for _ in 0..5 {
    assert_eq!(
      run_w3_frames(rarena, &mut bufs, W3_FRAMES_PER_ITER, false).unwrap(),
      W3_REF_CHECKSUM
    );
    match contender {
      "system" => {
        assert_eq!(
          run_w3_frames(&mut system, &mut bufs, W3_FRAMES_PER_ITER, false).unwrap(),
          W3_REF_CHECKSUM
        );
      }
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => {
        assert_eq!(
          run_w3_frames(&mut mimalloc, &mut bufs, W3_FRAMES_PER_ITER, false).unwrap(),
          W3_REF_CHECKSUM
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
          run_w3_frames(&mut jemalloc, &mut bufs, W3_FRAMES_PER_ITER, false).unwrap(),
          W3_REF_CHECKSUM
        );
      }
      "bumpalo" => {
        let b = bump.as_mut().unwrap();
        assert_eq!(
          run_w3_frames(b, &mut bufs, W3_FRAMES_PER_ITER, false).unwrap(),
          W3_REF_CHECKSUM
        );
      }
      other => panic!("unsupported contender: {other}"),
    }
  }

  let mut json = String::new();
  json.push_str(&format!(
    "{{\"checksum\":\"{W3_REF_CHECKSUM:#018X}\",\"blocks\":["
  ));

  for blk in 0..max_blocks {
    if blk > 0 {
      json.push(',');
    }
    let a1 = time_half_block(rarena, &mut bufs, samples);
    let (b1, b2) = match contender {
      "system" => (
        time_half_block(&mut system, &mut bufs, samples),
        time_half_block(&mut system, &mut bufs, samples),
      ),
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => (
        time_half_block(&mut mimalloc, &mut bufs, samples),
        time_half_block(&mut mimalloc, &mut bufs, samples),
      ),
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => (
        time_half_block(&mut jemalloc, &mut bufs, samples),
        time_half_block(&mut jemalloc, &mut bufs, samples),
      ),
      "bumpalo" => {
        let b = bump.as_mut().unwrap();
        (
          time_half_block(b, &mut bufs, samples),
          time_half_block(b, &mut bufs, samples),
        )
      }
      other => panic!("unsupported contender: {other}"),
    };
    let a2 = time_half_block(rarena, &mut bufs, samples);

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
    "epoch" => {
      let mut rarena =
        LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_new(make_rarena_opts())
          .expect("rarena init");
      run_abba_target(
        &mut rarena,
        |a| {
          let stats = a.stats().expect("stats");
          assert_eq!(stats.region_live_allocs(), 0);
          assert_eq!(stats.fallback_live_allocs(), 0);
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
          let stats = a.stats().expect("stats");
          assert_eq!(stats.region_live_allocs(), 0);
          assert_eq!(stats.fallback_live_allocs(), 0);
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
pub fn rarena_w3_hot_nometrics(
  arena: &mut LocalEpochArena<'_, 16, true, true, ReturnError, NoMetrics>,
  bufs: &mut Vec<FrameBuf>,
) -> u64 {
  run_w3_frames(arena, bufs, 64, false).expect("callgrind nometrics W3")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w3_hot_detailed(
  arena: &mut LocalEpochArena<'_, 16, true, true, ReturnError, DetailedMetrics>,
  bufs: &mut Vec<FrameBuf>,
) -> u64 {
  run_w3_frames(arena, bufs, 64, false).expect("callgrind detailed W3")
}

fn run_callgrind_nometrics() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new().with_epoch(
    EpochOptions::new()
      .with_chunk_size(512 * 1024)
      .with_initial_chunks(4),
  );
  let mut arena =
    LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_from_slice(&mut storage, opts)
      .expect("arena");
  let mut bufs = Vec::with_capacity(14);
  let cks = black_box(rarena_w3_hot_nometrics(&mut arena, &mut bufs));
  assert_ne!(cks, 0);
}

fn run_callgrind_detailed() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new().with_epoch(
    EpochOptions::new()
      .with_chunk_size(512 * 1024)
      .with_initial_chunks(4),
  );
  let mut arena = LocalEpochArena::<16, true, true, ReturnError, DetailedMetrics>::try_from_slice(
    &mut storage,
    opts,
  )
  .expect("arena");
  let mut bufs = Vec::with_capacity(14);
  let cks = black_box(rarena_w3_hot_detailed(&mut arena, &mut bufs));
  assert_ne!(cks, 0);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w3_hybrid_hot_nometrics(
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
  bufs: &mut Vec<FrameBuf>,
) -> u64 {
  run_w3_frames(arena, bufs, 64, false).expect("callgrind nometrics W3 hybrid")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w3_hybrid_hot_detailed(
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
  bufs: &mut Vec<FrameBuf>,
) -> u64 {
  run_w3_frames(arena, bufs, 64, false).expect("callgrind detailed W3 hybrid")
}

fn run_callgrind_hybrid(detailed: bool) {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(512 * 1024)
        .with_initial_chunks(4),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(256 * 1024));
  let mut bufs = Vec::with_capacity(14);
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
    let cks = black_box(rarena_w3_hybrid_hot_detailed(&mut arena, &mut bufs));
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
    let cks = black_box(rarena_w3_hybrid_hot_nometrics(&mut arena, &mut bufs));
    assert_ne!(cks, 0);
  }
}

// SPIKE, never merged: the same trace over the composite, named through today's aliases.
use rarena_allocator::mem::spike::{EpochView, bridge};

impl<M: MetricsPolicy> W3Target for bridge::LocalEpochArena<'_, 16, true, true, ReturnError, M> {
  type Alloc<'a>
    = &'a Self
  where
    Self: 'a;
  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    self
  }
  #[inline(always)]
  fn epoch_boundary(&mut self) {
    self.advance_epoch();
  }
}

impl<M: MetricsPolicy> W3Target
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
  type Alloc<'a>
    = EpochView<&'a Self>
  where
    Self: 'a;
  #[inline(always)]
  fn alloc(&self) -> Self::Alloc<'_> {
    self.epoch()
  }
  #[inline(always)]
  fn epoch_boundary(&mut self) {
    self.advance_epoch();
  }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn spike_w3_epoch(
  arena: &mut bridge::LocalEpochArena<'_, 16, true, true, ReturnError, NoMetrics>,
  bufs: &mut Vec<FrameBuf>,
) -> u64 {
  run_w3_frames(arena, bufs, 64, false).expect("spike W3")
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn spike_w3_hybrid(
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
  bufs: &mut Vec<FrameBuf>,
) -> u64 {
  run_w3_frames(arena, bufs, 64, false).expect("spike W3")
}

fn spike_epoch() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new().with_epoch(
    EpochOptions::new()
      .with_chunk_size(512 * 1024)
      .with_initial_chunks(4),
  );
  let mut bufs = Vec::with_capacity(14);
  let mut arena =
    bridge::LocalEpochArena::<16, true, true, ReturnError, NoMetrics>::try_from_slice(
      &mut storage,
      opts,
    )
    .expect("arena");
  let cks = black_box(spike_w3_epoch(&mut arena, &mut bufs));
  assert_ne!(cks, 0);
  println!("size {}", core::mem::size_of_val(&arena));
}

fn spike_hybrid() {
  let mut storage = vec![MaybeUninit::<u8>::uninit(); 4 * 1024 * 1024 + 65536];
  let opts = Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(512 * 1024)
        .with_initial_chunks(4),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(256 * 1024));
  let mut bufs = Vec::with_capacity(14);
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
  let cks = black_box(spike_w3_hybrid(&mut arena, &mut bufs));
  assert_ne!(cks, 0);
  println!("size {}", core::mem::size_of_val(&arena));
}
fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if args.iter().any(|a| a == "--spike-epoch") {
    spike_epoch();
    return;
  }
  if args.iter().any(|a| a == "--spike-hybrid") {
    spike_hybrid();
    return;
  }
  if args.iter().any(|a| a == "--print-nometrics-size") {
    println!(
      "{}",
      size_of::<LocalEpochArena<'static, 16, true, true, ReturnError, NoMetrics>>()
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
    let mut contender = String::from("system");
    let mut variant = String::from("epoch");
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
