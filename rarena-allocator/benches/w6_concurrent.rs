use core::{
  alloc::{AllocError, Allocator, GlobalAlloc, Layout},
  cell::UnsafeCell,
  hint::black_box,
  mem::{MaybeUninit, size_of},
  ptr::NonNull,
  sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering},
};
use std::{
  alloc::Global,
  collections::VecDeque,
  sync::{Arc, Barrier, Condvar, Mutex},
  thread,
  time::Instant,
};

use rarena_allocator::mem::{
  BackingKind, Config, EpochOptions, Hybrid, MemoryOptions, Options, PurgeMode, SyncArena,
  SyncHybridArena, SyncOptions, SyncSlabTlsfArena, TlsfOptions,
};

#[path = "../tests/support/mod.rs"]
mod support;

use support::config::Detailed;

const W6_SEED: u64 = 0x5241_5245_4E41_0006;
const W6_ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;
const W6A_REF_CHECKSUM: u64 = 0x8F0B_C336_6228_08B3;
const W6_POOL_BYTES: usize = 256 * 1024 * 1024;
const W6A_THREADS: usize = 4;
const W6A_ANCHORS: usize = 128;
const W6A_STEPS: usize = 4_096;
const W6A_LOCAL_CAP: usize = 64;
const REMOTE_FREES: usize = 2_048;
const REFUSALS: usize = 1_000;
const RING_FREE_CAP: usize = 2048;
const RING_REALLOC_CAP: usize = 1024;
const W6A_OPS_PER_ITER: f64 = (W6A_THREADS * (W6A_ANCHORS + W6A_STEPS + W6A_STEPS / 4)) as f64;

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
const fn fold(acc: u64, tag: u64) -> u64 {
  acc
    .rotate_left(7)
    .wrapping_add(tag)
    .wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

#[inline]
unsafe fn write_u64(ptr: NonNull<u8>, offset: usize, val: u64) {
  // SAFETY: Caller guarantees `[offset..offset+8)` lies within a live 8-byte aligned block.
  unsafe { ptr.byte_add(offset).cast::<u64>().as_ptr().write(val) };
}

#[inline]
unsafe fn read_u64(ptr: NonNull<u8>, offset: usize) -> u64 {
  // SAFETY: Caller guarantees `[offset..offset+8)` is initialized and 8-byte aligned.
  unsafe { ptr.byte_add(offset).cast::<u64>().as_ptr().read() }
}

#[repr(C, align(128))]
struct Pad<T>(T);

#[derive(Clone, Copy)]
struct W6Item {
  ptr: NonNull<u8>,
  sz: usize,
  tag: u64,
}

// SAFETY: Live heap/arena allocations are transferred exclusively through the SPSC rings.
unsafe impl Send for W6Item {}

struct SpscRing<const CAP: usize> {
  head: Pad<AtomicUsize>,
  tail: Pad<AtomicUsize>,
  buf: Box<[UnsafeCell<MaybeUninit<W6Item>>]>,
}

// SAFETY: Single producer updates `tail` and writes `buf[tail]`, single consumer reads `buf[head]`
// and updates `head`, synchronized via Release/Acquire on `tail` and `head`.
unsafe impl<const CAP: usize> Sync for SpscRing<CAP> {}

impl<const CAP: usize> SpscRing<CAP> {
  fn new() -> Self {
    assert!(CAP.is_power_of_two());
    let mut vec = Vec::with_capacity(CAP);
    for _ in 0..CAP {
      vec.push(UnsafeCell::new(MaybeUninit::uninit()));
    }
    Self {
      head: Pad(AtomicUsize::new(0)),
      tail: Pad(AtomicUsize::new(0)),
      buf: vec.into_boxed_slice(),
    }
  }

  #[inline]
  fn try_push(&self, item: W6Item) -> Result<(), W6Item> {
    let t = self.tail.0.load(Ordering::Relaxed);
    let h = self.head.0.load(Ordering::Acquire);
    if t.wrapping_sub(h) == CAP {
      return Err(item);
    }
    // SAFETY: Slot `t & (CAP - 1)` is exclusively owned by the producer until `tail.store(Release)`.
    unsafe { (*self.buf[t & (CAP - 1)].get()).write(item) };
    self.tail.0.store(t.wrapping_add(1), Ordering::Release);
    Ok(())
  }

  #[inline]
  fn try_pop(&self) -> Option<W6Item> {
    let h = self.head.0.load(Ordering::Relaxed);
    let t = self.tail.0.load(Ordering::Acquire);
    if h == t {
      return None;
    }
    // SAFETY: `t != h` with Acquire synchronizes-with producer's write to `h & (CAP - 1)`.
    let item = unsafe { (*self.buf[h & (CAP - 1)].get()).assume_init_read() };
    self.head.0.store(h.wrapping_add(1), Ordering::Release);
    Some(item)
  }
}

struct SpinBarrier {
  n: usize,
  count: Pad<AtomicUsize>,
  epoch: Pad<AtomicU64>,
  aborted: AtomicBool,
}

impl SpinBarrier {
  fn new(n: usize) -> Self {
    Self {
      n,
      count: Pad(AtomicUsize::new(0)),
      epoch: Pad(AtomicU64::new(0)),
      aborted: AtomicBool::new(false),
    }
  }

  #[inline]
  fn reset(&self) {
    self.count.0.store(0, Ordering::Relaxed);
    self.aborted.store(false, Ordering::Release);
  }

  #[inline]
  fn abort(&self) {
    self.aborted.store(true, Ordering::Release);
  }

  #[inline]
  fn wait(&self) {
    let g = self.epoch.0.load(Ordering::Acquire);
    if self.count.0.fetch_add(1, Ordering::AcqRel) + 1 == self.n {
      self.count.0.store(0, Ordering::Relaxed);
      self.epoch.0.store(g.wrapping_add(1), Ordering::Release);
      return;
    }
    let mut spins = 0u32;
    while self.epoch.0.load(Ordering::Acquire) == g && !self.aborted.load(Ordering::Acquire) {
      if spins < 8192 {
        core::hint::spin_loop();
        spins += 1;
      } else {
        thread::yield_now();
      }
    }
  }
}

trait W6Target: Send + Sync {
  fn alloc(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError>;
  /// # Safety
  /// `ptr` must be live with `layout` in `self`.
  unsafe fn dealloc(&self, ptr: NonNull<u8>, layout: Layout);
  /// # Safety
  /// `ptr` must be live with `old` and `new.size() >= old.size()`.
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError>;
  /// # Safety
  /// `ptr` must be live with `old` and `new.size() <= old.size()`.
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError>;
}

impl<C: Config> W6Target for SyncArena<'static, C> {
  #[inline(always)]
  fn alloc(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    Allocator::allocate(self, layout)
  }

  #[inline(always)]
  unsafe fn dealloc(&self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: Forwarded unchanged under the `Allocator` contract.
    unsafe { Allocator::deallocate(self, ptr, layout) };
  }

  #[inline(always)]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Forwarded unchanged under the `Allocator` contract.
    unsafe { Allocator::grow_zeroed(self, ptr, old, new) }
  }

  #[inline(always)]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Forwarded unchanged under the `Allocator` contract.
    unsafe { Allocator::shrink(self, ptr, old, new) }
  }
}

/// Pages that know their free slots by bits.
struct WithBits;

impl rarena_allocator::mem::Config for WithBits {
  type Engines = Hybrid;
  type Metrics = rarena_allocator::mem::NoMetrics;
  const SLOT_TRACKER: rarena_allocator::mem::SlotTracker =
    rarena_allocator::mem::SlotTracker::Bitmap;
}

/// A spike: a shared arena with drawers behind thread-local storage.
struct WithDrawers(
  rarena_allocator::mem::threads::Threaded<
    'static,
    WithBits,
    rarena_allocator::mem::threads::InRuns,
  >,
);

impl W6Target for WithDrawers {
  #[inline(always)]
  fn alloc(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    self.0.allocate(layout)
  }

  #[inline(always)]
  unsafe fn dealloc(&self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: Forwarded unchanged under the `Allocator` contract.
    unsafe { self.0.deallocate(ptr, layout) };
  }

  #[inline(always)]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Forwarded unchanged under the `Allocator` contract.
    unsafe { self.0.grow_zeroed(ptr, old, new) }
  }

  #[inline(always)]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Forwarded unchanged under the `Allocator` contract.
    unsafe { self.0.shrink(ptr, old, new) }
  }
}

struct SystemTarget;

impl W6Target for SystemTarget {
  #[inline(always)]
  fn alloc(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    Global.allocate(layout)
  }

  #[inline(always)]
  unsafe fn dealloc(&self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: `ptr` was allocated from `Global` with `layout`.
    unsafe { Global.deallocate(ptr, layout) };
  }

  #[inline(always)]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: `ptr` was allocated from `Global` with `old`.
    unsafe { Global.grow_zeroed(ptr, old, new) }
  }

  #[inline(always)]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: `ptr` was allocated from `Global` with `old`.
    unsafe { Global.shrink(ptr, old, new) }
  }
}

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
struct MimallocTarget;

#[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
impl W6Target for MimallocTarget {
  #[inline(always)]
  fn alloc(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Non-zero layout.
    let ptr = NonNull::new(unsafe { mimalloc::MiMalloc.alloc(layout) }).ok_or(AllocError)?;
    Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
  }

  #[inline(always)]
  unsafe fn dealloc(&self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: `ptr` was allocated from `MiMalloc` with `layout`.
    unsafe { mimalloc::MiMalloc.dealloc(ptr.as_ptr(), layout) };
  }

  #[inline(always)]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Alignments in W6a are fixed at 8; `MiMalloc::realloc` preserves prefix.
    let raw = unsafe { mimalloc::MiMalloc.realloc(ptr.as_ptr(), old, new.size()) };
    let next = NonNull::new(raw).ok_or(AllocError)?;
    // SAFETY: Caller exclusively owns `[old.size()..new.size())`.
    unsafe {
      next
        .byte_add(old.size())
        .as_ptr()
        .write_bytes(0, new.size() - old.size());
    }
    Ok(NonNull::slice_from_raw_parts(next, new.size()))
  }

  #[inline(always)]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Alignments in W6a are fixed at 8; `MiMalloc::realloc` preserves prefix.
    let raw = unsafe { mimalloc::MiMalloc.realloc(ptr.as_ptr(), old, new.size()) };
    let next = NonNull::new(raw).ok_or(AllocError)?;
    Ok(NonNull::slice_from_raw_parts(next, new.size()))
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
impl W6Target for JemallocTarget {
  #[inline(always)]
  fn alloc(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Non-zero layout.
    let ptr =
      NonNull::new(unsafe { tikv_jemallocator::Jemalloc.alloc(layout) }).ok_or(AllocError)?;
    Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
  }

  #[inline(always)]
  unsafe fn dealloc(&self, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: `ptr` was allocated from `Jemalloc` with `layout`.
    unsafe { tikv_jemallocator::Jemalloc.dealloc(ptr.as_ptr(), layout) };
  }

  #[inline(always)]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Alignments in W6a are fixed at 8; `Jemalloc::realloc` preserves prefix.
    let raw = unsafe { tikv_jemallocator::Jemalloc.realloc(ptr.as_ptr(), old, new.size()) };
    let next = NonNull::new(raw).ok_or(AllocError)?;
    // SAFETY: Caller exclusively owns `[old.size()..new.size())`.
    unsafe {
      next
        .byte_add(old.size())
        .as_ptr()
        .write_bytes(0, new.size() - old.size());
    }
    Ok(NonNull::slice_from_raw_parts(next, new.size()))
  }

  #[inline(always)]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // SAFETY: Alignments in W6a are fixed at 8; `Jemalloc::realloc` preserves prefix.
    let raw = unsafe { tikv_jemallocator::Jemalloc.realloc(ptr.as_ptr(), old, new.size()) };
    let next = NonNull::new(raw).ok_or(AllocError)?;
    Ok(NonNull::slice_from_raw_parts(next, new.size()))
  }
}

#[inline]
fn process_free_item<T: W6Target>(
  target: &T,
  item: W6Item,
  acc_free: &mut u64,
) -> Result<(), String> {
  let layout = Layout::from_size_align(item.sz, 8).unwrap();
  // SAFETY: `item.ptr` is live with `item.sz >= 16`, 8-byte aligned, head/tail written.
  let (got_head, got_tail) = unsafe { (read_u64(item.ptr, 0), read_u64(item.ptr, item.sz - 8)) };
  let exp_tail = item.tag ^ 0x5A;
  // SAFETY: `item.ptr` is live with `layout`.
  unsafe { target.dealloc(item.ptr, layout) };
  if got_head != item.tag || got_tail != exp_tail {
    return Err(format!(
      "W6a remote-free tag mismatch: sz={} got=({got_head:#018x},{got_tail:#018x}) exp=({:#018x},{exp_tail:#018x})",
      item.sz, item.tag
    ));
  }
  *acc_free = fold(*acc_free, item.tag);
  Ok(())
}

#[inline]
fn process_realloc_item<T: W6Target, const FULL_ZERO_VERIFY: bool>(
  target: &T,
  item: W6Item,
  acc_realloc: &mut u64,
) -> Result<(), String> {
  let old_layout = Layout::from_size_align(item.sz, 8).unwrap();
  // SAFETY: `item.ptr` is live with `item.sz >= 16`, 8-byte aligned, head/tail written.
  let (got_head, got_tail) = unsafe { (read_u64(item.ptr, 0), read_u64(item.ptr, item.sz - 8)) };
  let exp_tail = item.tag ^ 0x5A;
  if got_head != item.tag || got_tail != exp_tail {
    // Reject corruption BEFORE calling foreign grow_zeroed/shrink and free the original block.
    // SAFETY: `item.ptr` is live with `old_layout`.
    unsafe { target.dealloc(item.ptr, old_layout) };
    return Err(format!(
      "W6a foreign-realloc tag corruption rejected before resize: sz={} got=({got_head:#018x},{got_tail:#018x}) exp=({:#018x},{exp_tail:#018x})",
      item.sz, item.tag
    ));
  }

  let new_sz = if item.sz <= 2048 {
    item.sz * 2
  } else {
    (item.sz / 2) & !7
  };
  let new_layout = Layout::from_size_align(new_sz, 8).unwrap();
  let resized = if new_sz > item.sz {
    // SAFETY: `item.ptr` is live with `old_layout` and `new_sz > item.sz`.
    let blk = unsafe { target.grow_zeroed(item.ptr, old_layout, new_layout) }.map_err(|_| {
      // SAFETY: Whole-block preservation guarantees original block remains live on failure.
      unsafe { target.dealloc(item.ptr, old_layout) };
      format!("W6a foreign grow_zeroed failed ({} -> {new_sz})", item.sz)
    })?;
    let p = blk.cast::<u8>();
    // SAFETY: Verify preserved prefix and zeroed grown tail.
    let (h2, t2, z_first, z_last) = unsafe {
      (
        read_u64(p, 0),
        read_u64(p, item.sz - 8),
        read_u64(p, item.sz),
        read_u64(p, new_sz - 8),
      )
    };
    if h2 != item.tag || t2 != exp_tail || z_first != 0 || z_last != 0 {
      // SAFETY: `p` is live with `new_layout`.
      unsafe { target.dealloc(p, new_layout) };
      return Err(format!(
        "W6a foreign grow_zeroed verification failed ({} -> {new_sz})",
        item.sz
      ));
    }
    if FULL_ZERO_VERIFY {
      // SAFETY: Exclusive ownership of full `[item.sz..blk.len())` returned slice.
      let tail =
        unsafe { core::slice::from_raw_parts(p.byte_add(item.sz).as_ptr(), blk.len() - item.sz) };
      if tail.iter().any(|&b| b != 0) {
        // SAFETY: `p` is live with `new_layout`.
        unsafe { target.dealloc(p, new_layout) };
        return Err(format!(
          "W6a foreign grow_zeroed full-tail zero check failed ({} -> {})",
          item.sz,
          blk.len()
        ));
      }
    }
    p
  } else {
    // SAFETY: `item.ptr` is live with `old_layout` and `new_sz < item.sz`.
    let blk = unsafe { target.shrink(item.ptr, old_layout, new_layout) }.map_err(|_| {
      // SAFETY: Whole-block preservation guarantees original block remains live on failure.
      unsafe { target.dealloc(item.ptr, old_layout) };
      format!("W6a foreign shrink failed ({} -> {new_sz})", item.sz)
    })?;
    let p = blk.cast::<u8>();
    // SAFETY: Verify preserved head tag.
    if unsafe { read_u64(p, 0) } != item.tag {
      // SAFETY: `p` is live with `new_layout`.
      unsafe { target.dealloc(p, new_layout) };
      return Err(format!(
        "W6a foreign shrink head mismatch ({} -> {new_sz})",
        item.sz
      ));
    }
    p
  };

  let new_tag = item.tag ^ (new_sz as u64);
  // SAFETY: `resized` is live with `new_sz >= 16`.
  let got_new = unsafe {
    write_u64(resized, new_sz - 8, new_tag);
    black_box(read_u64(resized, new_sz - 8))
  };
  // SAFETY: `resized` is live with `new_layout`.
  unsafe { target.dealloc(resized, new_layout) };
  if got_new != new_tag {
    return Err("W6a foreign realloc tail writeback mismatch".to_string());
  }
  *acc_realloc = fold(*acc_realloc, new_tag);
  Ok(())
}

struct ParkState {
  active: bool,
  shutdown: bool,
  parked_workers: usize,
}

struct WorkerShared<T: W6Target> {
  target: Arc<T>,
  num_threads: usize,
  rings_free: Vec<SpscRing<RING_FREE_CAP>>,
  rings_realloc: Vec<SpscRing<RING_REALLOC_CAP>>,
  phase_barrier: SpinBarrier,
  park_mu: Mutex<ParkState>,
  park_cv: Condvar,
  ready_workers: Pad<AtomicUsize>,
  start_gen: Pad<AtomicU64>,
  done_workers: Pad<AtomicUsize>,
  want_park: AtomicBool,
  shutdown: AtomicBool,
  corrupt_first_realloc: AtomicBool,
  full_zero_verify: AtomicBool,
  accs: Vec<[Pad<AtomicU64>; 3]>,
  first_err: Mutex<Option<String>>,
}

struct W6Runner<T: W6Target + 'static> {
  shared: Arc<WorkerShared<T>>,
  workers: Vec<thread::JoinHandle<()>>,
  main_anchors: Vec<W6Item>,
  main_local_buf: VecDeque<W6Item>,
  active: bool,
}

impl<T: W6Target + 'static> W6Runner<T> {
  fn new(target: Arc<T>, num_threads: usize) -> Self {
    assert!(num_threads >= 1);
    let bg = num_threads - 1;
    let mut rings_free = Vec::with_capacity(num_threads);
    let mut rings_realloc = Vec::with_capacity(num_threads);
    let mut accs = Vec::with_capacity(num_threads);
    for _ in 0..num_threads {
      rings_free.push(SpscRing::new());
      rings_realloc.push(SpscRing::new());
      accs.push([
        Pad(AtomicU64::new(0)),
        Pad(AtomicU64::new(0)),
        Pad(AtomicU64::new(0)),
      ]);
    }
    let shared = Arc::new(WorkerShared {
      target,
      num_threads,
      rings_free,
      rings_realloc,
      phase_barrier: SpinBarrier::new(num_threads),
      park_mu: Mutex::new(ParkState {
        active: false,
        shutdown: false,
        parked_workers: 0,
      }),
      park_cv: Condvar::new(),
      ready_workers: Pad(AtomicUsize::new(0)),
      start_gen: Pad(AtomicU64::new(0)),
      done_workers: Pad(AtomicUsize::new(0)),
      want_park: AtomicBool::new(true),
      shutdown: AtomicBool::new(false),
      corrupt_first_realloc: AtomicBool::new(false),
      full_zero_verify: AtomicBool::new(false),
      accs,
      first_err: Mutex::new(None),
    });

    // Main thread executes `tid = 0`; spawn only `num_threads - 1` background workers so
    // `W6a` (4T) uses exactly 4 runnable threads on a 4-vCPU runner with zero oversubscription.
    let mut workers = Vec::with_capacity(bg);
    for tid in 1..num_threads {
      let sh = Arc::clone(&shared);
      workers.push(thread::spawn(move || {
        let mut anchors: Vec<W6Item> = Vec::with_capacity(W6A_ANCHORS);
        let mut local_buf: VecDeque<W6Item> = VecDeque::with_capacity(W6A_LOCAL_CAP);
        let mut seen_gen = 0u64;

        loop {
          // Park in kernel condvar between half-blocks (0% CPU while the other runner executes).
          {
            let mut st = sh.park_mu.lock().unwrap();
            st.parked_workers += 1;
            if st.parked_workers == bg {
              sh.park_cv.notify_all();
            }
            while !st.active && !st.shutdown {
              st = sh.park_cv.wait(st).unwrap();
            }
            st.parked_workers -= 1;
            if st.shutdown {
              return;
            }
          }
          sh.ready_workers.0.fetch_add(1, Ordering::Release);

          // Hot spin-dispatch loop for all iterations inside one half-block.
          loop {
            let mut spins = 0u32;
            let mut go_park = false;
            loop {
              if sh.shutdown.load(Ordering::Acquire) {
                return;
              }
              let g = sh.start_gen.0.load(Ordering::Acquire);
              if g != seen_gen {
                seen_gen = g;
                break;
              }
              if sh.want_park.load(Ordering::Acquire) {
                go_park = true;
                break;
              }
              if spins < 8192 {
                core::hint::spin_loop();
                spins += 1;
              } else {
                thread::yield_now();
              }
            }
            if go_park {
              break;
            }

            let corrupt = sh.corrupt_first_realloc.load(Ordering::Relaxed);
            let full_zero = sh.full_zero_verify.load(Ordering::Relaxed);
            let res = if full_zero {
              run_worker_iter::<T, true>(&sh, tid, corrupt, &mut anchors, &mut local_buf)
            } else {
              run_worker_iter::<T, false>(&sh, tid, corrupt, &mut anchors, &mut local_buf)
            };
            match res {
              Ok((acc_l, acc_f, acc_r)) => {
                sh.accs[tid][0].0.store(acc_l, Ordering::Relaxed);
                sh.accs[tid][1].0.store(acc_f, Ordering::Relaxed);
                sh.accs[tid][2].0.store(acc_r, Ordering::Relaxed);
              }
              Err(msg) => {
                let mut slot = sh.first_err.lock().unwrap();
                if slot.is_none() {
                  *slot = Some(msg);
                }
              }
            }
            sh.done_workers.0.fetch_add(1, Ordering::Release);
          }
        }
      }));
    }

    if bg > 0 {
      let mut st = shared.park_mu.lock().unwrap();
      while st.parked_workers < bg {
        st = shared.park_cv.wait(st).unwrap();
      }
    }

    Self {
      shared,
      workers,
      main_anchors: Vec::with_capacity(W6A_ANCHORS),
      main_local_buf: VecDeque::with_capacity(W6A_LOCAL_CAP),
      active: false,
    }
  }

  fn activate(&mut self) {
    if self.active {
      return;
    }
    let bg = self.shared.num_threads - 1;
    if bg > 0 {
      self.shared.ready_workers.0.store(0, Ordering::Relaxed);
      self.shared.want_park.store(false, Ordering::Release);
      {
        let mut st = self.shared.park_mu.lock().unwrap();
        st.active = true;
        self.shared.park_cv.notify_all();
      }
      let mut spins = 0u32;
      while self.shared.ready_workers.0.load(Ordering::Acquire) < bg {
        if spins < 8192 {
          core::hint::spin_loop();
          spins += 1;
        } else {
          thread::yield_now();
        }
      }
    }
    self.active = true;
  }

  fn park(&mut self) {
    if !self.active {
      return;
    }
    let bg = self.shared.num_threads - 1;
    if bg > 0 {
      {
        let mut st = self.shared.park_mu.lock().unwrap();
        st.active = false;
      }
      self.shared.want_park.store(true, Ordering::Release);
      let mut st = self.shared.park_mu.lock().unwrap();
      while st.parked_workers < bg {
        st = self.shared.park_cv.wait(st).unwrap();
      }
    }
    self.active = false;
  }

  fn run_iter_active(
    &mut self,
    corrupt_first_realloc: bool,
    full_zero_verify: bool,
  ) -> Result<u64, String> {
    debug_assert!(self.active);
    let bg = self.shared.num_threads - 1;
    if let Ok(mut e) = self.shared.first_err.lock() {
      *e = None;
    }
    self
      .shared
      .corrupt_first_realloc
      .store(corrupt_first_realloc, Ordering::Relaxed);
    self
      .shared
      .full_zero_verify
      .store(full_zero_verify, Ordering::Relaxed);
    self.shared.phase_barrier.reset();
    self.shared.done_workers.0.store(0, Ordering::Relaxed);
    if bg > 0 {
      self.shared.start_gen.0.fetch_add(1, Ordering::Release);
    }

    let main_res = if full_zero_verify {
      run_worker_iter::<T, true>(
        &self.shared,
        0,
        corrupt_first_realloc,
        &mut self.main_anchors,
        &mut self.main_local_buf,
      )
    } else {
      run_worker_iter::<T, false>(
        &self.shared,
        0,
        corrupt_first_realloc,
        &mut self.main_anchors,
        &mut self.main_local_buf,
      )
    };
    match main_res {
      Ok((acc_l, acc_f, acc_r)) => {
        self.shared.accs[0][0].0.store(acc_l, Ordering::Relaxed);
        self.shared.accs[0][1].0.store(acc_f, Ordering::Relaxed);
        self.shared.accs[0][2].0.store(acc_r, Ordering::Relaxed);
      }
      Err(msg) => {
        let mut slot = self.shared.first_err.lock().unwrap();
        if slot.is_none() {
          *slot = Some(msg);
        }
      }
    }

    if bg > 0 {
      let mut spins = 0u32;
      while self.shared.done_workers.0.load(Ordering::Acquire) < bg {
        if spins < 8192 {
          core::hint::spin_loop();
          spins += 1;
        } else {
          thread::yield_now();
        }
      }
    }

    if let Some(err) = self.shared.first_err.lock().unwrap().take() {
      return Err(err);
    }

    let mut acc = W6_ACC_INIT;
    for accs in self.shared.accs.iter().take(self.shared.num_threads) {
      for phase in accs {
        acc = fold(acc, phase.0.load(Ordering::Relaxed));
      }
    }
    Ok(acc)
  }

  fn run_iter(
    &mut self,
    corrupt_first_realloc: bool,
    full_zero_verify: bool,
  ) -> Result<u64, String> {
    let was_active = self.active;
    if !was_active {
      self.activate();
    }
    let res = self.run_iter_active(corrupt_first_realloc, full_zero_verify);
    if !was_active {
      self.park();
    }
    res
  }
}

impl<T: W6Target + 'static> Drop for W6Runner<T> {
  fn drop(&mut self) {
    {
      let mut st = self.shared.park_mu.lock().unwrap();
      st.shutdown = true;
      st.active = true;
      self.shared.shutdown.store(true, Ordering::Release);
      self.shared.park_cv.notify_all();
    }
    for h in self.workers.drain(..) {
      let _ = h.join();
    }
  }
}

fn run_worker_iter<T: W6Target, const FULL_ZERO: bool>(
  sh: &WorkerShared<T>,
  tid: usize,
  corrupt_first_realloc: bool,
  anchors: &mut Vec<W6Item>,
  local_buf: &mut VecDeque<W6Item>,
) -> Result<(u64, u64, u64), String> {
  let target = &*sh.target;
  let n = sh.num_threads;
  let free_in = &sh.rings_free[(tid + n - 1) % n];
  let realloc_in = &sh.rings_realloc[(tid + n - (2 % n)) % n];
  let free_out = &sh.rings_free[tid];
  let realloc_out = &sh.rings_realloc[tid];

  let mut rng = SplitMix64::new(W6_SEED ^ ((tid as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
  let mut acc_local = W6_ACC_INIT ^ (tid as u64);
  let mut acc_free = W6_ACC_INIT ^ ((tid + 0x10) as u64);
  let mut acc_realloc = W6_ACC_INIT ^ ((tid + 0x20) as u64);
  anchors.clear();
  local_buf.clear();

  let mut first_err: Option<String> = None;
  let mut record_err = |res: Result<(), String>| {
    if let Err(e) = res
      && first_err.is_none()
    {
      first_err = Some(e);
    }
  };

  // Phase 0: 128 long-lived anchor allocations.
  for _ in 0..W6A_ANCHORS {
    let sz = log_uniform(rng.next(), 4);
    let tag = rng.next();
    let layout = Layout::from_size_align(sz, 8).unwrap();
    let blk = match target.alloc(layout) {
      Ok(b) => b,
      Err(_) => {
        sh.phase_barrier.abort();
        return Err(format!("W6a anchor alloc failed on tid={tid} sz={sz}"));
      }
    };
    let ptr = blk.cast::<u8>();
    // SAFETY: `ptr` is live with `sz >= 16` aligned to 8.
    unsafe {
      write_u64(ptr, 0, tag);
      write_u64(ptr, sz - 8, tag ^ 0xA5);
    }
    anchors.push(W6Item { ptr, sz, tag });
  }

  // Phase 1: 4,096 mixed local / remote-free / foreign-realloc steps.
  for step in 0..W6A_STEPS {
    let sz = log_uniform(rng.next(), 4);
    let tag = rng.next();
    let layout = Layout::from_size_align(sz, 8).unwrap();
    let blk = match target.alloc(layout) {
      Ok(b) => b,
      Err(_) => {
        sh.phase_barrier.abort();
        return Err(format!(
          "W6a step alloc failed on tid={tid} step={step} sz={sz}"
        ));
      }
    };
    let ptr = blk.cast::<u8>();
    let mut tail_tag = tag ^ 0x5A;
    if corrupt_first_realloc && tid == 0 && step == 3 {
      tail_tag ^= 1;
    }
    // SAFETY: `ptr` is live with `sz >= 16` aligned to 8.
    unsafe {
      write_u64(ptr, 0, tag);
      write_u64(ptr, sz - 8, tail_tag);
    }
    let item = W6Item { ptr, sz, tag };

    match step & 3 {
      0 => {
        local_buf.push_back(item);
        if local_buf.len() == W6A_LOCAL_CAP
          && let Some(old) = local_buf.pop_front()
        {
          let old_layout = Layout::from_size_align(old.sz, 8).unwrap();
          // SAFETY: `old.ptr` is live with `old.sz >= 16`.
          let (gh, gt) = unsafe { (read_u64(old.ptr, 0), read_u64(old.ptr, old.sz - 8)) };
          // SAFETY: `old.ptr` is live with `old_layout`.
          unsafe { target.dealloc(old.ptr, old_layout) };
          if gh != old.tag || gt != (old.tag ^ 0x5A) {
            record_err(Err(format!(
              "W6a local tag mismatch on tid={tid} sz={}",
              old.sz
            )));
          } else {
            acc_local = fold(acc_local, old.tag);
          }
        }
      }
      1 | 2 => {
        let mut pending = item;
        while let Err(ret) = free_out.try_push(pending) {
          pending = ret;
          if let Some(in_item) = free_in.try_pop() {
            record_err(process_free_item(target, in_item, &mut acc_free));
          } else {
            core::hint::spin_loop();
          }
        }
      }
      _ => {
        let mut pending = item;
        while let Err(ret) = realloc_out.try_push(pending) {
          pending = ret;
          if let Some(in_item) = realloc_in.try_pop() {
            record_err(process_realloc_item::<T, FULL_ZERO>(
              target,
              in_item,
              &mut acc_realloc,
            ));
          } else {
            core::hint::spin_loop();
          }
        }
      }
    }

    for _ in 0..4 {
      let Some(in_item) = free_in.try_pop() else {
        break;
      };
      record_err(process_free_item(target, in_item, &mut acc_free));
    }
    for _ in 0..2 {
      let Some(in_item) = realloc_in.try_pop() else {
        break;
      };
      record_err(process_realloc_item::<T, FULL_ZERO>(
        target,
        in_item,
        &mut acc_realloc,
      ));
    }
  }

  // Phase 2: Barrier + deterministic FIFO drain order.
  sh.phase_barrier.wait();

  while let Some(in_item) = free_in.try_pop() {
    record_err(process_free_item(target, in_item, &mut acc_free));
  }
  while let Some(in_item) = realloc_in.try_pop() {
    record_err(process_realloc_item::<T, FULL_ZERO>(
      target,
      in_item,
      &mut acc_realloc,
    ));
  }
  while let Some(old) = local_buf.pop_front() {
    let old_layout = Layout::from_size_align(old.sz, 8).unwrap();
    // SAFETY: `old.ptr` is live with `old.sz >= 16`.
    let (gh, gt) = unsafe { (read_u64(old.ptr, 0), read_u64(old.ptr, old.sz - 8)) };
    // SAFETY: `old.ptr` is live with `old_layout`.
    unsafe { target.dealloc(old.ptr, old_layout) };
    if gh != old.tag || gt != (old.tag ^ 0x5A) {
      record_err(Err(format!(
        "W6a Phase 2 local tag mismatch on tid={tid} sz={}",
        old.sz
      )));
    } else {
      acc_local = fold(acc_local, old.tag);
    }
  }
  for anchor in anchors.drain(..) {
    let old_layout = Layout::from_size_align(anchor.sz, 8).unwrap();
    // SAFETY: `anchor.ptr` is live with `anchor.sz >= 16`.
    let (gh, gt) = unsafe { (read_u64(anchor.ptr, 0), read_u64(anchor.ptr, anchor.sz - 8)) };
    // SAFETY: `anchor.ptr` is live with `old_layout`.
    unsafe { target.dealloc(anchor.ptr, old_layout) };
    if gh != anchor.tag || gt != (anchor.tag ^ 0xA5) {
      record_err(Err(format!(
        "W6a anchor tag mismatch on tid={tid} sz={}",
        anchor.sz
      )));
    } else {
      acc_local = fold(acc_local, anchor.tag ^ 0xA5);
    }
  }

  if let Some(err) = first_err {
    return Err(err);
  }
  Ok((acc_local, acc_free, acc_realloc))
}

fn w6_options() -> Options {
  Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(W6_POOL_BYTES),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(1024 * 1024))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4 * 1024 * 1024)
        .with_huge_direct_threshold(1024 * 1024),
    )
    .with_sync(SyncOptions::new().with_max_shards(32))
}

fn time_half_block<T: W6Target + 'static>(runner: &mut W6Runner<T>, samples: usize) -> Vec<f64> {
  runner.activate();
  let warm = black_box(
    runner
      .run_iter_active(false, false)
      .expect("W6a warmup iter"),
  );
  debug_assert_eq!(warm, W6A_REF_CHECKSUM);
  let mut ns_per_op = Vec::with_capacity(samples);
  for _ in 0..samples {
    let t0 = Instant::now();
    let cks = black_box(
      runner
        .run_iter_active(false, false)
        .expect("W6a timed iter"),
    );
    let dt = t0.elapsed().as_nanos() as f64;
    debug_assert_eq!(cks, W6A_REF_CHECKSUM);
    ns_per_op.push(dt / W6A_OPS_PER_ITER);
  }
  runner.park();
  ns_per_op
}

fn push_f64_array(out: &mut String, vals: &[f64]) {
  out.push('[');
  for (i, &v) in vals.iter().enumerate() {
    if i > 0 {
      out.push(',');
    }
    out.push_str(&format!("{v:.6}"));
  }
  out.push(']');
}

fn run_abba_for<R: W6Target + 'static>(
  rarena: Arc<R>,
  contender: &str,
  max_blocks: usize,
  samples: usize,
  check_clean: impl FnOnce(&R),
) {
  let mut rarena_runner = W6Runner::new(Arc::clone(&rarena), W6A_THREADS);
  let mut sys_runner =
    (contender == "system").then(|| W6Runner::new(Arc::new(SystemTarget), W6A_THREADS));
  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  let mut mi_runner =
    (contender == "mimalloc3").then(|| W6Runner::new(Arc::new(MimallocTarget), W6A_THREADS));
  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  let mut je_runner =
    (contender == "jemalloc").then(|| W6Runner::new(Arc::new(JemallocTarget), W6A_THREADS));

  rarena_runner.activate();
  for _ in 0..5 {
    assert_eq!(
      rarena_runner.run_iter_active(false, false).unwrap(),
      W6A_REF_CHECKSUM
    );
  }
  rarena_runner.park();

  match contender {
    "system" => {
      let r = sys_runner.as_mut().unwrap();
      r.activate();
      for _ in 0..5 {
        assert_eq!(r.run_iter_active(false, false).unwrap(), W6A_REF_CHECKSUM);
      }
      r.park();
    }
    #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
    "mimalloc3" => {
      let r = mi_runner.as_mut().unwrap();
      r.activate();
      for _ in 0..5 {
        assert_eq!(r.run_iter_active(false, false).unwrap(), W6A_REF_CHECKSUM);
      }
      r.park();
    }
    #[cfg(all(
      not(miri),
      unix,
      not(target_family = "wasm"),
      not(target_os = "android")
    ))]
    "jemalloc" => {
      let r = je_runner.as_mut().unwrap();
      r.activate();
      for _ in 0..5 {
        assert_eq!(r.run_iter_active(false, false).unwrap(), W6A_REF_CHECKSUM);
      }
      r.park();
    }
    other => panic!("unsupported W6 contender: {other}"),
  }

  let mut json = String::new();
  json.push_str(&format!(
    "{{\"checksum\":\"{W6A_REF_CHECKSUM:#018X}\",\"blocks\":["
  ));

  for blk in 0..max_blocks {
    if blk > 0 {
      json.push(',');
    }
    let a1 = time_half_block(&mut rarena_runner, samples);
    let (b1, b2) = match contender {
      "system" => {
        let r = sys_runner.as_mut().unwrap();
        (time_half_block(r, samples), time_half_block(r, samples))
      }
      #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
      "mimalloc3" => {
        let r = mi_runner.as_mut().unwrap();
        (time_half_block(r, samples), time_half_block(r, samples))
      }
      #[cfg(all(
        not(miri),
        unix,
        not(target_family = "wasm"),
        not(target_os = "android")
      ))]
      "jemalloc" => {
        let r = je_runner.as_mut().unwrap();
        (time_half_block(r, samples), time_half_block(r, samples))
      }
      other => panic!("unsupported W6 contender: {other}"),
    };
    let a2 = time_half_block(&mut rarena_runner, samples);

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
  drop(rarena_runner);
  drop(sys_runner);
  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  drop(mi_runner);
  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  drop(je_runner);

  check_clean(&rarena);
  println!("{json}");
}

// Single-thread SyncHybrid hot workload for deterministic Callgrind 0-Ir NoMetrics parity.
pub struct StEntry {
  ptr: NonNull<u8>,
  layout: Layout,
  tag: u64,
}

fn run_single_thread_sync_hybrid<C: Config>(
  arena: &SyncArena<'static, C>,
  buf: &mut VecDeque<StEntry>,
) -> u64 {
  let mut rng = SplitMix64::new(W6_SEED);
  let mut acc = W6_ACC_INIT;
  buf.clear();
  for step in 0..1_000usize {
    let sz = log_uniform(rng.next(), 4);
    let tag = rng.next();
    let layout = Layout::from_size_align(sz, 8).unwrap();
    let blk = arena.allocate(layout).expect("st sync_hybrid alloc");
    let ptr = blk.cast::<u8>();
    // SAFETY: `ptr` is live with `sz >= 16` aligned to 8.
    unsafe {
      write_u64(ptr, 0, tag);
      write_u64(ptr, sz - 8, tag ^ 0x5A);
    }
    buf.push_back(StEntry { ptr, layout, tag });
    if (buf.len() == 64 || (step & 3) == 3)
      && let Some(old) = buf.pop_front()
    {
      // SAFETY: `old.ptr` is live with `old.layout`.
      let got = unsafe { read_u64(old.ptr, 0) };
      assert_eq!(got, old.tag);
      acc = fold(acc, old.tag);
      // SAFETY: `old.ptr` is live with `old.layout`.
      unsafe { arena.deallocate(old.ptr, old.layout) };
    }
  }
  while let Some(old) = buf.pop_front() {
    // SAFETY: `old.ptr` is live with `old.layout`.
    let got = unsafe { read_u64(old.ptr, 0) };
    assert_eq!(got, old.tag);
    acc = fold(acc, old.tag);
    // SAFETY: `old.ptr` is live with `old.layout`.
    unsafe { arena.deallocate(old.ptr, old.layout) };
  }
  acc
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w6_sync_hybrid_hot_nometrics(
  arena: &SyncHybridArena<'static>,
  buf: &mut VecDeque<StEntry>,
) -> u64 {
  run_single_thread_sync_hybrid(arena, buf)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn rarena_w6_sync_hybrid_hot_detailed(
  arena: &SyncArena<'static, Detailed<Hybrid>>,
  buf: &mut VecDeque<StEntry>,
) -> u64 {
  run_single_thread_sync_hybrid(arena, buf)
}

fn run_callgrind_sync_hybrid(detailed: bool) {
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(16 * 1024 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
    .with_tlsf(TlsfOptions::new().with_span_size(256 * 1024))
    .with_sync(SyncOptions::new().with_max_shards(4));
  let mut buf = VecDeque::with_capacity(64);
  if detailed {
    let arena = SyncArena::<Detailed<Hybrid>>::try_new(opts).expect("detailed sync_hybrid");
    // Warm up TLS shard binding once outside toggled hot loop.
    let warm = arena
      .allocate(Layout::from_size_align(64, 8).unwrap())
      .unwrap();
    // SAFETY: `warm` is live with 64 B.
    unsafe { arena.deallocate(warm.cast(), Layout::from_size_align(64, 8).unwrap()) };
    let cks = black_box(rarena_w6_sync_hybrid_hot_detailed(&arena, &mut buf));
    assert_ne!(cks, 0);
    println!(
      "counted {} allocations",
      arena.stats().metrics().unwrap().alloc_count()
    );
  } else {
    let arena = SyncHybridArena::try_new(opts).expect("nometrics sync_hybrid");
    let warm = arena
      .allocate(Layout::from_size_align(64, 8).unwrap())
      .unwrap();
    // SAFETY: `warm` is live with 64 B.
    unsafe { arena.deallocate(warm.cast(), Layout::from_size_align(64, 8).unwrap()) };
    let cks = black_box(rarena_w6_sync_hybrid_hot_nometrics(&arena, &mut buf));
    assert_ne!(cks, 0);
  }
}

#[cfg(target_os = "linux")]
fn read_linux_vm_hwm_kb() -> Option<usize> {
  let status = std::fs::read_to_string("/proc/self/status").ok()?;
  for line in status.lines() {
    if let Some(rest) = line.strip_prefix("VmHWM:") {
      return rest.split_whitespace().next()?.parse().ok();
    }
  }
  None
}

fn run_scaling_report() {
  println!("## W6a Multi-Thread Scaling & Telemetry (Informational)");
  println!();
  println!(
    "| Threads | Allocator | Throughput (Mops/s) | Median (us) | p99 (us) | Scavenges | Overflows |"
  );
  println!("| :---: | :--- | ---: | ---: | ---: | ---: | ---: |");
  let iters = 25usize;
  for &t in &[1usize, 2, 4, 8] {
    let ops = (t * (W6A_ANCHORS + W6A_STEPS + W6A_STEPS / 4)) as f64;
    let arena = Arc::new(SyncHybridArena::try_new(w6_options()).unwrap());
    let mut runner = W6Runner::new(Arc::clone(&arena), t);
    runner.activate();
    let _ = runner.run_iter_active(false, false).unwrap();
    let mut times_us = Vec::with_capacity(iters);
    for _ in 0..iters {
      let t0 = Instant::now();
      let _ = black_box(runner.run_iter_active(false, false).unwrap());
      times_us.push(t0.elapsed().as_secs_f64() * 1e6);
    }
    runner.park();
    times_us.sort_by(|a, b| a.total_cmp(b));
    let med = times_us[iters / 2];
    let p99 = times_us[(iters * 99) / 100];
    let mops = ops / med;
    let diag = arena.take_diagnostics();
    println!(
      "| {t} | `SyncHybrid` | {mops:.2} | {med:.1} | {p99:.1} | {} | {} |",
      diag.scavenge_calls(),
      diag.shard_overflow_events()
    );
    drop(runner);
    assert_eq!(arena.stats().region_live_allocs(), 0);
  }
  #[cfg(target_os = "linux")]
  if let Some(hwm) = read_linux_vm_hwm_kb() {
    println!();
    println!("Process peak RSS (`VmHWM`): {hwm} KiB");
  }
}

/// Measures frees from other threads: one thread allocates, and `threads` free its blocks. So all of
/// them give their blocks to the same shard.
///
/// Returns how long each round took, in microseconds. In a round, each thread frees
/// `REMOTE_FREES` blocks, and the owner allocates those of the next round.
fn time_remote_frees(threads: usize, rounds: usize) -> Vec<f64> {
  let layout = Layout::from_size_align(64, 8).unwrap();
  let arena = SyncHybridArena::try_new(w6_options()).unwrap();
  let tables = [(); 2].map(|()| {
    (0..threads * REMOTE_FREES)
      .map(|_| AtomicPtr::new(core::ptr::null_mut()))
      .collect::<Vec<AtomicPtr<u8>>>()
  });
  let fill = |table: &[AtomicPtr<u8>]| {
    for block in table {
      block.store(
        arena.allocate(layout).unwrap().cast().as_ptr(),
        Ordering::Relaxed,
      );
    }
  };
  let free = |table: &[AtomicPtr<u8>]| {
    for block in table {
      let block = NonNull::new(block.load(Ordering::Relaxed)).unwrap();
      // SAFETY: `fill` allocated the block, and each part of a table is freed once.
      unsafe { arena.deallocate(block, layout) };
    }
  };

  // The barrier orders what the threads write to the tables and read from them.
  let barrier = Barrier::new(threads + 1);
  let mut times_us = Vec::with_capacity(rounds);
  fill(&tables[0]);
  thread::scope(|scope| {
    for part in 0..threads {
      let (tables, barrier, free) = (&tables, &barrier, &free);
      scope.spawn(move || {
        for round in 0..rounds {
          barrier.wait();
          free(&tables[round % 2][part * REMOTE_FREES..][..REMOTE_FREES]);
          barrier.wait();
        }
      });
    }
    for round in 0..rounds {
      barrier.wait();
      let start = Instant::now();
      fill(&tables[(round + 1) % 2]);
      barrier.wait();
      times_us.push(start.elapsed().as_secs_f64() * 1e6);
    }
  });
  free(&tables[rounds % 2]);
  assert_eq!(arena.stats().region_live_allocs(), 0);
  times_us
}

fn run_remote_free_report() {
  println!("## Frees from other threads into one shard (Informational)");
  println!();
  println!("| Threads that free | Median (ns per free) | p99 (ns per free) |");
  println!("| ---: | ---: | ---: |");
  for threads in [1, 3, 31] {
    let mut times = time_remote_frees(threads, 100);
    times.sort_by(|a, b| a.total_cmp(b));
    let per_free = 1e3 / (threads * REMOTE_FREES) as f64;
    println!(
      "| {threads} | {:.1} | {:.1} |",
      times[times.len() / 2] * per_free,
      times[times.len() * 99 / 100] * per_free
    );
  }
}

/// Measures a full arena whose threads each keep a cache in it: every allocation is refused, then the
/// thread drops its oldest block and tries again.
///
/// Returns how long each refusal took, how long all threads took together for `REFUSALS` each, both in
/// microseconds, and how often they looked through all shards.
fn time_refusals(threads: usize) -> (Vec<f64>, f64, u64) {
  let layout = Layout::from_size_align(1024, 8).unwrap();
  let memory = MemoryOptions::new()
    .with_backing(BackingKind::AnonymousMmap)
    .with_virtual_capacity(64 * 1024 * 1024);
  let arena = SyncHybridArena::try_new(w6_options().with_memory(memory)).unwrap();
  let allocate = || arena.allocate(layout).ok().map(NonNull::cast::<u8>);
  let free = |block: NonNull<u8>| {
    // SAFETY: The thread that calls this has allocated the block, and drops it from its cache.
    unsafe { arena.deallocate(block, layout) };
  };

  let barrier = Barrier::new(threads + 1);
  thread::scope(|scope| {
    let run = || {
      // A share for each thread first, and then whatever they get.
      let mut cache: VecDeque<_> = (0..1_024).map(|_| allocate().unwrap()).collect();
      barrier.wait();
      cache.extend(core::iter::from_fn(allocate));
      barrier.wait();

      barrier.wait();
      let mut times_us = Vec::with_capacity(REFUSALS);
      for _ in 0..REFUSALS {
        let start = Instant::now();
        let block = allocate();
        times_us.push(start.elapsed().as_secs_f64() * 1e6);
        cache.extend(block);
        free(cache.pop_front().unwrap());
        cache.push_back(allocate().unwrap());
      }
      barrier.wait();
      cache.into_iter().for_each(free);
      times_us
    };
    let workers: Vec<_> = (0..threads).map(|_| scope.spawn(run)).collect();
    barrier.wait();
    barrier.wait();
    let _ = arena.take_diagnostics();
    barrier.wait();
    let start = Instant::now();
    barrier.wait();
    let total_us = start.elapsed().as_secs_f64() * 1e6;
    let diagnostics = arena.take_diagnostics();
    let times_us = workers.into_iter().flat_map(|w| w.join().unwrap());
    let times_us: Vec<f64> = times_us.collect();
    assert_eq!(diagnostics.oom_events(), times_us.len() as u64);
    (times_us, total_us, diagnostics.scavenge_calls())
  })
}

fn run_refusal_report() {
  println!("## A full arena whose threads drop a block after each refusal (Informational)");
  println!();
  println!(
    "| Threads | Requests per ms | Refusal, median (us) | Refusal, p99 (us) | Passes per refusal |"
  );
  println!("| ---: | ---: | ---: | ---: | ---: |");
  for threads in [1, 4, 32] {
    let (mut times, total, passes) = time_refusals(threads);
    times.sort_by(|a, b| a.total_cmp(b));
    println!(
      "| {threads} | {:.0} | {:.2} | {:.2} | {:.3} |",
      times.len() as f64 / total * 1e3,
      times[times.len() / 2],
      times[times.len() * 99 / 100],
      passes as f64 / times.len() as f64
    );
  }
}

fn run_w6b_churn() {
  let t0 = Instant::now();
  let opts = Options::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AnonymousMmap)
        .with_virtual_capacity(64 * 1024 * 1024),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(64 * 1024))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(256 * 1024)
        .with_huge_direct_threshold(1024 * 1024),
    )
    .with_sync(
      SyncOptions::new()
        .with_max_shards(8)
        .with_scavenge_on_oom(true),
    );

  let arena = SyncHybridArena::try_new(opts).expect("W6b SyncHybrid");
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l4k = Layout::from_size_align(4096, 8).unwrap();

  // 1. 64 waves x 8 short-lived threads = 512 worker lifetimes.
  for _ in 0..64 {
    thread::scope(|s| {
      let mut handles = Vec::with_capacity(8);
      for _ in 0..8 {
        let a = &arena;
        handles.push(s.spawn(move || {
          let p1 = a.allocate(l64).unwrap();
          let p2 = a.allocate(l4k).unwrap();
          let ep = a.epoch().allocate(l64).unwrap();
          // SAFETY: All three allocations are live with their layouts.
          unsafe {
            a.deallocate(p1.cast(), l64);
            a.deallocate(p2.cast(), l4k);
            a.deallocate(ep.cast(), l64);
          }
        }));
      }
      for h in handles {
        h.join().unwrap();
      }
    });
  }

  // 2. Oversubscribed wave: 32 simultaneous threads > max_shards = 8.
  let bar = Barrier::new(32);
  thread::scope(|s| {
    let mut handles = Vec::with_capacity(32);
    for _ in 0..32 {
      let a = &arena;
      let b = &bar;
      handles.push(s.spawn(move || {
        let p = a.allocate(l64).unwrap();
        b.wait();
        // SAFETY: `p` is live with `l64`.
        unsafe { a.deallocate(p.cast(), l64) };
      }));
    }
    for h in handles {
      h.join().unwrap();
    }
  });

  let _ = arena.purge(PurgeMode::ToPool);
  let st = arena.stats();
  let sync = st.sync().unwrap();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(sync.active_shards(), 0);
  assert_eq!(sync.abandoned_shards(), 0);
  assert_eq!(sync.free_shards(), 8);

  // 3. Idle-producer remote-free drain & automatic scavenge_on_oom without producer wakeup.
  let handoff: Mutex<Vec<W6Item>> = Mutex::new(Vec::with_capacity(2048));
  let parked = Barrier::new(2);
  let release = AtomicBool::new(false);
  thread::scope(|s| {
    let a = &arena;
    let ho = &handoff;
    let bar = &parked;
    let rel = &release;
    let h = s.spawn(move || {
      let mut items = Vec::with_capacity(2048);
      for i in 0..2048usize {
        let sz = if i % 2 == 0 { 64 } else { 16 * 1024 };
        let l = Layout::from_size_align(sz, 16).unwrap();
        let p = a.allocate(l).unwrap();
        items.push(W6Item {
          ptr: p.cast(),
          sz,
          tag: 0,
        });
      }
      *ho.lock().unwrap() = items;
      bar.wait();
      while !rel.load(Ordering::Acquire) {
        thread::yield_now();
      }
    });

    parked.wait();
    let items = core::mem::take(&mut *handoff.lock().unwrap());
    for item in items {
      let l = Layout::from_size_align(item.sz, 16).unwrap();
      // SAFETY: `item.ptr` came from a live `arena` allocation and is freed once.
      unsafe { arena.deallocate(item.ptr, l) };
    }
    // Near-full-capacity HugeSpan allocation succeeds via automatic scavenge while producer stays idle.
    let big_l = Layout::from_size_align(48 * 1024 * 1024, 64 * 1024).unwrap();
    let big = arena
      .allocate(big_l)
      .expect("W6b idle-producer reclamation must satisfy 48 MiB allocation");
    // SAFETY: `big` is live with `big_l`.
    unsafe { arena.deallocate(big.cast(), big_l) };
    release.store(true, Ordering::Release);
    h.join().unwrap();
  });

  let _ = arena.purge(PurgeMode::ToPool);
  let st2 = arena.stats();
  assert_eq!(st2.region_live_allocs(), 0);
  let diag = arena.take_diagnostics();
  let ms = t0.elapsed().as_secs_f64() * 1e3;
  println!(
    "W6b churn & idle-producer reclamation: PASS ({ms:.2} ms, scavenges={}, overflows={})",
    diag.scavenge_calls(),
    diag.shard_overflow_events()
  );
  assert!(arena.try_destroy().is_ok());
}

fn run_verify() {
  // 1. Verify W6a exact checksum across SyncHybrid, SyncSlabTlsf, System, mimalloc3, jemalloc.
  let hyb = Arc::new(SyncHybridArena::try_new(w6_options()).unwrap());
  let mut hyb_runner = W6Runner::new(Arc::clone(&hyb), W6A_THREADS);
  let cks_hyb = hyb_runner.run_iter(false, true).unwrap();
  assert_eq!(
    cks_hyb, W6A_REF_CHECKSUM,
    "SyncHybrid W6a checksum mismatch"
  );
  // Mandatory negative control: flip bit 0 of tid=0's first foreign-realloc tail tag -> MUST reject!
  let neg = hyb_runner.run_iter(true, false);
  assert!(
    neg.is_err(),
    "W6a negative control MUST reject corrupted foreign-realloc tail tag before resize!"
  );
  drop(hyb_runner);
  let st = hyb.stats();
  assert_eq!(st.region_live_allocs(), 0);
  assert_eq!(hyb.take_diagnostics().fallback_events(), 0);

  let stlsf = Arc::new(SyncSlabTlsfArena::try_new(w6_options()).unwrap());
  let mut stlsf_runner = W6Runner::new(Arc::clone(&stlsf), W6A_THREADS);
  assert_eq!(
    stlsf_runner.run_iter(false, true).unwrap(),
    W6A_REF_CHECKSUM
  );
  drop(stlsf_runner);
  assert_eq!(stlsf.stats().region_live_allocs(), 0);

  let mut sys_runner = W6Runner::new(Arc::new(SystemTarget), W6A_THREADS);
  assert_eq!(sys_runner.run_iter(false, true).unwrap(), W6A_REF_CHECKSUM);
  drop(sys_runner);

  #[cfg(all(not(miri), not(target_family = "wasm"), any(unix, windows)))]
  {
    let mut mi_runner = W6Runner::new(Arc::new(MimallocTarget), W6A_THREADS);
    assert_eq!(mi_runner.run_iter(false, true).unwrap(), W6A_REF_CHECKSUM);
    drop(mi_runner);
  }

  #[cfg(all(
    not(miri),
    unix,
    not(target_family = "wasm"),
    not(target_os = "android")
  ))]
  {
    let mut je_runner = W6Runner::new(Arc::new(JemallocTarget), W6A_THREADS);
    assert_eq!(je_runner.run_iter(false, true).unwrap(), W6A_REF_CHECKSUM);
    drop(je_runner);
  }

  run_w6b_churn();
  println!("W6a verify: PASS (checksum={W6A_REF_CHECKSUM:#018X}, negative control rejected)");
}

fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if args.iter().any(|a| a == "--print-nometrics-size") {
    println!("{}", size_of::<SyncHybridArena<'static>>());
    return;
  }
  if args.iter().any(|a| a == "--callgrind-nometrics") {
    run_callgrind_sync_hybrid(false);
    return;
  }
  if args.iter().any(|a| a == "--callgrind-detailed") {
    run_callgrind_sync_hybrid(true);
    return;
  }
  if args.iter().any(|a| a == "--scaling-report") {
    run_scaling_report();
    return;
  }
  if args.iter().any(|a| a == "--remote-free-report") {
    run_remote_free_report();
    return;
  }
  if args.iter().any(|a| a == "--refusal-report") {
    run_refusal_report();
    return;
  }
  if args.iter().any(|a| a == "--w6b-churn") {
    run_w6b_churn();
    return;
  }
  if args.iter().any(|a| a == "--abba-json") {
    let mut contender = String::from("system");
    let mut variant = String::from("sync_hybrid");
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
      "sync_hybrid" => {
        let arena = Arc::new(SyncHybridArena::try_new(w6_options()).unwrap());
        run_abba_for(arena, &contender, max_blocks, samples, |a| {
          assert_eq!(a.stats().region_live_allocs(), 0);
          assert_eq!(a.take_diagnostics().fallback_events(), 0);
        });
      }
      "sync_slab_tlsf" => {
        let arena = Arc::new(SyncSlabTlsfArena::try_new(w6_options()).unwrap());
        run_abba_for(arena, &contender, max_blocks, samples, |a| {
          assert_eq!(a.stats().region_live_allocs(), 0);
          assert_eq!(a.take_diagnostics().fallback_events(), 0);
        });
      }
      // The threads of the runner end without emptying their drawers, so this arena is never dropped.
      "drawers" => {
        let opts = w6_options()
          .with_slab(rarena_allocator::mem::SlabOptions::new().with_empty_page_cache_limit(8));
        let arena = rarena_allocator::mem::SyncArena::try_new(opts).unwrap();
        let arena = Box::leak(Box::new(arena));
        let target = WithDrawers(rarena_allocator::mem::threads::Threaded::new(arena));
        run_abba_for(Arc::new(target), &contender, max_blocks, samples, |_| {});
      }
      other => panic!("unsupported W6 variant: {other}"),
    }
    return;
  }
  run_verify();
}
