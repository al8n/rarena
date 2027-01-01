//! Deterministic instruction-count and zero-noise allocation benchmark driver for `rarena`.
//!
//! Exercises core `arena` (`LocalHybridArena`, `HybridArena` with per-thread drawers) and
//! `segment` (`Segment`, `LocalSegment`, `SubBump`) workloads for `ci/bench/icount_run.py`
//! under Valgrind Callgrind (two-point `k1`/`k2` iteration differencing) and for exact zero-noise
//! allocation counting.

#![deny(unsafe_op_in_unsafe_fn)]

#[cfg(not(miri))]
mod driver {
  use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    env,
    hint::black_box,
    num::NonZeroU32,
    process,
    sync::atomic::{AtomicBool, Ordering},
  };

  use rarena_allocator::{
    arena::{ArenaOptions, BackingKind, HybridArena, LocalHybridArena, MemoryOptions, SyncOptions},
    segment::{AnySegment as _, LocalSegment, Segment, SegmentOptions},
  };

  const GOLDEN: u64 = 0x9E37_79B9_7F4A_7C15;
  const ACC_INIT: u64 = 0xCAFE_BABE_DEAD_BEEF;
  const SEED: u64 = 0x5241_5245_4E41_1C07;

  const SMALL_ROUNDS: usize = 8;
  const SMALL_BURST: usize = 64;
  const MIXED_RING: usize = 64;
  const MIXED_STEPS: usize = 512;
  const VEC_ROUNDS: usize = 32;
  const VEC_PUSHES: usize = 512;
  const DRAWER_ROUNDS: usize = 8;
  const DRAWER_BURST: usize = 64;
  const SEGMENT_OPS: usize = 512;
  const SEGMENT_CAP: u32 = 256 * 1024;
  const SEGMENT_POOL: usize = 256;
  const WARMUP_ITERS: usize = 4;

  static COUNTING_ACTIVE: AtomicBool = AtomicBool::new(false);

  thread_local! {
    static ALLOC_COUNT: Cell<usize> = const { Cell::new(0) };
    static ALLOC_BYTES: Cell<usize> = const { Cell::new(0) };
    static LIVE_BYTES: Cell<usize> = const { Cell::new(0) };
    static PEAK_BYTES: Cell<usize> = const { Cell::new(0) };
  }

  struct CountingAllocator;

  // SAFETY: Every method forwards directly to `std::alloc::System` with identical arguments,
  // upholding `GlobalAlloc`'s contract exactly as `System` does. Bookkeeping runs only while
  // `COUNTING_ACTIVE` is true and accesses `const`-initialized `Cell` thread-locals via `try_with`,
  // never allocating or re-entering the global allocator.
  unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
      // SAFETY: Caller upholds `GlobalAlloc::alloc`'s contract, forwarded verbatim to `System`.
      let ptr = unsafe { System.alloc(layout) };
      if !ptr.is_null() && COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_alloc(layout.size());
      }
      ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
      // SAFETY: Caller upholds `GlobalAlloc::alloc_zeroed`'s contract, forwarded verbatim to
      // `System`.
      let ptr = unsafe { System.alloc_zeroed(layout) };
      if !ptr.is_null() && COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_alloc(layout.size());
      }
      ptr
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
      // SAFETY: Caller upholds `GlobalAlloc::realloc`'s contract, forwarded verbatim to `System`.
      let out = unsafe { System.realloc(ptr, layout, new_size) };
      if !out.is_null() && COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_realloc(layout.size(), new_size);
      }
      out
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
      if COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_dealloc(layout.size());
      }
      // SAFETY: Caller upholds `GlobalAlloc::dealloc`'s contract, forwarded verbatim to `System`.
      unsafe { System.dealloc(ptr, layout) }
    }
  }

  #[global_allocator]
  static ALLOCATOR: CountingAllocator = CountingAllocator;

  fn record_alloc(size: usize) {
    let _ = ALLOC_COUNT.try_with(|c| c.set(c.get().saturating_add(1)));
    let _ = ALLOC_BYTES.try_with(|b| b.set(b.get().saturating_add(size)));
    let _ = LIVE_BYTES.try_with(|live| {
      let now = live.get().saturating_add(size);
      live.set(now);
      let _ = PEAK_BYTES.try_with(|peak| {
        if now > peak.get() {
          peak.set(now);
        }
      });
    });
  }

  fn record_realloc(old_size: usize, new_size: usize) {
    let _ = ALLOC_COUNT.try_with(|c| c.set(c.get().saturating_add(1)));
    let _ = ALLOC_BYTES.try_with(|b| b.set(b.get().saturating_add(new_size)));
    let _ = LIVE_BYTES.try_with(|live| {
      let now = if new_size >= old_size {
        live.get().saturating_add(new_size - old_size)
      } else {
        live.get().saturating_sub(old_size - new_size)
      };
      live.set(now);
      let _ = PEAK_BYTES.try_with(|peak| {
        if now > peak.get() {
          peak.set(now);
        }
      });
    });
  }

  fn record_dealloc(size: usize) {
    let _ = LIVE_BYTES.try_with(|live| live.set(live.get().saturating_sub(size)));
  }

  #[derive(Debug, Clone, Copy, PartialEq, Eq)]
  struct AllocStats {
    alloc_count: usize,
    alloc_bytes: usize,
    peak_bytes: usize,
  }

  struct CountingGuard;

  impl Drop for CountingGuard {
    fn drop(&mut self) {
      COUNTING_ACTIVE.store(false, Ordering::Relaxed);
    }
  }

  fn measure_alloc(body: impl FnOnce() -> u64) -> (u64, AllocStats) {
    ALLOC_COUNT.with(|c| c.set(0));
    ALLOC_BYTES.with(|b| b.set(0));
    LIVE_BYTES.with(|l| l.set(0));
    PEAK_BYTES.with(|p| p.set(0));

    COUNTING_ACTIVE.store(true, Ordering::Relaxed);
    let guard = CountingGuard;
    let checksum = black_box(body());
    drop(guard);

    let stats = AllocStats {
      alloc_count: ALLOC_COUNT.with(Cell::get),
      alloc_bytes: ALLOC_BYTES.with(Cell::get),
      peak_bytes: PEAK_BYTES.with(Cell::get),
    };
    (checksum, stats)
  }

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
      self.state = self.state.wrapping_add(GOLDEN);
      let mut z = self.state;
      z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
      z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
      z ^ (z >> 31)
    }
  }

  #[inline]
  const fn fold(acc: u64, tag: u64) -> u64 {
    acc.rotate_left(7).wrapping_add(tag).wrapping_mul(GOLDEN)
  }

  #[derive(Clone, Copy)]
  struct MixedStep {
    slot: usize,
    size: usize,
    tag: u64,
  }

  #[derive(Clone, Copy)]
  struct SegmentReq {
    size: u32,
    tag: u64,
  }

  #[derive(Clone, Copy)]
  enum CaseKind {
    ArenaSmallAllocFree,
    ArenaMixedSizes,
    ArenaVecGrow,
    ArenaSyncDrawers,
    SegmentBump,
    SegmentLocalBump,
    SegmentSubBump,
  }

  struct Case {
    name: &'static str,
    kind: CaseKind,
  }

  const CASES: &[Case] = &[
    Case {
      name: "arena_small_alloc_free",
      kind: CaseKind::ArenaSmallAllocFree,
    },
    Case {
      name: "arena_mixed_sizes",
      kind: CaseKind::ArenaMixedSizes,
    },
    Case {
      name: "arena_vec_grow",
      kind: CaseKind::ArenaVecGrow,
    },
    Case {
      name: "arena_sync_drawers",
      kind: CaseKind::ArenaSyncDrawers,
    },
    Case {
      name: "segment_bump",
      kind: CaseKind::SegmentBump,
    },
    Case {
      name: "segment_local_bump",
      kind: CaseKind::SegmentLocalBump,
    },
    Case {
      name: "segment_sub_bump",
      kind: CaseKind::SegmentSubBump,
    },
  ];

  fn local_arena_options(capacity: usize) -> ArenaOptions {
    ArenaOptions::new().with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(capacity),
    )
  }

  fn sync_arena_options(capacity: usize) -> ArenaOptions {
    ArenaOptions::new()
      .with_memory(
        MemoryOptions::new()
          .with_backing(BackingKind::AlignedHeap)
          .with_virtual_capacity(capacity),
      )
      .with_sync(SyncOptions::new().with_thread_cache(true))
  }

  fn build_mixed_steps() -> Vec<MixedStep> {
    const SIZES: [usize; 10] = [16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192];
    let mut rng = SplitMix64::new(SEED ^ 0x4D49_5845_4400_0001);
    let mut steps = Vec::with_capacity(MIXED_STEPS);
    for _ in 0..MIXED_STEPS {
      let slot = (rng.next() as usize) % MIXED_RING;
      let size = SIZES[(rng.next() as usize) % SIZES.len()];
      let tag = rng.next();
      steps.push(MixedStep { slot, size, tag });
    }
    steps
  }

  fn build_segment_reqs() -> Vec<SegmentReq> {
    const SIZES: [u32; 5] = [32, 64, 128, 192, 256];
    let mut rng = SplitMix64::new(SEED ^ 0x4F46_4653_4554_0001);
    let mut reqs = Vec::with_capacity(SEGMENT_OPS);
    for _ in 0..SEGMENT_OPS {
      let size = SIZES[(rng.next() as usize) % SIZES.len()];
      let tag = rng.next();
      reqs.push(SegmentReq { size, tag });
    }
    reqs
  }

  enum Fixture {
    Local(LocalHybridArena<'static>),
    Mixed {
      arena: LocalHybridArena<'static>,
      steps: Vec<MixedStep>,
    },
    SyncDrawers(HybridArena<'static>),
    SegmentSyncPool {
      segments: Vec<Segment<'static>>,
      reqs: Vec<SegmentReq>,
      next: Cell<usize>,
    },
    SegmentLocalPool {
      segments: Vec<LocalSegment<'static>>,
      reqs: Vec<SegmentReq>,
      next: Cell<usize>,
    },
  }

  impl Fixture {
    fn build(kind: CaseKind, pool_size: usize) -> Self {
      match kind {
        CaseKind::ArenaSmallAllocFree | CaseKind::ArenaVecGrow => {
          let arena = LocalHybridArena::try_new(local_arena_options(16 * 1024 * 1024))
            .expect("allocate LocalHybridArena");
          Self::Local(arena)
        }
        CaseKind::ArenaMixedSizes => {
          let arena = LocalHybridArena::try_new(local_arena_options(32 * 1024 * 1024))
            .expect("allocate mixed LocalHybridArena");
          Self::Mixed {
            arena,
            steps: build_mixed_steps(),
          }
        }
        CaseKind::ArenaSyncDrawers => {
          let arena = HybridArena::try_new(sync_arena_options(16 * 1024 * 1024))
            .expect("allocate HybridArena");
          Self::SyncDrawers(arena)
        }
        CaseKind::SegmentBump | CaseKind::SegmentSubBump => {
          let reqs = build_segment_reqs();
          let segments = (0..pool_size)
            .map(|_| {
              SegmentOptions::new()
                .with_capacity(SEGMENT_CAP)
                .with_zeroed(false)
                .alloc::<Segment<'static>>()
                .expect("allocate shared segment")
            })
            .collect();
          Self::SegmentSyncPool {
            segments,
            reqs,
            next: Cell::new(0),
          }
        }
        CaseKind::SegmentLocalBump => {
          let reqs = build_segment_reqs();
          let segments = (0..pool_size)
            .map(|_| {
              SegmentOptions::new()
                .with_capacity(SEGMENT_CAP)
                .with_zeroed(false)
                .alloc::<LocalSegment<'static>>()
                .expect("allocate local segment")
            })
            .collect();
          Self::SegmentLocalPool {
            segments,
            reqs,
            next: Cell::new(0),
          }
        }
      }
    }
  }

  #[inline(never)]
  fn run_once(kind: CaseKind, fixture: &Fixture) -> u64 {
    match (kind, fixture) {
      (CaseKind::ArenaSmallAllocFree, Fixture::Local(arena)) => {
        let arena = black_box(arena);
        let mut acc = ACC_INIT;
        let mut ring: [Option<Box<[u64; 4], &LocalHybridArena<'static>>>; SMALL_BURST] =
          [const { None }; SMALL_BURST];
        for round in 0..SMALL_ROUNDS {
          for (i, slot) in ring.iter_mut().enumerate() {
            let tag = fold(round as u64, i as u64);
            let boxed = Box::new_in(
              [tag, tag ^ GOLDEN, tag.rotate_left(13), tag.rotate_right(7)],
              arena,
            );
            acc = fold(acc, black_box(&*boxed)[0] ^ boxed[3]);
            *slot = Some(boxed);
          }
          for slot in ring.iter_mut().rev() {
            if let Some(boxed) = slot.take() {
              acc = fold(acc, boxed[1]);
              drop(boxed);
            }
          }
        }
        black_box(acc)
      }
      (CaseKind::ArenaMixedSizes, Fixture::Mixed { arena, steps }) => {
        let arena = black_box(arena);
        let steps = black_box(steps);
        let mut acc = ACC_INIT;
        let mut ring: [Option<Vec<u8, &LocalHybridArena<'static>>>; MIXED_RING] =
          [const { None }; MIXED_RING];
        for step in steps {
          if let Some(old) = ring[step.slot].take() {
            acc = fold(acc, old.len() as u64 ^ u64::from(old[0]));
            drop(old);
          }
          let mut buf = Vec::with_capacity_in(step.size, arena);
          buf.extend_from_slice(&step.tag.to_le_bytes());
          buf.push((step.size & 0xFF) as u8);
          acc = fold(acc, u64::from(buf[0]) ^ (buf.capacity() as u64));
          ring[step.slot] = Some(buf);
        }
        for slot in &mut ring {
          if let Some(old) = slot.take() {
            acc = fold(acc, old.len() as u64 ^ u64::from(old[0]));
            drop(old);
          }
        }
        black_box(acc)
      }
      (CaseKind::ArenaVecGrow, Fixture::Local(arena)) => {
        let arena = black_box(arena);
        let mut acc = ACC_INIT;
        for round in 0..VEC_ROUNDS {
          let mut vec: Vec<u64, &LocalHybridArena<'static>> = Vec::new_in(arena);
          let base = (round as u64).wrapping_mul(GOLDEN);
          for i in 0..VEC_PUSHES {
            vec.push(base ^ (i as u64));
          }
          acc = fold(acc, vec[0] ^ vec[VEC_PUSHES - 1] ^ (vec.len() as u64));
          drop(vec);
        }
        black_box(acc)
      }
      (CaseKind::ArenaSyncDrawers, Fixture::SyncDrawers(arena)) => {
        let arena = black_box(arena);
        let mut acc = ACC_INIT;
        let mut ring: [Option<Box<[u64; 8], &HybridArena<'static>>>; DRAWER_BURST] =
          [const { None }; DRAWER_BURST];
        for round in 0..DRAWER_ROUNDS {
          for (i, slot) in ring.iter_mut().enumerate() {
            let tag = fold(round as u64 ^ 0x5359_4E43, i as u64);
            let boxed = Box::new_in([tag; 8], arena);
            acc = fold(acc, black_box(&*boxed)[0]);
            *slot = Some(boxed);
          }
          for slot in ring.iter_mut().rev() {
            if let Some(boxed) = slot.take() {
              acc = fold(acc, boxed[7]);
              drop(boxed);
            }
          }
        }
        black_box(acc)
      }
      (
        CaseKind::SegmentBump,
        Fixture::SegmentSyncPool {
          segments,
          reqs,
          next,
        },
      ) => {
        let slot = next.get();
        next.set(slot + 1);
        let segment = black_box(&segments[slot]);
        let reqs = black_box(reqs);
        let mut acc = ACC_INIT;
        for req in reqs {
          let mut vb = segment.alloc_uninit(req.size).expect("segment sync bump");
          vb.put_slice(&req.tag.to_le_bytes()).expect("write tag");
          let written = u64::from_le_bytes(vb.filled()[..8].try_into().unwrap());
          let _ = vb.commit();
          acc = fold(acc, written);
        }
        black_box(acc)
      }
      (
        CaseKind::SegmentLocalBump,
        Fixture::SegmentLocalPool {
          segments,
          reqs,
          next,
        },
      ) => {
        let slot = next.get();
        next.set(slot + 1);
        let segment = black_box(&segments[slot]);
        let reqs = black_box(reqs);
        let mut acc = ACC_INIT;
        for req in reqs {
          let mut vb = segment.alloc_uninit(req.size).expect("segment local bump");
          vb.put_slice(&req.tag.to_le_bytes()).expect("write tag");
          let written = u64::from_le_bytes(vb.filled()[..8].try_into().unwrap());
          let _ = vb.commit();
          acc = fold(acc, written);
        }
        black_box(acc)
      }
      (
        CaseKind::SegmentSubBump,
        Fixture::SegmentSyncPool {
          segments,
          reqs,
          next,
        },
      ) => {
        let slot = next.get();
        next.set(slot + 1);
        let segment = black_box(&segments[slot]);
        let reqs = black_box(reqs);
        let mut sb = segment
          .sub_bump(NonZeroU32::new(16 * 1024).unwrap())
          .expect("sub_bump");
        let mut acc = ACC_INIT;
        for req in reqs {
          let mut vb = sb.alloc_uninit(req.size).expect("segment sub_bump");
          vb.put_slice(&req.tag.to_le_bytes()).expect("write tag");
          let written = u64::from_le_bytes(vb.filled()[..8].try_into().unwrap());
          let _ = vb.commit();
          acc = fold(acc, written);
        }
        drop(sb);
        black_box(acc)
      }
      _ => unreachable!("fixture matches case kind"),
    }
  }

  fn find_case(name: &str) -> &'static Case {
    CASES.iter().find(|c| c.name == name).unwrap_or_else(|| {
      eprintln!("unknown icount case: `{name}`");
      process::exit(2);
    })
  }

  fn check_cases() {
    for case in CASES {
      let fixture = Fixture::build(case.kind, 2);
      let first = run_once(case.kind, &fixture);
      let second = run_once(case.kind, &fixture);
      if first == 0 || first != second {
        eprintln!(
          "icount check failed for `{}`: checksums ({first:#x}, {second:#x}) must be deterministic and non-zero",
          case.name
        );
        process::exit(1);
      }
    }
    println!("icount check ok ({} cases)", CASES.len());
  }

  fn check_alloc_cases() {
    // Verify the counting global allocator itself observes heap allocations.
    let (_, probe) = measure_alloc(|| {
      let b = black_box(Box::new([0xA5u64; 4]));
      b[0]
    });
    if probe.alloc_count == 0 || probe.alloc_bytes == 0 {
      eprintln!("icount alloc check failed: counting allocator did not observe probe allocation");
      process::exit(1);
    }

    for case in CASES {
      let fixture = Fixture::build(case.kind, WARMUP_ITERS + 2);
      for _ in 0..WARMUP_ITERS {
        black_box(run_once(case.kind, black_box(&fixture)));
      }
      let (sum1, stats1) = measure_alloc(|| run_once(case.kind, black_box(&fixture)));
      let (sum2, stats2) = measure_alloc(|| run_once(case.kind, black_box(&fixture)));
      if sum1 == 0 || sum1 != sum2 {
        eprintln!(
          "icount alloc check failed for `{}`: checksum ({sum1:#x}, {sum2:#x}) must be deterministic and non-zero",
          case.name
        );
        process::exit(1);
      }
      if stats1 != stats2 {
        eprintln!(
          "icount alloc check failed for `{}`: non-deterministic allocations ({stats1:?} vs {stats2:?})",
          case.name
        );
        process::exit(1);
      }
      if stats1.alloc_count != 0 || stats1.alloc_bytes != 0 || stats1.peak_bytes != 0 {
        eprintln!(
          "icount alloc check failed for `{}`: expected 0 global allocations, got {stats1:?}",
          case.name
        );
        process::exit(1);
      }
    }
    println!("icount alloc check ok ({} cases)", CASES.len());
  }

  fn emit_alloc_json(selected: Option<&str>) {
    let _ = measure_alloc(|| 0);

    let targets: Vec<&'static Case> = match selected {
      Some(name) => vec![find_case(name)],
      None => CASES.iter().collect(),
    };

    println!("{{");
    println!("  \"cases\": {{");
    for (idx, case) in targets.iter().enumerate() {
      let fixture = Fixture::build(case.kind, WARMUP_ITERS + 1);
      for _ in 0..WARMUP_ITERS {
        black_box(run_once(case.kind, black_box(&fixture)));
      }
      let (_, stats) = measure_alloc(|| run_once(case.kind, black_box(&fixture)));
      let comma = if idx + 1 < targets.len() { "," } else { "" };
      println!(
        "    \"{}\": {{\"alloc_count\": {}, \"alloc_bytes\": {}, \"peak_bytes\": {}}}{comma}",
        case.name, stats.alloc_count, stats.alloc_bytes, stats.peak_bytes
      );
    }
    println!("  }}");
    println!("}}");
  }

  fn run_counted(name: &str, iters: usize) {
    let case = find_case(name);
    if WARMUP_ITERS + iters > SEGMENT_POOL {
      eprintln!(
        "iterations ({iters}) exceeds pre-allocated pool limit ({})",
        SEGMENT_POOL - WARMUP_ITERS
      );
      process::exit(2);
    }
    // Use a fixed pool size independent of `iters` so k1/k2 Callgrind differencing cancels
    // fixture construction and teardown identically across both runs.
    let fixture = Fixture::build(case.kind, SEGMENT_POOL);
    for _ in 0..WARMUP_ITERS {
      black_box(run_once(case.kind, black_box(&fixture)));
    }
    let mut checksum = 0u64;
    for _ in 0..iters {
      checksum = checksum.wrapping_add(black_box(run_once(case.kind, black_box(&fixture))));
    }
    black_box(checksum);
    // Fixed-width formatting keeps stdout length identical across k1 and k2 runs.
    println!("{name} {iters:08} {checksum:016x}");
  }

  fn usage() -> ! {
    eprintln!(
      "usage: icount --list | --check | --alloc [--check | <case>] | <case> <iters> | --only <case> --iterations <iters>"
    );
    process::exit(2);
  }

  pub(super) fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
      check_cases();
      return;
    }

    let mut list = false;
    let mut check = false;
    let mut alloc = false;
    let mut only: Option<String> = None;
    let mut iterations: Option<usize> = None;
    let mut positional: Vec<String> = Vec::new();

    let mut idx = 0;
    while idx < args.len() {
      match args[idx].as_str() {
        "--list" => {
          list = true;
          idx += 1;
        }
        "--check" | "--test" | "--verify" => {
          check = true;
          idx += 1;
        }
        "--alloc" => {
          alloc = true;
          idx += 1;
        }
        "--only" => {
          idx += 1;
          if idx >= args.len() {
            usage();
          }
          only = Some(args[idx].clone());
          idx += 1;
        }
        "--iterations" => {
          idx += 1;
          if idx >= args.len() {
            usage();
          }
          iterations = Some(args[idx].parse::<usize>().unwrap_or_else(|_| usage()));
          idx += 1;
        }
        "--bench" => {
          idx += 1;
        }
        flag if flag.starts_with('-') => usage(),
        value => {
          positional.push(value.to_owned());
          idx += 1;
        }
      }
    }

    if list {
      if check || alloc || only.is_some() || iterations.is_some() || !positional.is_empty() {
        usage();
      }
      for case in CASES {
        println!("{}", case.name);
      }
      return;
    }

    if alloc {
      if iterations.is_some() {
        usage();
      }
      if check {
        if only.is_some() || !positional.is_empty() {
          usage();
        }
        check_alloc_cases();
        return;
      }
      let selected = match (only.as_deref(), positional.as_slice()) {
        (Some(name), []) => Some(name),
        (None, [name]) => Some(name.as_str()),
        (None, []) => None,
        _ => usage(),
      };
      emit_alloc_json(selected);
      return;
    }

    if check {
      if only.is_some() || iterations.is_some() || !positional.is_empty() {
        usage();
      }
      check_cases();
      return;
    }

    if only.is_none() && iterations.is_none() && positional.is_empty() {
      check_cases();
      return;
    }

    let (case_name, iters) = match (only, iterations, positional.as_slice()) {
      (Some(name), Some(n), []) => (name, n),
      (None, None, [name, n_str]) => {
        let n = n_str.parse::<usize>().unwrap_or_else(|_| usage());
        (name.clone(), n)
      }
      _ => usage(),
    };

    if iters == 0 {
      eprintln!("iterations must be positive");
      process::exit(2);
    }

    run_counted(&case_name, iters);
  }
}

#[cfg(not(miri))]
fn main() {
  driver::main();
}

#[cfg(miri)]
fn main() {}
