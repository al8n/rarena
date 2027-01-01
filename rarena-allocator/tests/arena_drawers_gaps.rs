#![cfg(all(
  feature = "arena",
  feature = "std",
  not(target_family = "wasm"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! Additional coverage for documented per-thread drawer promises in `arena`.

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  ptr::NonNull,
};
use std::{
  sync::{RwLock, mpsc},
  thread,
};

use rarena_allocator::arena::{
  Arena, ArenaOptions, BackingKind, Config, Epoch, EpochOptions, HasEpoch, Hybrid, LocalArena,
  MemoryOptions, PurgeMode, Slab, SlabEpoch, SlabStats, SlabTlsf, SyncOptions, Tlsf, TlsfOptions,
  losses,
};

mod support;

use support::config::Pages4K;

type Shared<C> = Arena<'static, C>;

const fn drawer_places(size: usize) -> usize {
  let max_by_bytes = 65536 / size;
  let target = 16384 / size;
  let desired = if target > 256 {
    256
  } else if target < 64 {
    64
  } else {
    target
  };
  if max_by_bytes < desired {
    max_by_bytes
  } else {
    desired
  }
}

const PLACES: usize = drawer_places(128);

fn memory(capacity: usize) -> MemoryOptions {
  MemoryOptions::new()
    .with_backing(BackingKind::AlignedHeap)
    .with_virtual_capacity(capacity)
}

fn options(capacity: usize) -> ArenaOptions {
  support::leave_low_addresses();
  ArenaOptions::new()
    .with_memory(memory(capacity))
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(0),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
    .with_sync(SyncOptions::new().with_max_shards(8))
}

fn layout(size: usize) -> Layout {
  Layout::from_size_align(size, 8).unwrap()
}

fn slab_sync<C: Config>(arena: &Shared<C>) -> SlabStats {
  arena.stats().slab().unwrap()
}

fn slab_local<C: Config>(arena: &LocalArena<'_, C>) -> SlabStats {
  arena.stats().slab().unwrap()
}

fn has_shards() -> bool {
  static ANSWER: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
  *ANSWER.get_or_init(|| {
    let arena = Shared::<Pages4K<Slab>>::try_new(options(64 << 10)).unwrap();
    let b = block(&arena, 64);
    free(&arena, b);
    arena.stats().sync().unwrap().active_shards() == 1
  })
}

#[derive(Debug, PartialEq)]
struct Block {
  ptr: NonNull<u8>,
  size: usize,
  tag: u8,
}

// SAFETY: Exclusive ownership of the allocated bytes moves with `Block`.
unsafe impl Send for Block {}

impl Block {
  fn new(ptr: NonNull<u8>, size: usize, tag: u8) -> Self {
    // SAFETY: Caller just allocated `size` bytes at `ptr`.
    unsafe {
      ptr.write(tag);
      ptr.add(size - 1).write(tag);
    }
    Self { ptr, size, tag }
  }

  fn addr(&self) -> usize {
    self.ptr.addr().get()
  }

  fn check(&self) {
    // SAFETY: Live block initialized by `new`.
    let ends = unsafe { [self.ptr.read(), self.ptr.add(self.size - 1).read()] };
    assert_eq!(ends, [self.tag; 2]);
  }
}

fn try_block(arena: &impl Allocator, size: usize) -> Option<Block> {
  let b = arena.allocate(layout(size)).ok()?;
  Some(Block::new(
    b.cast(),
    size,
    b.addr().get().count_ones() as u8,
  ))
}

fn block(arena: &impl Allocator, size: usize) -> Block {
  try_block(arena, size).unwrap()
}

fn blocks(arena: &impl Allocator, size: usize, count: usize) -> Vec<Block> {
  (0..count).map(|_| block(arena, size)).collect()
}

fn free(arena: &impl Allocator, block: Block) {
  block.check();
  // SAFETY: Block came from `arena` with `layout(block.size)`.
  unsafe { arena.deallocate(block.ptr, layout(block.size)) };
}

fn free_all(arena: &impl Allocator, blocks: impl IntoIterator<Item = Block>) {
  blocks.into_iter().for_each(|b| free(arena, b));
}

type Job<'scope> = Box<dyn FnOnce() + Send + 'scope>;

struct Worker<'scope> {
  jobs: mpsc::Sender<Job<'scope>>,
  thread: thread::ScopedJoinHandle<'scope, ()>,
}

impl<'scope> Worker<'scope> {
  fn new(scope: &'scope thread::Scope<'scope, '_>) -> Self {
    let (jobs, todo) = mpsc::channel::<Job<'scope>>();
    let thread = scope.spawn(move || todo.into_iter().for_each(|job| job()));
    Self { jobs, thread }
  }

  fn run<T: Send + 'scope>(&self, job: impl FnOnce() -> T + Send + 'scope) -> T {
    let (send, result) = mpsc::channel();
    let job = move || send.send(job()).unwrap();
    self.jobs.send(Box::new(job)).unwrap();
    result.recv().expect("worker panicked")
  }

  fn end(self) {
    drop(self.jobs);
    self.thread.join().unwrap();
  }
}

/// Fills `PLACES` 4 KiB pages with 128-byte slots and leaves one block per page in the drawer.
fn one_in_each_page<C: Config>(arena: &Shared<C>) -> usize {
  let before = slab_sync(arena).cached_slots();
  let mut taken = blocks(arena, 128, PLACES * (4096 / 128));
  taken.sort_by_key(Block::addr);
  let (last, others): (Vec<_>, Vec<_>) = taken
    .into_iter()
    .partition(|b| b.addr().is_multiple_of(4096));
  assert_eq!(last.len(), PLACES);
  free_all(arena, others);
  free_all(arena, last);
  let held = slab_sync(arena).cached_slots() - before;
  assert!((PLACES / 2..=PLACES).contains(&held));
  held
}

/// Fills every granule of a single-thread `Arena` with blocks at hand in this thread's drawer.
fn fill_all_granules_with_own_drawers<C: Config>() -> Shared<C> {
  const SIZE: usize = 128;
  // Large enough that the 1/8th drawer budget covers all granules' single cached slot
  // and leaves room for a 4-granule huge allocation.
  let arena = Shared::<C>::try_new(options(12 * 4096)).unwrap();
  let mut filled = Vec::new();
  while let Some(b) = try_block(&arena, SIZE) {
    filled.push(b);
  }
  let pages = arena.stats().pool().granules() as usize;
  assert_eq!(slab_sync(&arena).full_pages(), pages);
  let (last, others): (Vec<_>, Vec<_>) = filled
    .into_iter()
    .partition(|b| b.addr().is_multiple_of(4096));
  assert_eq!(last.len(), pages);
  free_all(&arena, others);
  // Drain/empty drawer to ensure every page is pinned by the blocks freed last.
  arena.purge(PurgeMode::ToPool);
  free_all(&arena, last);
  let st = slab_sync(&arena);
  assert_eq!(st.live_slots(), 0);
  if has_shards() {
    assert_eq!(st.cached_slots(), pages);
    assert_eq!(arena.stats().pool().free_granules(), 0);
  }
  let _ = arena.take_diagnostics();
  arena
}

#[test]
fn scavenge_off_still_empties_own_drawers_before_refusal() {
  if !has_shards() {
    return;
  }
  let sync = SyncOptions::new()
    .with_max_shards(4)
    .with_scavenge_on_oom(false)
    .with_thread_cache(true);
  let arena = Shared::<Pages4K<SlabTlsf>>::try_new(
    options((PLACES + 10) * 4096)
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(4096)
          .with_huge_direct_threshold(4096),
      )
      .with_sync(sync),
  )
  .unwrap();
  let all = arena.stats().pool().free_granules() as usize;
  let held = one_in_each_page(&arena);
  let _ = arena.take_diagnostics();

  // Allocating one more granule than free_granules must reclaim this thread's own drawers
  // without running a cross-shard scavenge pass.
  let taken: Vec<Block> = (0..=all - held).map(|_| block(&arena, 4096)).collect();
  assert_eq!(slab_sync(&arena).cached_slots(), 0);
  let diag = arena.take_diagnostics();
  assert_eq!((diag.scavenge_calls(), diag.oom_events()), (0, 0));
  free_all(&arena, taken);
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

#[test]
fn scavenge_off_leaves_abandoned_drawers_until_purge() {
  if !has_shards() {
    return;
  }
  let sync = SyncOptions::new()
    .with_max_shards(4)
    .with_scavenge_on_oom(false)
    .with_thread_cache(true);
  let arena = Shared::<Pages4K<SlabTlsf>>::try_new(
    options((PLACES + 10) * 4096)
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(4096)
          .with_huge_direct_threshold(4096),
      )
      .with_sync(sync),
  )
  .unwrap();
  let all = arena.stats().pool().free_granules() as usize;
  // Claim a shard on the main thread first so it does not adopt the ended worker's shard.
  free(&arena, block(&arena, 1024));
  arena.purge(PurgeMode::ToPool);
  let arena = &arena;

  let held = thread::scope(|scope| {
    let worker = Worker::new(scope);
    let held = worker.run(move || one_in_each_page(arena));
    worker.end();
    held
  });
  assert_eq!(arena.stats().sync().unwrap().abandoned_shards(), 1);
  assert_eq!(slab_sync(arena).cached_slots(), held);
  let _ = arena.take_diagnostics();

  let rest: Vec<Block> = std::iter::from_fn(|| try_block(arena, 4096)).collect();
  assert_eq!(rest.len(), all - held);
  assert!(try_block(arena, 4096).is_none());
  let diag = arena.take_diagnostics();
  assert_eq!(diag.scavenge_calls(), 0);
  assert!(diag.oom_events() >= 1);
  assert_eq!(slab_sync(arena).cached_slots(), held);

  // Explicit `purge` reclaims the abandoned thread's drawers and pages.
  arena.purge(PurgeMode::ToPool);
  assert_eq!(slab_sync(arena).cached_slots(), 0);
  let more: Vec<Block> = std::iter::from_fn(|| try_block(arena, 4096)).collect();
  assert_eq!(rest.len() + more.len(), all);
  free_all(arena, rest.into_iter().chain(more));
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

#[test]
fn scavenge_off_does_not_ask_running_threads_for_drawers() {
  if !has_shards() {
    return;
  }
  let sync = SyncOptions::new()
    .with_max_shards(4)
    .with_scavenge_on_oom(false)
    .with_thread_cache(true);
  let arena = Shared::<Pages4K<SlabTlsf>>::try_new(
    options((PLACES + 10) * 4096)
      .with_tlsf(
        TlsfOptions::new()
          .with_span_size(4096)
          .with_huge_direct_threshold(4096),
      )
      .with_sync(sync),
  )
  .unwrap();
  let all = arena.stats().pool().free_granules() as usize;
  let arena = &arena;

  thread::scope(|scope| {
    let worker = Worker::new(scope);
    let held = worker.run(move || one_in_each_page(arena));
    let _ = arena.take_diagnostics();

    // Fill every remaining granule except 1 (leave 1 granule so the worker can allocate a new class).
    let rest: Vec<Block> = (0..all - held - 1).map(|_| block(arena, 4096)).collect();
    let last_free = block(arena, 4096);
    assert!(try_block(arena, 4096).is_none());
    assert_eq!(arena.take_diagnostics().scavenge_calls(), 0);
    assert_eq!(slab_sync(arena).cached_slots(), held);

    // Return one granule so the worker can touch an empty drawer (1024 B): because
    // `scavenge_on_oom` is off, pressure was never raised and the worker keeps its 128 B drawer.
    free(arena, last_free);
    worker.run(move || free(arena, block(arena, 1024)));
    assert!(slab_sync(arena).cached_slots() >= held);

    free_all(arena, rest);
    worker.end();
  });
  arena.purge(PurgeMode::ToPool);
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

#[test]
fn sync_single_thread_drawers_never_block_any_engine_or_epoch_view() {
  type Asked = (NonNull<[u8]>, Layout);

  fn check<C: Config>(name: &str, ask: impl Fn(&Shared<C>) -> Asked) {
    let arena = fill_all_granules_with_own_drawers::<C>();
    let (ptr, l) = ask(&arena);
    assert!(ptr.len() >= l.size(), "{name}");
    let diag = arena.take_diagnostics();
    assert_eq!(diag.oom_events(), 0, "{name}");
    assert_eq!(slab_sync(&arena).cached_slots(), 0, "{name}");
    // SAFETY: Live block allocated by `ask`.
    unsafe { arena.deallocate(ptr.cast(), l) };
    assert_eq!(arena.stats().region_live_allocs(), 0, "{name}");
  }

  fn alloc_size<C: Config>(arena: &Shared<C>, size: usize) -> Asked {
    let l = layout(size);
    (arena.allocate(l).unwrap(), l)
  }

  fn alloc_epoch<C: Config<Engines: HasEpoch>>(arena: &Shared<C>) -> Asked {
    let l = layout(64);
    (arena.epoch().allocate(l).unwrap(), l)
  }

  check::<Pages4K<Slab>>("sync slab other class", |a| alloc_size(a, 2048));
  check::<Pages4K<SlabTlsf>>("sync slab+tlsf tlsf block", |a| alloc_size(a, 3000));
  check::<Pages4K<SlabTlsf>>("sync slab+tlsf huge block", |a| alloc_size(a, 4 * 4096));
  check::<Pages4K<SlabEpoch>>("sync slab+epoch view", alloc_epoch);
  check::<Pages4K<Hybrid>>("sync hybrid tlsf block", |a| alloc_size(a, 3000));
  check::<Pages4K<Hybrid>>("sync hybrid huge block", |a| alloc_size(a, 4 * 4096));
  check::<Pages4K<Hybrid>>("sync hybrid epoch view", alloc_epoch);
}

#[test]
fn thread_cache_false_and_strict_never_refuse_beside_sleeping_thread() {
  let cap = (PLACES + 10) * 4096;
  let tc_off = options(cap)
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(4096),
    )
    .with_sync(
      SyncOptions::new()
        .with_max_shards(4)
        .with_thread_cache(false),
    );
  // `ArenaOptions::strict` leaves `sync.thread_cache == None` (off by default); override backing to heap
  // so this runs on every target and under Miri.
  let strict_heap = ArenaOptions::strict(cap)
    .with_memory(memory(cap))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(4096),
    )
    .with_sync(SyncOptions::new().with_max_shards(4));

  for opts in [tc_off, strict_heap] {
    let arena = Shared::<Pages4K<SlabTlsf>>::try_new(opts).unwrap();
    let all = arena.stats().pool().free_granules() as usize;
    let arena = &arena;
    thread::scope(|scope| {
      let sleeper = Worker::new(scope);
      sleeper.run(move || {
        let taken = blocks(arena, 128, PLACES * (4096 / 128));
        free_all(arena, taken);
      });
      assert_eq!(slab_sync(arena).cached_slots(), 0);

      // While `sleeper` stays alive and asleep, main thread must obtain EVERY granule.
      let filled: Vec<Block> = std::iter::from_fn(|| try_block(arena, 4096)).collect();
      assert_eq!(filled.len(), all);
      free_all(arena, filled);
      sleeper.end();
    });
    assert_eq!(arena.stats().region_live_allocs(), 0);
  }
}

#[test]
fn purging_before_sleep_lets_other_threads_take_every_granule() {
  if !has_shards() {
    return;
  }
  let arena = Shared::<Pages4K<SlabTlsf>>::try_new(
    options((PLACES + 10) * 4096).with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(4096),
    ),
  )
  .unwrap();
  let all = arena.stats().pool().free_granules() as usize;
  let arena = &arena;

  thread::scope(|scope| {
    let sleeper = Worker::new(scope);
    sleeper.run(move || {
      let _ = one_in_each_page(arena);
      arena.purge(PurgeMode::ToPool);
    });
    assert_eq!(slab_sync(arena).cached_slots(), 0);

    let filled: Vec<Block> = std::iter::from_fn(|| try_block(arena, 4096)).collect();
    assert_eq!(filled.len(), all);
    free_all(arena, filled);
    sleeper.end();
  });
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

#[test]
fn footprint_heap_bytes_counts_sync_drawers_and_keeps_them_unlocked() {
  let cap = 2 << 20;
  let base = options(cap).with_sync(SyncOptions::new().with_max_shards(4));
  let tc_on = base.with_sync(base.sync().with_thread_cache(true));
  let tc_off = base.with_sync(base.sync().with_thread_cache(false));

  let fp_slab_on = Shared::<Pages4K<Slab>>::footprint(&tc_on).unwrap();
  let fp_slab_off = Shared::<Pages4K<Slab>>::footprint(&tc_off).unwrap();
  let fp_hyb_on = Shared::<Pages4K<Hybrid>>::footprint(&tc_on).unwrap();
  let fp_hyb_off = Shared::<Pages4K<Hybrid>>::footprint(&tc_off).unwrap();
  if has_shards() {
    assert!(fp_slab_on.heap_bytes() > fp_slab_off.heap_bytes());
    assert!(fp_hyb_on.heap_bytes() > fp_hyb_off.heap_bytes());
  } else {
    assert_eq!(fp_slab_on.heap_bytes(), fp_slab_off.heap_bytes());
  }

  // Non-Slab arenas allocate zero drawer storage regardless of `thread_cache`.
  assert_eq!(
    Shared::<Pages4K<Tlsf>>::footprint(&tc_on)
      .unwrap()
      .heap_bytes(),
    Shared::<Pages4K<Tlsf>>::footprint(&tc_off)
      .unwrap()
      .heap_bytes()
  );
  assert_eq!(
    Shared::<Pages4K<Epoch>>::footprint(&tc_on)
      .unwrap()
      .heap_bytes(),
    Shared::<Pages4K<Epoch>>::footprint(&tc_off)
      .unwrap()
      .heap_bytes()
  );

  // Under `ArenaOptions::strict`, drawers default to off; opting in increases `heap_bytes` without
  // changing `locked_bytes` (drawer places are not locked).
  let strict_default = ArenaOptions::strict(cap).with_sync(SyncOptions::new().with_max_shards(4));
  let strict_tc_on = strict_default.with_sync(
    SyncOptions::new()
      .with_max_shards(4)
      .with_thread_cache(true),
  );
  let strict_tc_off = strict_default.with_sync(
    SyncOptions::new()
      .with_max_shards(4)
      .with_thread_cache(false),
  );
  let fp_strict_def = Shared::<Pages4K<Slab>>::footprint(&strict_default).unwrap();
  let fp_strict_on = Shared::<Pages4K<Slab>>::footprint(&strict_tc_on).unwrap();
  let fp_strict_off = Shared::<Pages4K<Slab>>::footprint(&strict_tc_off).unwrap();
  assert_eq!(fp_strict_def.heap_bytes(), fp_strict_off.heap_bytes());
  assert_eq!(fp_strict_def.locked_bytes(), fp_strict_on.locked_bytes());
  if has_shards() {
    assert!(fp_strict_on.heap_bytes() > fp_strict_def.heap_bytes());
  }
}

#[test]
fn full_page_stays_full_while_slot_is_at_hand_until_purge() {
  // 4 KiB page with 256-byte slots holds 16 slots.
  const SIZE: usize = 256;
  const SLOTS_PER_PAGE: usize = 4096 / SIZE;

  // 1. LocalArena
  {
    let arena = LocalArena::<Pages4K<Slab>>::try_new(options(256 << 10)).unwrap();
    let mut page_blocks = blocks(&arena, SIZE, SLOTS_PER_PAGE);
    let st = slab_local(&arena);
    assert_eq!(
      (
        st.full_pages(),
        st.partial_pages(),
        st.live_slots(),
        st.cached_slots()
      ),
      (1, 0, SLOTS_PER_PAGE, 0)
    );

    free(&arena, page_blocks.pop().unwrap());
    let st = slab_local(&arena);
    assert_eq!(
      (
        st.full_pages(),
        st.partial_pages(),
        st.live_slots(),
        st.cached_slots(),
        st.free_slots_in_partial_pages()
      ),
      (1, 0, SLOTS_PER_PAGE - 1, 1, 0)
    );

    arena.purge(PurgeMode::ToPool);
    let st = slab_local(&arena);
    assert_eq!(
      (
        st.full_pages(),
        st.partial_pages(),
        st.live_slots(),
        st.cached_slots(),
        st.free_slots_in_partial_pages()
      ),
      (0, 1, SLOTS_PER_PAGE - 1, 0, 1)
    );
    free_all(&arena, page_blocks);
  }

  // 2. Arena
  if has_shards() {
    let arena = Shared::<Pages4K<Slab>>::try_new(options(256 << 10)).unwrap();
    let mut page_blocks = blocks(&arena, SIZE, SLOTS_PER_PAGE);
    let st = slab_sync(&arena);
    assert_eq!(
      (
        st.full_pages(),
        st.partial_pages(),
        st.live_slots(),
        st.cached_slots()
      ),
      (1, 0, SLOTS_PER_PAGE, 0)
    );

    free(&arena, page_blocks.pop().unwrap());
    let st = slab_sync(&arena);
    assert_eq!(
      (
        st.full_pages(),
        st.partial_pages(),
        st.live_slots(),
        st.cached_slots(),
        st.free_slots_in_partial_pages()
      ),
      (1, 0, SLOTS_PER_PAGE - 1, 1, 0)
    );

    arena.purge(PurgeMode::ToPool);
    let st = slab_sync(&arena);
    assert_eq!(
      (
        st.full_pages(),
        st.partial_pages(),
        st.live_slots(),
        st.cached_slots(),
        st.free_slots_in_partial_pages()
      ),
      (0, 1, SLOTS_PER_PAGE - 1, 0, 1)
    );
    free_all(&arena, page_blocks);
  }
}

#[test]
fn try_destroy_busy_count_excludes_cached_slots() {
  // 1. LocalArena: 3 live + 5 cached -> Busy(3)
  {
    let arena = LocalArena::<Pages4K<Hybrid>>::try_new(options(256 << 10)).unwrap();
    let live = blocks(&arena, 64, 3);
    free_all(&arena, blocks(&arena, 64, 5));
    assert_eq!(slab_local(&arena).cached_slots(), 5);

    let busy = arena.try_destroy().unwrap_err();
    assert_eq!(busy.live_allocs(), 3);
    let arena = busy.into_arena();
    free_all(&arena, live);
    assert!(arena.try_destroy().is_ok());
  }

  // 2. Arena: 2 live on main + 4 cached on main + 1 live & 6 cached on an ended worker -> Busy(3)
  {
    let arena = Shared::<Pages4K<Hybrid>>::try_new(options(512 << 10)).unwrap();
    let main_live = blocks(&arena, 64, 2);
    free_all(&arena, blocks(&arena, 64, 4));
    let worker_live = thread::scope(|scope| {
      let worker = Worker::new(scope);
      let kept = worker.run(|| {
        let one = block(&arena, 64);
        free_all(&arena, blocks(&arena, 64, 6));
        one
      });
      worker.end();
      kept
    });
    if has_shards() {
      assert!(slab_sync(&arena).cached_slots() >= 10);
    }

    let busy = arena.try_destroy().unwrap_err();
    assert_eq!(busy.live_allocs(), 3);
    let arena = busy.into_arena();
    free_all(&arena, main_live);
    free(&arena, worker_live);
    assert!(arena.try_destroy().is_ok());
  }
}

#[test]
fn local_borrowed_slice_drawers_lifo_purge_reset_and_destroy() {
  #[derive(Clone, Copy)]
  #[repr(C, align(4096))]
  struct Page([MaybeUninit<u8>; 4096]);

  let mut pages = vec![Page([MaybeUninit::uninit(); 4096]); 32];
  // SAFETY: Contiguous 4 KiB pages viewed as `[MaybeUninit<u8>]`.
  let slice =
    unsafe { core::slice::from_raw_parts_mut(pages.as_mut_ptr().cast(), size_of_val(&*pages)) };
  let opts = ArenaOptions::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(0),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    );
  let mut arena = LocalArena::<Pages4K<Hybrid>>::try_from_slice(slice, opts).unwrap();
  let fresh_free = arena.stats().pool().free_granules();

  // LIFO reuse from drawer
  let a = arena.allocate(layout(64)).unwrap();
  let b = arena.allocate(layout(64)).unwrap();
  // SAFETY: Both live with `layout(64)`.
  unsafe {
    arena.deallocate(a.cast(), layout(64));
    arena.deallocate(b.cast(), layout(64));
  }
  assert_eq!(slab_local(&arena).cached_slots(), 2);
  let r1 = arena.allocate(layout(64)).unwrap();
  let r2 = arena.allocate(layout(64)).unwrap();
  assert_eq!([r1, r2], [b, a]);
  // SAFETY: Both live with `layout(64)`.
  unsafe {
    arena.deallocate(r1.cast(), layout(64));
    arena.deallocate(r2.cast(), layout(64));
  }

  arena.set_slab_empty_page_cache_limit(0);
  let rep = arena.purge(PurgeMode::ToPool);
  assert!(rep.returned_to_pool_bytes() >= 4096);
  assert_eq!(slab_local(&arena).cached_slots(), 0);
  assert_eq!(arena.stats().pool().free_granules(), fresh_free);

  // Reset forgets cached slots and lets try_destroy succeed cleanly.
  free_all(&arena, blocks(&arena, 64, 5));
  assert_eq!(slab_local(&arena).cached_slots(), 5);
  arena.reset();
  assert_eq!(slab_local(&arena).cached_slots(), 0);
  free_all(&arena, blocks(&arena, 64, 3));
  assert_eq!(slab_local(&arena).cached_slots(), 3);
  let before = losses();
  assert!(arena.try_destroy().is_ok());
  assert_eq!(losses(), before);
}

#[test]
fn sync_reset_restores_exhausted_drawer_budget_and_keeps_active_shards() {
  if !has_shards() {
    return;
  }
  let arena = Shared::<Pages4K<Slab>>::try_new(
    options(1 << 20).with_sync(SyncOptions::new().with_max_shards(8)),
  )
  .unwrap();
  let eighth = arena.stats().pool().data_bytes() / 8;
  let arena = &RwLock::new(arena);

  thread::scope(|scope| {
    let workers = [(); 4].map(|()| Worker::new(scope));
    for w in &workers {
      w.run(move || {
        let a = &*arena.read().unwrap();
        for size in [2048, 1024, 512] {
          free_all(a, blocks(a, size, 64));
        }
      });
    }
    let before_reset_bytes = slab_sync(&arena.read().unwrap()).cached_slot_bytes();
    assert!(before_reset_bytes > eighth / 2);
    assert_eq!(
      arena
        .read()
        .unwrap()
        .stats()
        .sync()
        .unwrap()
        .active_shards(),
      4
    );

    // Exhausted budget prevents a 5th thread from caching much before reset.
    let fifth = Worker::new(scope);
    let fifth_before = fifth.run(move || {
      let a = &*arena.read().unwrap();
      let b0 = slab_sync(a).cached_slot_bytes();
      for size in [2048, 1024, 512] {
        free_all(a, blocks(a, size, 64));
      }
      slab_sync(a).cached_slot_bytes() - b0
    });

    arena.write().unwrap().reset();
    let st = arena.read().unwrap().stats();
    assert_eq!(st.slab().unwrap().cached_slots(), 0);
    // All 5 live threads still hold their shards after reset.
    assert_eq!(st.sync().unwrap().active_shards(), 5);

    // After reset, the 5th thread can claim drawer budget freely.
    let fifth_after = fifth.run(move || {
      let a = &*arena.read().unwrap();
      for size in [2048, 1024, 512] {
        free_all(a, blocks(a, size, 64));
      }
      slab_sync(a).cached_slot_bytes()
    });
    assert!(fifth_after > fifth_before && fifth_after > eighth / 4);
  });
}
