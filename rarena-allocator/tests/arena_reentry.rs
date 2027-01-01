#![cfg(all(feature = "arena", feature = "std"))]

use core::{
  alloc::{Allocator, GlobalAlloc, Layout},
  any::Any,
  cell::{Cell, RefCell},
  ptr::{self, NonNull},
  sync::atomic::{AtomicBool, Ordering},
};
use std::{
  alloc::System,
  rc::Rc,
  sync::{Arc, mpsc},
  thread::JoinHandle,
};

use rarena_allocator::arena::{
  Arena as SharedArena, ArenaOptions, ArenaStats, BackingKind, Config, DestroyError, Epoch,
  EpochOptions, Hybrid, InitError, LocalArena, LocalEpochArena, LocalHybridArena, LocalSlabArena,
  LocalTlsfArena, MemoryOptions, PurgeMode, Slab, SlabEpoch, SlabTlsf, SyncOptions, Tlsf,
  TlsfEpoch, TlsfOptions,
};

mod support;

use support::config::{ClassList, Classes, Detailed, Fallback, Pages4K};

struct HookAllocator;

thread_local! {
  static THREAD_ALLOC_CALLS: Cell<usize> = const { Cell::new(0) };
  static IN_HOOK: Cell<bool> = const { Cell::new(false) };
  static FAIL_NEXT_GLOBAL: Cell<bool> = const { Cell::new(false) };
  static ON_ALLOC_HOOK: Cell<Option<fn()>> = const { Cell::new(None) };
  static ON_DEALLOC_HOOK: Cell<Option<fn()>> = const { Cell::new(None) };
}

fn bump_thread_allocs() {
  let _ = THREAD_ALLOC_CALLS.try_with(|c| c.set(c.get().wrapping_add(1)));
}

type HookSlot = std::thread::LocalKey<Cell<Option<fn()>>>;

fn run_hook(slot: &'static HookSlot) {
  let _ = IN_HOOK.try_with(|in_hook| {
    if in_hook.get() {
      return;
    }
    if let Ok(Some(hook)) = slot.try_with(|h| h.take()) {
      in_hook.set(true);
      hook();
      in_hook.set(false);
    }
  });
}

// SAFETY: delegates all actual allocations to std::alloc::System with optional deterministic
// test-only hooks and failure injection.
unsafe impl GlobalAlloc for HookAllocator {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    bump_thread_allocs();
    run_hook(&ON_ALLOC_HOOK);
    if FAIL_NEXT_GLOBAL
      .try_with(|f| f.replace(false))
      .unwrap_or(false)
    {
      return ptr::null_mut();
    }
    // SAFETY: delegated to System.
    unsafe { System.alloc(layout) }
  }

  unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
    bump_thread_allocs();
    run_hook(&ON_ALLOC_HOOK);
    if FAIL_NEXT_GLOBAL
      .try_with(|f| f.replace(false))
      .unwrap_or(false)
    {
      return ptr::null_mut();
    }
    // SAFETY: delegated to System.
    unsafe { System.alloc_zeroed(layout) }
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    run_hook(&ON_DEALLOC_HOOK);
    // SAFETY: delegated to System.
    unsafe { System.dealloc(ptr, layout) }
  }

  unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
    bump_thread_allocs();
    run_hook(&ON_ALLOC_HOOK);
    if FAIL_NEXT_GLOBAL
      .try_with(|f| f.replace(false))
      .unwrap_or(false)
    {
      return ptr::null_mut();
    }
    // SAFETY: delegated to System.
    unsafe { System.realloc(ptr, layout, new_size) }
  }
}

#[global_allocator]
static GLOBAL: HookAllocator = HookAllocator;

/// What the code that `Global` calls finds: the arena that waits for `Global`, a block in its region,
/// and one that `Global` served earlier.
struct Nested<A> {
  arena: Rc<A>,
  region: NonNull<u8>,
  fallback: NonNull<u8>,
}

const SMALL: Layout = Layout::new::<[u64; 8]>();
const MEDIUM: Layout = Layout::new::<[u64; 16]>();
/// No region of these tests holds it.
const LARGE: Layout = Layout::new::<[u64; 16 * 1024]>();

/// While an arena waits for `Global`, code that `Global` calls allocates, resizes and frees in the same
/// arena, and controls it. Only what the region cannot serve is refused.
macro_rules! test_nested_calls {
  ($($test:ident: $arena:ty, $capacity:expr, |$a:ident| $control:block;)+) => {$(
    #[test]
    fn $test() {
      thread_local! {
        static NESTED: RefCell<Option<Nested<$arena>>> = const { RefCell::new(None) };
      }

      fn hook() {
        let Nested { arena, region, fallback } = NESTED.take().unwrap();
        let block = arena.allocate(SMALL).unwrap();
        // SAFETY: The block is live with the old layout, and the other two with theirs. Nobody else
        // frees them.
        let block = unsafe {
          block.cast::<u64>().as_ptr().write(0x5A5A);
          let block = arena.grow_zeroed(block.cast(), SMALL, MEDIUM).unwrap().cast::<u64>();
          assert_eq!(block.as_ptr().read(), 0x5A5A);
          arena.deallocate(region, SMALL);
          arena.deallocate(fallback, LARGE);
          assert!(arena.grow(block.cast(), MEDIUM, LARGE).is_err());
          block
        };
        assert!(arena.allocate(LARGE).is_err());

        let stats = arena.stats();
        assert_eq!((stats.region_live_allocs(), stats.fallback_live_allocs()), (1, 0));
        assert_eq!(stats.metrics().unwrap().failed_alloc_count(), 2);
        assert_eq!(arena.take_diagnostics().oom_events(), 2);
        arena.purge(PurgeMode::ToPool);
        let $a = &*arena;
        let _ = $a;
        $control
        // SAFETY: The block is still live.
        unsafe {
          assert_eq!(block.as_ptr().read(), 0x5A5A);
          arena.deallocate(block.cast(), MEDIUM);
        }
      }

      let arena = Rc::new(<$arena>::try_new(options($capacity)).unwrap());
      let region = arena.allocate(SMALL).unwrap().cast();
      let fallback = arena.allocate(LARGE).unwrap().cast();
      NESTED.set(Some(Nested { arena: Rc::clone(&arena), region, fallback }));
      ON_ALLOC_HOOK.set(Some(hook));
      let block = arena.allocate(LARGE).unwrap().cast::<u8>();
      assert!(NESTED.take().is_none(), "nobody has called the hook");

      let stats = arena.stats();
      assert_eq!((stats.region_live_allocs(), stats.fallback_live_allocs()), (0, 1));
      assert_eq!(stats.fallback_live_bytes(), LARGE.size());
      assert_eq!(arena.take_diagnostics().fallback_events(), 1);
      // The arena waits for nothing now, so `Global` serves it again.
      let other = arena.allocate(LARGE).unwrap().cast::<u8>();
      for block in [block, other] {
        // SAFETY: Both blocks are live with this layout.
        unsafe { arena.deallocate(block, LARGE) };
      }
      assert!(Rc::into_inner(arena).unwrap().try_destroy().is_ok());
    }
  )+};
}

struct Small4K;
impl ClassList for Small4K {
  const SIZES: &'static [usize] = &[16, 32, 64, 128, 256, 512, 1024, 2048];
}

fn options(capacity: usize) -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(capacity),
    )
    .with_epoch(EpochOptions::new().with_chunk_size(4096))
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(8192),
    )
}

test_nested_calls!(
  nested_calls_use_an_epoch_arena:
    LocalArena<'static, Detailed<Fallback<Pages4K<Epoch>>>>,
    4 * 4096,
    |arena| {
      arena.advance_epoch();
      arena.reset_idle_epochs();
      assert_eq!(arena.try_reset_epochs().unwrap_err().live_allocs(), 1);
    };
  nested_calls_use_a_tlsf_arena:
    LocalArena<'static, Detailed<Fallback<Tlsf>>>,
    4096,
    |arena| {};
  nested_calls_use_a_slab_arena:
    LocalArena<'static, Detailed<Fallback<Slab>>>,
    256 * 1024,
    |arena| {
      arena.set_slab_empty_page_cache_limit(0);
    };
  nested_calls_use_a_hybrid_arena:
    LocalArena<'static, Detailed<Fallback<Classes<Pages4K<Hybrid>, Small4K>>>>,
    12 * 4096,
    |arena| {
      arena.set_tlsf_empty_span_cache_limit(0);
      let view = arena.epoch();
      let block = view.allocate(SMALL).unwrap();
      arena.advance_epoch();
      // SAFETY: The block is live, and either view frees it.
      unsafe { arena.deallocate(block.cast(), SMALL) };
      arena.try_reset_epochs().unwrap();
    };
);

/// Allocates small blocks and fills each one with its number.
fn small_blocks(arena: &impl Allocator, numbers: core::ops::Range<u64>) -> Vec<NonNull<u64>> {
  numbers
    .map(|number| {
      let block = arena.allocate(SMALL).unwrap().cast::<u64>();
      // SAFETY: The block is new, and `SMALL` has eight words.
      unsafe { block.cast::<[u64; 8]>().write([number; 8]) };
      block
    })
    .collect()
}

/// An arena whose drawers the code that `Global` calls stirs up.
trait Stir: Allocator {
  fn purge(&self);
  fn stats(&self) -> ArenaStats;
  fn destroy(self) -> bool;

  fn stir(&self) {
    // More than lie at hand, and in between the drawers go back to the pages.
    let blocks = small_blocks(&self, 100..120);
    for (number, block) in (100..).zip(blocks) {
      if number == 110 {
        self.purge();
      }
      // SAFETY: The block is live and has its number in it.
      unsafe {
        assert_eq!(block.cast::<[u64; 8]>().read(), [number; 8]);
        self.deallocate(block.cast(), SMALL);
      }
    }
  }
}

macro_rules! impl_stir {
  ($($arena:ident),+) => {$(
    impl<C: Config> Stir for $arena<'static, C> {
      fn purge(&self) {
        let _ = $arena::purge(self, PurgeMode::ToPool);
      }
      fn stats(&self) -> ArenaStats {
        $arena::stats(self)
      }
      fn destroy(self) -> bool {
        self.try_destroy().is_ok()
      }
    }
  )+};
}

impl_stir!(LocalArena, SharedArena);

/// Runs `stir` each time that the arena asks `Global` for something or gives it something back: for a block that the
/// region cannot hold, for one that leaves the region, and when both of them are freed.
///
/// Runs `settle` in between. After that, nobody else uses the arena.
fn while_global_works<A: Stir + 'static>(arena: A, stir: fn(), settle: fn()) {
  let arena = Rc::new(arena);
  WAITING.set(Some(Rc::clone(&arena) as Rc<dyn Any>));
  let mut live = small_blocks(&*arena, 0..10);
  let grown = small_blocks(&*arena, 10..11).remove(0);
  for block in small_blocks(&*arena, 11..16) {
    // SAFETY: The block is live, and nobody else frees it.
    unsafe { arena.deallocate(block.cast(), SMALL) };
  }
  assert!(arena.stats().slab().unwrap().cached_slots() >= 5);

  ON_ALLOC_HOOK.set(Some(stir));
  let large = arena.allocate(LARGE).unwrap().cast::<u8>();
  assert!(ON_ALLOC_HOOK.get().is_none(), "nobody has called the hook");
  settle();
  // This block leaves the arena, and its slot comes back after the nested call.
  ON_ALLOC_HOOK.set(Some(stir));
  // SAFETY: The block is live with the old layout.
  let grown = unsafe { arena.grow(grown.cast(), SMALL, LARGE) }.unwrap();
  assert!(ON_ALLOC_HOOK.get().is_none(), "nobody has called the hook");
  settle();
  // SAFETY: Both blocks are live with this layout. The first bytes of the second have come along.
  unsafe {
    assert_eq!(grown.cast::<[u64; 8]>().read(), [10; 8]);
    for block in [large, grown.cast()] {
      ON_DEALLOC_HOOK.set(Some(stir));
      arena.deallocate(block, LARGE);
      assert!(
        ON_DEALLOC_HOOK.get().is_none(),
        "nobody has called the hook"
      );
      settle();
    }
  }
  assert_eq!(arena.stats().total_live_allocs(), 10);

  // A block that lay at hand twice would have two numbers now.
  live.extend(small_blocks(&*arena, 10..60));
  for (number, block) in (0..).zip(live) {
    // SAFETY: The block is live and has its number in it.
    unsafe {
      assert_eq!(block.cast::<[u64; 8]>().read(), [number; 8]);
      arena.deallocate(block.cast(), SMALL);
    }
  }
  WAITING.take();
  assert!(Rc::into_inner(arena).unwrap().destroy());
}

thread_local! {
  /// The arena that waits for `Global`.
  static WAITING: RefCell<Option<Rc<dyn Any>>> = const { RefCell::new(None) };
}

fn with_the_waiting<A: 'static>(f: impl FnOnce(&A)) {
  WAITING.with_borrow(|arena| f(arena.as_ref().unwrap().downcast_ref().unwrap()));
}

/// While an operation waits for `Global`, code that `Global` calls takes blocks out of the drawers of the
/// same arena, puts others in, and empties them. The operation finds the drawers as they are then.
#[test]
fn a_nested_call_changes_what_lies_at_hand() {
  fn check<C: Config>(capacity: usize) {
    let opts = options(capacity);
    let arena = LocalArena::<C>::try_new(opts).unwrap();
    while_global_works(arena, || with_the_waiting(LocalArena::<C>::stir), || {});
    let arena = SharedArena::<C>::try_new(opts).unwrap();
    while_global_works(arena, || with_the_waiting(SharedArena::<C>::stir), || {});
  }

  check::<Fallback<Slab>>(256 * 1024);
  check::<Fallback<Classes<Pages4K<Hybrid>, Small4K>>>(12 * 4096);
}

/// While an operation of a shared arena waits for `Global`, code that `Global` calls uses eight other arenas. So this
/// thread loses its shard, and another thread takes it, with the drawers. What the operation still has to do, it does
/// without them.
#[test]
fn a_nested_call_gives_the_shard_to_another_thread() {
  type Arena<C> = SharedArena<'static, C>;

  /// A thread that uses an arena until this is dropped.
  struct Taker {
    stop: Arc<AtomicBool>,
    thread: Option<JoinHandle<()>>,
  }

  impl Taker {
    fn new<C: Config>(arena: &Arena<C>) -> Self {
      struct SendPtr<T>(*const T);
      // SAFETY: Threads share an arena.
      unsafe impl<T: Sync> Send for SendPtr<T> {}
      impl<T> SendPtr<T> {
        fn get(&self) -> *const T {
          self.0
        }
      }

      let stop = Arc::new(AtomicBool::new(false));
      let (begins, has_begun) = mpsc::channel();
      let (arena, stopped) = (SendPtr(ptr::from_ref(arena)), Arc::clone(&stop));
      let thread = std::thread::spawn(move || {
        // SAFETY: The arena is there for as long as this thread runs.
        let arena = unsafe { &*arena.get() };
        while !stopped.load(Ordering::Relaxed) {
          for (number, block) in (200..).zip(small_blocks(arena, 200..207)) {
            // SAFETY: The block is live and has its number in it.
            unsafe {
              assert_eq!(block.cast::<[u64; 8]>().read(), [number; 8]);
              arena.deallocate(block.cast(), SMALL);
            }
          }
          let _ = begins.send(());
          std::thread::yield_now();
        }
      });
      has_begun.recv().unwrap();
      Self {
        stop,
        thread: Some(thread),
      }
    }
  }

  impl Drop for Taker {
    fn drop(&mut self) {
      self.stop.store(true, Ordering::Relaxed);
      self.thread.take().unwrap().join().unwrap();
    }
  }

  thread_local! {
    static OTHERS: RefCell<Vec<Arena<Pages4K<Slab>>>> = const { RefCell::new(Vec::new()) };
    static TAKER: RefCell<Option<Taker>> = const { RefCell::new(None) };
  }

  fn check<C: Config>(capacity: usize) {
    let stir = || {
      OTHERS.with_borrow(|others| {
        for arena in others {
          for block in small_blocks(arena, 0..3) {
            // SAFETY: The block is live, and nobody else frees it.
            unsafe { arena.deallocate(block.cast(), SMALL) };
          }
        }
      });
      with_the_waiting(|arena: &Arena<C>| {
        TAKER.set(Some(Taker::new(arena)));
        let sync = arena.stats().sync().unwrap();
        assert!(sync.active_shards() == 1 || sync.free_shards() == 1);
      });
    };
    let others = || Arena::try_new(options(64 * 1024)).unwrap();
    OTHERS.set(std::iter::repeat_with(others).take(8).collect());
    // A thread that has found no shard looks for one again with every block.
    let sync = SyncOptions::new()
      .with_max_shards(1)
      .with_remote_drain_batch(0);
    let arena = Arena::<C>::try_new(options(capacity).with_sync(sync)).unwrap();
    while_global_works(arena, stir, || drop(TAKER.take()));
    OTHERS.take();
  }

  check::<Fallback<Slab>>(256 * 1024);
  check::<Fallback<Classes<Pages4K<Hybrid>, Small4K>>>(16 * 4096);
}

/// A shared arena asks `Global` for nothing once it is there: not for its drawers, not when a thread takes a shard, and
/// not when it refuses something.
#[test]
fn a_shared_arena_allocates_nothing_after_the_start() {
  const COUNT: usize = if cfg!(miri) { 40 } else { 200 };

  fn work(arena: &impl Allocator) -> usize {
    let before = THREAD_ALLOC_CALLS.get();
    let mut taken = [None; COUNT];
    for round in 0..if cfg!(miri) { 1 } else { 6 } {
      for (at, place) in taken.iter_mut().enumerate() {
        let layout = Layout::from_size_align(8 << ((at + round) % 9), 8).unwrap();
        *place = arena.allocate(layout).ok().map(|block| (block, layout));
      }
      for (block, layout) in taken.iter_mut().filter_map(Option::take) {
        // SAFETY: The block is live, and nobody else frees it.
        unsafe { arena.deallocate(block.cast(), layout) };
      }
      assert!(arena.allocate(LARGE).is_err());
    }
    THREAD_ALLOC_CALLS.get() - before
  }

  let capacity = 48 * 4096;
  let memory = options(capacity).memory();
  let drawers = SyncOptions::new()
    .with_max_shards(2)
    .with_thread_cache(true);
  for opts in [
    options(capacity),
    // `strict` locks the memory, and not every system lets a test do that.
    ArenaOptions::strict(capacity).with_memory(memory),
    ArenaOptions::strict(capacity)
      .with_memory(memory)
      .with_sync(drawers),
  ] {
    let arena = SharedArena::<Classes<Pages4K<Slab>, Small4K>>::try_new(opts).unwrap();
    assert_eq!(work(&arena), 0);
    std::thread::scope(|scope| {
      let threads = [(); 3].map(|()| scope.spawn(|| work(&arena)));
      for thread in threads {
        assert_eq!(thread.join().unwrap(), 0);
      }
    });
    assert_eq!(arena.stats().region_live_allocs(), 0);
  }
}

#[test]
fn r64_global_to_global_realloc_failure_increments_failed_and_oom() {
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(4 * 4096),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(1)
        .with_max_chunks(Some(1)),
    );
  let arena = LocalArena::<Detailed<Fallback<Pages4K<Epoch>>>>::try_new(opts).unwrap();

  // Allocate directly on Global via fallback. The two granules that an empty arena has are too few.
  let l12k = Layout::from_size_align(12_288, 8).unwrap();
  let l16k = Layout::from_size_align(16384, 8).unwrap();
  let l4k = Layout::from_size_align(4096, 8).unwrap();
  let blk = arena.allocate(l12k).expect("fallback alloc");
  // SAFETY: blk is live with 12288 bytes.
  unsafe { blk.cast::<u8>().as_ptr().write_bytes(0x5C, 12_288) };
  let _ = arena.take_diagnostics();

  // Inject Global failure on grow, grow_zeroed, and shrink!
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: blk is live on Global with l12k.
  assert!(unsafe { arena.grow(blk.cast(), l12k, l16k) }.is_err());

  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: blk is live on Global with l12k.
  assert!(unsafe { arena.grow_zeroed(blk.cast(), l12k, l16k) }.is_err());

  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: blk is live on Global with l12k.
  assert!(unsafe { arena.shrink(blk.cast(), l12k, l4k) }.is_err());

  // Entire previous Global block remains intact.
  // SAFETY: failed reallocs preserve the entire previous block.
  unsafe {
    let slice = core::slice::from_raw_parts(blk.cast::<u8>().as_ptr(), 12_288);
    assert!(slice.iter().all(|&b| b == 0x5C));
  }

  let st = arena.stats();
  let m = st.metrics().unwrap();
  assert_eq!(st.fallback_live_allocs(), 1);
  assert_eq!(m.failed_alloc_count(), 3);
  assert_eq!(m.realloc_count(), 0);
  let diag = arena.take_diagnostics();
  assert_eq!(diag.oom_events(), 3);
  assert_eq!(diag.fallback_events(), 0);

  // SAFETY: blk is live on Global with l12k.
  unsafe { arena.deallocate(blk.cast(), l12k) };
  assert_eq!(arena.stats().total_live_allocs(), 0);
}

#[cfg(all(
  not(target_family = "wasm"),
  any(
    all(
      target_os = "linux",
      target_pointer_width = "64",
      any(target_env = "gnu", target_env = "musl"),
      any(
        target_arch = "x86_64",
        target_arch = "aarch64",
        target_arch = "riscv64"
      )
    ),
    all(
      target_os = "macos",
      any(target_arch = "aarch64", target_arch = "x86_64")
    ),
    all(
      target_os = "windows",
      target_env = "msvc",
      target_vendor = "pc",
      any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(
      target_os = "freebsd",
      target_pointer_width = "64",
      any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(
      target_os = "netbsd",
      target_pointer_width = "64",
      any(target_arch = "x86_64", target_arch = "aarch64")
    ),
  )
))]
#[test]
fn nested_calls_use_a_thread_local_handle() {
  rarena_allocator::thread_local_arena! { struct Scratch: Detailed<Fallback<Pages4K<Epoch>>>; }

  fn live() -> Option<usize> {
    Scratch.with(|arena| arena.stats().total_live_allocs())
  }

  /// The slot is still empty while `init` makes an arena, so the nested one comes first.
  fn during_init() {
    assert_eq!(live(), None);
    assert_eq!(Scratch.try_destroy(), Err(DestroyError::NoArena));
    Scratch.init(options(4 * 4096)).unwrap();
  }

  /// The arena has no live block, but it waits for `Global`.
  fn during_an_allocation() {
    assert_eq!(live(), Some(0));
    assert_eq!(
      Scratch.init(options(4 * 4096)),
      Err(InitError::AlreadyInitialized)
    );
    assert_eq!(Scratch.try_destroy(), Err(DestroyError::InUse));
  }

  /// The arena has left the slot before its memory goes back, so there is room for another one.
  fn during_the_end() {
    assert_eq!(live(), None);
    assert!(Scratch.allocate(SMALL).is_err());
    Scratch.init(options(4 * 4096)).unwrap();
  }

  std::thread::spawn(|| {
    ON_ALLOC_HOOK.set(Some(during_init));
    assert_eq!(
      Scratch.init(options(4 * 4096)),
      Err(InitError::AlreadyInitialized)
    );

    ON_ALLOC_HOOK.set(Some(during_an_allocation));
    let block = Scratch.allocate(LARGE).unwrap();
    assert!(ON_ALLOC_HOOK.get().is_none());
    let Err(DestroyError::Busy(busy)) = Scratch.try_destroy() else {
      panic!("the block is live");
    };
    assert_eq!(busy.live_allocs(), 1);
    // SAFETY: The block is live with this layout.
    unsafe { Scratch.deallocate(block.cast(), LARGE) };

    ON_DEALLOC_HOOK.set(Some(during_the_end));
    Scratch.try_destroy().unwrap();
    assert_eq!(live(), Some(0));
    Scratch.try_destroy().unwrap();
    assert_eq!(live(), None);
  })
  .join()
  .unwrap();
}

#[test]
fn c10_w3_zero_harness_allocations_during_timed_window() {
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(512 * 1024),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(2),
    );
  let arena = LocalEpochArena::try_new(opts).unwrap();
  let mut bufs: Vec<(NonNull<u8>, Layout)> = Vec::with_capacity(14);
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l256 = Layout::from_size_align(256, 8).unwrap();

  let before = THREAD_ALLOC_CALLS.with(Cell::get);
  for _ in 0..8 {
    bufs.clear();
    for _ in 0..12 {
      let p = arena.allocate(l64).unwrap().cast::<u8>();
      bufs.push((p, l64));
    }
    for _ in 0..2 {
      let p = arena.allocate(l64).unwrap().cast::<u8>();
      // SAFETY: p is live with l64.
      let p = unsafe { arena.grow(p, l64, l256) }.unwrap().cast::<u8>();
      bufs.push((p, l256));
    }
    while let Some((p, l)) = bufs.pop() {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p, l) };
    }
  }
  let after = THREAD_ALLOC_CALLS.with(Cell::get);
  assert_eq!(
    after - before,
    0,
    "W3 hot loop on rarena must perform 0 Global allocations"
  );
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

#[test]
fn r64_tlsf_global_realloc_failure_increments_failed_and_oom() {
  let handle = LocalArena::<Detailed<Fallback<Tlsf>>>::try_new(options(4096)).unwrap();
  let l64 = Layout::from_size_align(64, 8).unwrap();
  let l8k = Layout::from_size_align(8192, 8).unwrap();
  let reg = handle.allocate(l64).unwrap();
  let fb = handle.allocate(l8k).expect("fallback alloc");
  let _ = handle.take_diagnostics();

  // Inject Global -> Global realloc failures and confirm failed_alloc_count & oom_events increment.
  let l16k = Layout::from_size_align(16384, 8).unwrap();
  let l4k = Layout::from_size_align(4096, 8).unwrap();
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: fb is live on Global with l8k.
  assert!(unsafe { handle.grow(fb.cast(), l8k, l16k) }.is_err());
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: fb is live on Global with l8k.
  assert!(unsafe { handle.grow_zeroed(fb.cast(), l8k, l16k) }.is_err());
  FAIL_NEXT_GLOBAL.with(|f| f.set(true));
  // SAFETY: fb is live on Global with l8k.
  assert!(unsafe { handle.shrink(fb.cast(), l8k, l4k) }.is_err());

  assert_eq!(handle.stats().metrics().unwrap().failed_alloc_count(), 3);
  assert_eq!(handle.take_diagnostics().oom_events(), 3);

  // SAFETY: fb and reg are live with l8k and l64.
  unsafe {
    handle.deallocate(fb.cast(), l8k);
    handle.deallocate(reg.cast(), l64);
  }
  assert_eq!(handle.stats().total_live_allocs(), 0);
}

#[test]
fn c10_w4_w5_zero_harness_allocations_rarena_and_rlsf() {
  let opts = ArenaOptions::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(512 * 1024),
  );
  let arena = LocalTlsfArena::try_new(opts).unwrap();
  let mut live: Vec<(NonNull<u8>, Layout)> = Vec::with_capacity(64);
  let l_small = Layout::from_size_align(128, 8).unwrap();
  let l_snap = Layout::from_size_align(64 * 1024, 64).unwrap();
  let l_a0 = Layout::from_size_align(64, 16).unwrap();
  let l_a1 = Layout::from_size_align(256, 64).unwrap();
  let l_a2 = Layout::from_size_align(32, 16).unwrap();

  let before_rarena = THREAD_ALLOC_CALLS.with(Cell::get);
  for _ in 0..4 {
    live.clear();
    for _ in 0..32 {
      live.push((arena.allocate(l_small).unwrap().cast(), l_small));
    }
    let snap = arena.allocate(l_snap).unwrap().cast();
    // SAFETY: snap is live with l_snap.
    unsafe { arena.deallocate(snap, l_snap) };
    for (p, l) in live.drain(..) {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p, l) };
    }
    let p = arena.allocate(l_a0).unwrap().cast();
    // SAFETY: p is live with l_a0 -> l_a1 -> l_a2.
    unsafe {
      let p = arena.grow(p, l_a0, l_a1).unwrap().cast();
      let p = arena.shrink(p, l_a1, l_a2).unwrap().cast();
      arena.deallocate(p, l_a2);
    }
  }
  let after_rarena = THREAD_ALLOC_CALLS.with(Cell::get);
  assert_eq!(
    after_rarena - before_rarena,
    0,
    "W4/W5 hot loops on LocalTlsfArena must perform 0 Global allocations"
  );
  assert_eq!(arena.stats().region_live_allocs(), 0);

  // Third-party rlsf 0.2 uses integer-to-pointer casts and header alignment assumptions
  // incompatible with Miri's strict-provenance and symbolic-alignment checks.
  #[cfg(not(miri))]
  {
    use core::mem::MaybeUninit;

    let mut rlsf_buf = vec![MaybeUninit::<u8>::uninit(); 512 * 1024];
    #[cfg(target_pointer_width = "64")]
    let mut rlsf_pool = rlsf::Tlsf::<u32, u32, 28, 32>::new();
    #[cfg(target_pointer_width = "32")]
    let mut rlsf_pool = rlsf::Tlsf::<u32, u32, 25, 32>::new();
    rlsf_pool.insert_free_block(&mut rlsf_buf);

    let before_rlsf = THREAD_ALLOC_CALLS.with(Cell::get);
    for _ in 0..4 {
      live.clear();
      for _ in 0..32 {
        live.push((rlsf_pool.allocate(l_small).unwrap(), l_small));
      }
      let snap = rlsf_pool.allocate(l_snap).unwrap();
      // SAFETY: snap is live with l_snap.align().
      unsafe { rlsf_pool.deallocate(snap, l_snap.align()) };
      for (p, l) in live.drain(..) {
        // SAFETY: p is live with l.align().
        unsafe { rlsf_pool.deallocate(p, l.align()) };
      }
      let p = rlsf_pool.allocate(l_a0).unwrap();
      let q = rlsf_pool.allocate(l_a1).unwrap();
      // SAFETY: p and q are disjoint live rlsf blocks.
      unsafe {
        ptr::copy_nonoverlapping(p.as_ptr(), q.as_ptr(), l_a0.size());
        rlsf_pool.deallocate(p, l_a0.align());
        let r = rlsf_pool.allocate(l_a2).unwrap();
        ptr::copy_nonoverlapping(q.as_ptr(), r.as_ptr(), l_a2.size());
        rlsf_pool.deallocate(q, l_a1.align());
        rlsf_pool.deallocate(r, l_a2.align());
      }
    }
    let after_rlsf = THREAD_ALLOC_CALLS.with(Cell::get);
    assert_eq!(
      after_rlsf - before_rlsf,
      0,
      "W4/W5 hot loops on rlsf must perform 0 Global allocations"
    );
  }
}

#[test]
fn slab_zero_harness_allocs() {
  let mut stack: Vec<(NonNull<u8>, Layout)> = Vec::with_capacity(64);
  let l128 = Layout::from_size_align(128, 8).unwrap();
  let arena = LocalSlabArena::try_new(options(256 * 1024)).unwrap();
  let before = THREAD_ALLOC_CALLS.with(Cell::get);
  for _ in 0..4 {
    stack.clear();
    for _ in 0..32 {
      stack.push((arena.allocate(l128).unwrap().cast(), l128));
    }
    while let Some((p, l)) = stack.pop() {
      // SAFETY: p is live with l.
      unsafe { arena.deallocate(p, l) };
    }
  }
  let after = THREAD_ALLOC_CALLS.with(Cell::get);
  assert_eq!(
    after - before,
    0,
    "W1/W2 hot loop on LocalSlabArena must perform 0 Global allocations"
  );
}

#[test]
fn hybrid_zero_harness_allocs() {
  // Verify zero Global allocations across Slab, TLSF, HugeSpan, and Epoch in LocalHybridArena.
  let hot_opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(2 * 1024 * 1024),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(2),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(256 * 1024)
        .with_huge_direct_threshold(256 * 1024),
    );
  let arena = LocalHybridArena::try_new(hot_opts).unwrap();
  let l_slab = Layout::from_size_align(128, 8).unwrap();
  let l_tlsf = Layout::from_size_align(16 * 1024, 64).unwrap();
  let l_huge = Layout::from_size_align(256 * 1024, 64 * 1024).unwrap();

  let before = THREAD_ALLOC_CALLS.with(Cell::get);
  for _ in 0..8 {
    let s = arena.allocate(l_slab).unwrap();
    let t = arena.allocate(l_tlsf).unwrap();
    let h = arena.allocate(l_huge).unwrap();
    let e = arena.epoch().allocate(l_slab).unwrap();
    // SAFETY: All four blocks are live with their layouts.
    unsafe {
      arena.deallocate(s.cast(), l_slab);
      arena.deallocate(t.cast(), l_tlsf);
      arena.deallocate(h.cast(), l_huge);
      arena.epoch().deallocate(e.cast(), l_slab);
    }
  }
  let after = THREAD_ALLOC_CALLS.with(Cell::get);
  assert_eq!(
    after - before,
    0,
    "LocalHybridArena hot loop must perform 0 Global allocations"
  );
  assert_eq!(arena.stats().region_live_allocs(), 0);
}

/// What the docs of `ArenaOptions::strict` promise. Locked memory needs a limit that not every system has, so
/// these arenas have the same memory without the lock.
#[test]
fn an_arena_without_a_fallback_asks_nobody_for_memory() {
  // Miri takes milliseconds for each block, and there are 14 arenas.
  let (capacity, smallest) = if cfg!(miri) {
    (128 << 10, 2048)
  } else {
    (256 << 10, 32)
  };
  macro_rules! check {
    ($arena:ident<$engines:ident>) => {{
      let arena = $arena::<Detailed<Pages4K<$engines>>>::try_new(options(capacity)).unwrap();
      let mut blocks = Vec::with_capacity(16 << 10);
      // The standard library registers a destructor when a thread uses a shared arena for the first
      // time. The docs name this exception.
      let first = arena.allocate(SMALL).unwrap();
      // SAFETY: The block is live with this layout.
      unsafe { arena.deallocate(first.cast(), SMALL) };

      let before = THREAD_ALLOC_CALLS.with(Cell::get);
      for _ in 0..2 {
        for size in [smallest, 2048, 20_000, 70_000] {
          let layout = Layout::from_size_align(size, 16).unwrap();
          while let Ok(block) = arena.allocate(layout) {
            blocks.push((block.cast::<u8>(), layout));
          }
        }
        for (block, layout) in blocks.drain(..) {
          // SAFETY: Each block is freed once, with its layout.
          unsafe { arena.deallocate(block, layout) };
        }
        arena.purge(PurgeMode::ToPool);
      }
      assert_eq!(arena.stats().total_live_allocs(), 0);
      assert_ne!(arena.take_diagnostics().oom_events(), 0);
      assert_eq!(
        THREAD_ALLOC_CALLS.with(Cell::get),
        before,
        concat!(stringify!($arena), " with ", stringify!($engines))
      );
    }};
  }
  macro_rules! check_all {
    ($($engines:ident),*) => {$(
      check!(LocalArena<$engines>);
      check!(SharedArena<$engines>);
    )*};
  }
  check_all!(Slab, Tlsf, Epoch, SlabTlsf, TlsfEpoch, SlabEpoch, Hybrid);
}
