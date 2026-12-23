#![cfg(all(
  feature = "mem",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! What an arena loses, and how a program sees it.
//!
//! `losses()` counts for the whole process. So only one test here loses anything, and a leak checker
//! has to be told not to look.

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  ptr::NonNull,
};

use rarena_allocator::mem::{
  BackingKind, DefaultSlabClasses, DefaultTlsfProfile, DestroyError, FallbackGlobal,
  IntrusiveFreelist, LocalEpochArena, LocalHybridArena, LocalSlabArena, LocalSlabEpochArena,
  LocalSlabTlsfArena, LocalTlsfArena, LocalTlsfEpochArena, MemoryOptions, Options, SyncHybridArena,
  losses,
};

const MIB: usize = 1 << 20;
const CAPACITY: usize = 8 * MIB;

type LocalFallback = LocalHybridArena<
  'static,
  DefaultSlabClasses,
  IntrusiveFreelist,
  DefaultTlsfProfile,
  16,
  13,
  true,
  true,
  FallbackGlobal,
>;
type SyncFallback = SyncHybridArena<
  'static,
  16,
  13,
  DefaultSlabClasses,
  IntrusiveFreelist,
  DefaultTlsfProfile,
  true,
  true,
  FallbackGlobal,
>;

fn options() -> Options {
  Options::new().with_memory(
    MemoryOptions::new()
      .with_backing(BackingKind::AlignedHeap)
      .with_virtual_capacity(CAPACITY),
  )
}

fn layout(size: usize) -> Layout {
  Layout::from_size_align(size, 8).unwrap()
}

fn allocate(arena: &impl Allocator, size: usize) -> NonNull<u8> {
  arena.allocate(layout(size)).unwrap().cast()
}

#[test]
fn a_busy_local_arena_comes_back() {
  macro_rules! check {
    ($($arena:ident),+) => {$(
      let arena = <$arena<'static>>::try_new(options()).unwrap();
      let blocks = [allocate(&arena, 64), allocate(&arena, 8)];
      let (arena, err) = arena.try_destroy().unwrap_err();
      assert_eq!(err, DestroyError::Busy { live_allocs: 2 });
      for (block, size) in blocks.into_iter().zip([64, 8]) {
        // SAFETY: The arena came back with its blocks. This one is live, and has this layout.
        unsafe {
          block.write_bytes(0xC3, size);
          arena.deallocate(block, layout(size));
        }
      }
      assert!(arena.try_destroy().is_ok());
    )+};
  }
  check!(
    LocalSlabArena,
    LocalTlsfArena,
    LocalEpochArena,
    LocalSlabTlsfArena,
    LocalTlsfEpochArena,
    LocalSlabEpochArena,
    LocalHybridArena
  );
}

#[test]
fn the_bytes_from_global_are_counted() {
  macro_rules! check {
    ($arena:expr, $stats:expr) => {
      let arena = $arena;
      let stats_of = $stats;
      let live = || {
        let stats = stats_of(&arena);
        (stats.fallback_live_allocs(), stats.fallback_live_bytes())
      };
      let [small, large, larger] = [100, CAPACITY + 1, CAPACITY + MIB].map(layout);

      let first = arena.allocate(large).unwrap();
      assert_eq!(live(), (1, large.size()));
      // SAFETY: The block is live with this layout, and the new one is larger.
      let first = unsafe { arena.grow(first.cast(), large, larger) }.unwrap();
      assert_eq!(live(), (1, larger.size()));

      let second = arena.allocate(small).unwrap();
      assert_eq!(live(), (1, larger.size()));
      // SAFETY: As above. The arena has no room for it.
      let second = unsafe { arena.grow(second.cast(), small, large) }.unwrap();
      assert_eq!(live(), (2, larger.size() + large.size()));

      // SAFETY: The block is live with this layout, and the new one is smaller.
      let first = unsafe { arena.shrink(first.cast(), larger, large) }.unwrap();
      assert_eq!(live(), (2, 2 * large.size()));
      // SAFETY: Both are live with this layout.
      unsafe {
        arena.deallocate(first.cast(), large);
        arena.deallocate(second.cast(), large);
      }
      assert_eq!(live(), (0, 0));
    };
  }
  check!(
    LocalFallback::try_new(options()).unwrap(),
    |arena: &LocalFallback| arena.stats().unwrap()
  );
  check!(
    SyncFallback::try_new(options()).unwrap(),
    |arena: &SyncFallback| arena.stats()
  );
}

#[test]
fn a_free_that_does_nothing_is_counted() {
  macro_rules! check {
    ($($arena:ident $ignored:expr),+ $(,)?) => {$(
      let arena = <$arena<'static>>::try_new(options()).unwrap();
      let ignored = $ignored;
      let outside = 0_u64;
      // SAFETY: Nothing allows this. But the arena only looks the address up, and finds no owner.
      unsafe { arena.deallocate(NonNull::from(&outside).cast(), layout(8)) };
      assert_eq!(ignored(&arena), 1);
      assert_eq!(ignored(&arena), 0);
      let block = allocate(&arena, 8);
      // SAFETY: The block is live with this layout.
      unsafe { arena.deallocate(block, layout(8)) };
      assert_eq!(ignored(&arena), 0);
    )+};
  }
  macro_rules! local {
    ($arena:ident) => {
      |arena: &$arena<'static>| arena.take_diagnostics().unwrap().ignored_frees()
    };
  }
  check!(
    LocalSlabArena local!(LocalSlabArena),
    LocalEpochArena local!(LocalEpochArena),
    LocalSlabTlsfArena local!(LocalSlabTlsfArena),
    LocalTlsfEpochArena local!(LocalTlsfEpochArena),
    LocalSlabEpochArena local!(LocalSlabEpochArena),
    LocalHybridArena local!(LocalHybridArena),
    SyncHybridArena |arena: &SyncHybridArena<'_>| arena.take_diagnostics().ignored_frees(),
  );
}

#[test]
fn a_process_sees_what_it_has_lost() {
  let before = losses();
  let lost = |regions: usize, late_frees: usize| {
    let now = losses();
    assert_eq!(now.regions() - before.regions(), regions);
    assert_eq!(now.bytes() - before.bytes(), regions * CAPACITY);
    assert_eq!(now.late_frees() - before.late_frees(), late_frees);
  };

  // An arena without a live block goes, and so does a borrowed one with a block that nobody frees.
  let arena = <LocalHybridArena<'_>>::try_new(options()).unwrap();
  let block = allocate(&arena, 64);
  // SAFETY: The block is live with this layout.
  unsafe { arena.deallocate(block, layout(64)) };
  drop(arena);
  let mut buffer = vec![MaybeUninit::uninit(); MIB / 4];
  let arena = <LocalSlabArena<'_>>::try_from_slice(&mut buffer, Options::new()).unwrap();
  allocate(&arena, 64);
  drop(arena);
  lost(0, 0);

  let arena = <LocalHybridArena<'_>>::try_new(options()).unwrap();
  let local = allocate(&arena, 64);
  drop(arena);
  lost(1, 0);

  let arena = <SyncHybridArena<'_>>::try_new(options()).unwrap();
  let shared = allocate(&arena, 64);
  drop(arena);
  lost(2, 0);

  // That is why they are lost: both blocks are still valid.
  for block in [local, shared] {
    // SAFETY: Nobody has freed the block.
    unsafe { block.write_bytes(0x3C, 64) };
  }

  #[cfg(all(
    feature = "std",
    target_pointer_width = "64",
    any(target_arch = "x86_64", target_arch = "aarch64"),
    any(
      all(target_os = "linux", target_env = "gnu"),
      all(target_os = "windows", target_env = "msvc"),
      target_os = "macos"
    )
  ))]
  {
    use rarena_allocator::mem::{LocalHybridInner, tls::define_tls_arena};

    define_tls_arena!(struct Scratch: LocalHybridInner<'static>;);

    std::thread::spawn(|| {
      // SAFETY: Nothing allows this, and nothing happens, because the handle has no arena.
      unsafe { Scratch::new().deallocate(layout(8).dangling_ptr(), layout(8)) };
      Scratch::init(options()).unwrap();
      allocate(&Scratch::new(), 64);
    })
    .join()
    .unwrap();
    lost(3, 1);
  }
}
