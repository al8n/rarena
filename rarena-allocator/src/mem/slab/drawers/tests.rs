use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  ptr::NonNull,
};

use super::{
  super::super::{
    Hybrid, LocalArena, Options, PurgeMode, Slab, TlsfOptions,
    config::{ClassTable, Config},
    granule::MetadataLayout,
    options::EpochOptions,
    test_config::{Bits, ClassList, Classes, Pages4K},
  },
  DRAWERS, Drawer, Drawers, LARGEST, STEP,
};

#[repr(C, align(4096))]
struct Page([MaybeUninit<u8>; 4096]);

fn pages(count: usize) -> Vec<Page> {
  let page = || Page([MaybeUninit::new(0xA5); 4096]);
  std::iter::repeat_with(page).take(count).collect()
}

fn bytes(pages: &mut [Page]) -> &mut [MaybeUninit<u8>] {
  let len = size_of_val(pages);
  // SAFETY: A page is nothing but its bytes.
  unsafe { core::slice::from_raw_parts_mut(pages.as_mut_ptr().cast(), len) }
}

/// As many classes as there can be, from one word on.
struct EveryWord;
impl ClassList for EveryWord {
  const SIZES: &'static [usize] = &{
    let mut sizes = [0; 64];
    let mut at = 0;
    while at < sizes.len() {
      sizes[at] = (at + 1) * STEP;
      at += 1;
    }
    sizes
  };
}

/// The last two are above `LARGEST`.
struct Sparse;
impl ClassList for Sparse {
  const SIZES: &'static [usize] = &[48, 4096, 12_288, 16_384];
}

#[test]
fn every_size_finds_the_drawer_of_its_class() {
  fn check<C: Config>() {
    let layout = |size, align| Layout::from_size_align(size, align).unwrap();
    for size in (0..=LARGEST + 1).step_by(if cfg!(miri) { 61 } else { 1 }) {
      let class = ClassTable::<C>::class_for(size, STEP);
      let drawer = Drawers::<C>::for_layout(layout(size, STEP));
      assert_eq!(drawer.is_some(), size <= LARGEST);
      if let Some(drawer) = drawer {
        assert_eq!(drawer, class.map_or(Drawer::NONE, Drawer::of), "{size}");
      }
      assert!(Drawers::<C>::for_layout(layout(size, 2 * STEP)).is_none());
    }
    for (cls, &size) in C::SIZE_CLASSES.iter().enumerate() {
      let drawer = Drawer::of(cls);
      if drawer != Drawer::NONE {
        assert_eq!(drawer.index(), cls + 1);
        assert_eq!(Drawers::<C>::slot_size(drawer), size);
      }
    }
  }
  check::<Slab>();
  check::<Pages4K<Slab>>();
  check::<Classes<Pages4K<Slab>, EveryWord>>();
  check::<Classes<Slab, Sparse>>();
  // The last one of 64 classes has no drawer.
  assert_eq!(Drawer::of(DRAWERS - 1), Drawer::NONE);
  let capacities = Drawers::<Classes<Pages4K<Slab>, EveryWord>>::capacities(64);
  assert_eq!((capacities[0], capacities[1..].contains(&0)), (0, false));
}

/// The tables of an arena fill whole granules. The drawers fit into the rest of the last one, or they take
/// little.
#[test]
fn drawers_take_little_of_an_arena() {
  fn layouts<C: Config>(granules: usize) -> [MetadataLayout; 2] {
    [None, Some(Drawers::<C>::places as fn(u32) -> usize)].map(|places| {
      let len = granules << C::GRANULE_SHIFT;
      MetadataLayout::for_granules(C::GRANULE_SHIFT, len, 1, places).unwrap()
    })
  }

  type Many = Classes<Pages4K<Slab>, EveryWord>;
  for granules in (3..5000).step_by(if cfg!(miri) { 499 } else { 1 }) {
    // With the default classes, no drawer gets shorter. Up to 165 MiB, they cost nothing.
    let [without, with] = layouts::<Slab>(granules);
    assert_eq!(with.drawers.unwrap().most, 64);
    let taken = without.num_data_granules() - with.num_data_granules();
    assert!(
      taken == 0 || taken == 1 && granules > 165 * 16,
      "{granules}"
    );

    // 64 classes in 4 KiB would take more than a 64th of the shortest arenas.
    let [without, with] = layouts::<Many>(granules);
    let layout = with.drawers.unwrap();
    assert!(layout.most == 64 || granules < 200, "{granules}");
    assert!(layout.most >= 4, "{granules}");
    let taken = without.num_data_granules() - with.num_data_granules();
    assert!(taken as usize <= granules / 64 + 1, "{granules}");
    let word = size_of::<NonNull<u8>>();
    assert_eq!(layout.places_off, layout.map_off + granules * word);
    let end = layout.places_off + Drawers::<Many>::places(layout.most) * word;
    assert!(end <= with.metadata_bytes);
  }
}

struct Rng(u64);

impl Rng {
  fn next(&mut self) -> usize {
    self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = self.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    (z ^ (z >> 31)) as usize
  }

  fn shuffle<T>(&mut self, items: &mut [T]) {
    for at in (1..items.len()).rev() {
      items.swap(at, self.next() % (at + 1));
    }
  }
}

struct Block {
  ptr: NonNull<u8>,
  layout: Layout,
  tag: u8,
}

impl Block {
  fn new(arena: &impl Allocator, layout: Layout, tag: u8, zeroed: bool) -> Option<Self> {
    let block = if zeroed {
      arena.allocate_zeroed(layout)
    } else {
      arena.allocate(layout)
    }
    .ok()?;
    let ptr = block.cast::<u8>();
    assert!(ptr.addr().get().is_multiple_of(layout.align()));
    let len = block.len();
    // SAFETY: The block is new, and all of its bytes belong to it.
    unsafe {
      if zeroed {
        for at in [0, len / 2, len - 1] {
          assert_eq!(ptr.add(at).read(), 0);
        }
      }
      ptr.write_bytes(tag, len.min(64));
      ptr.add(len - 1).write(tag);
    }
    // Any size up to the length of the block fits it.
    let layout = Layout::from_size_align(len, layout.align()).unwrap();
    Some(Self { ptr, layout, tag })
  }

  fn free(self, arena: &impl Allocator) {
    // SAFETY: The block is live, and `new` has written these bytes.
    unsafe {
      for at in [0, self.layout.size().min(64) - 1, self.layout.size() - 1] {
        assert_eq!(
          self.ptr.add(at).read(),
          self.tag,
          "somebody else has written here"
        );
      }
      arena.deallocate(self.ptr, self.layout);
    }
  }
}

fn options() -> Options {
  Options::new()
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(16 << 10)
        .with_initial_chunks(0),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(16 << 10))
}

/// Bursts of blocks of all classes, of which most are freed in one of three orders. The arena is so short
/// that it refuses now and then.
fn burst<C: Config>(mut arena: LocalArena<'_, C>, seed: u64) {
  let fresh = arena.stats().pool().free_granules();
  let largest = C::SIZE_CLASSES.last().unwrap().ilog2() as usize;
  let mut rng = Rng(seed);
  let mut kept: Vec<Block> = Vec::new();
  let mut refused = 0;
  let (rounds, longest) = if cfg!(miri) { (3, 100) } else { (60, 3000) };
  for round in 0..rounds {
    let mut burst = Vec::new();
    // Some bursts are of one class alone.
    let one = rng
      .next()
      .is_multiple_of(3)
      .then(|| rng.next() % (largest + 1));
    for _ in 0..rng.next() % longest {
      let power = 1 << one.unwrap_or_else(|| rng.next() % (largest + 1));
      let size = (power + rng.next() % power).min(1 << largest);
      let layout = Layout::from_size_align(size, 1 << (rng.next() % 7)).unwrap();
      let zeroed = rng.next().is_multiple_of(4);
      match Block::new(&arena, layout, rng.next() as u8, zeroed) {
        Some(block) => burst.push(block),
        None => refused += 1,
      }
    }
    match round % 3 {
      0 => {}
      1 => burst.reverse(),
      _ => rng.shuffle(&mut burst),
    }
    for block in burst {
      if rng.next().is_multiple_of(50) {
        kept.push(block);
      } else {
        block.free(&arena);
      }
    }
    arena.verify_invariants();
    assert_eq!(arena.stats().region_live_allocs(), kept.len());
    if round % 7 == 6 {
      for block in kept.drain(..) {
        block.free(&arena);
      }
    }
    if round % 11 == 10 {
      arena.purge(PurgeMode::ToPool);
      arena.verify_invariants();
      assert_eq!(arena.stats().slab().unwrap().cached_slots(), 0);
    }
  }
  assert!(
    refused > 0 || cfg!(miri),
    "the arena is too long for this test"
  );
  for block in kept {
    block.free(&arena);
  }
  arena.verify_invariants();
  arena.purge(PurgeMode::ToPool);
  arena.verify_invariants();
  assert_eq!(arena.stats().pool().free_granules(), fresh);
  assert!(arena.try_destroy().is_ok());
}

#[test]
fn bursts_keep_the_drawers_and_the_pages_in_step() {
  fn check<C: Config>(count: usize, seed: u64) {
    let mut backing = pages(count);
    burst(
      LocalArena::<C>::try_from_slice(bytes(&mut backing), options()).unwrap(),
      seed,
    );
    // Only memory of its own is poisoned under the address sanitizer.
    #[cfg(any(feature = "std", feature = "alloc"))]
    {
      use super::super::super::{BackingKind, MemoryOptions};
      let memory = MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(count * 4096)
        .with_zero_on_free(true);
      burst(
        LocalArena::<C>::try_new(options().with_memory(memory)).unwrap(),
        !seed,
      );
    }
  }

  let long = if cfg!(miri) { 24 } else { 256 };
  check::<Pages4K<Hybrid>>(long, 1);
  check::<Bits<Pages4K<Hybrid>>>(long, 2);
  if cfg!(miri) {
    return;
  }
  check::<Slab>(16 * 24, 3);
  check::<Pages4K<Slab>>(long, 4);
  check::<Classes<Pages4K<Slab>, EveryWord>>(20, 5);
  check::<Classes<Slab, Sparse>>(16 * 24, 6);
}

/// The steps of one drawer: closed, open, full, and given back because it keeps a page from getting empty.
#[test]
fn a_drawer_does_not_hold_a_page_back_for_long() {
  /// Allocates so many blocks, and frees them in the same order.
  fn burst<C: Config>(arena: &mut LocalArena<'_, C>, count: usize) -> (usize, usize) {
    // 32 slots in a page, and 16 of them in the drawer.
    let layout = Layout::from_size_align(128, 8).unwrap();
    let blocks: Vec<Block> = (0..count)
      .map(|at| Block::new(&*arena, layout, at as u8, false).unwrap())
      .collect();
    arena.verify_invariants();
    for block in blocks {
      block.free(&*arena);
    }
    arena.verify_invariants();
    let slab = arena.stats().slab().unwrap();
    assert_eq!(slab.live_slots(), 0);
    let pages = slab.partial_pages() + slab.full_pages();
    (slab.cached_slots(), pages)
  }

  let mut backing = pages(16);
  let mut arena =
    LocalArena::<Pages4K<Slab>>::try_from_slice(bytes(&mut backing), options()).unwrap();
  // The page has 16 used slots at the end, but only 8 others have come back.
  assert_eq!(burst(&mut arena, 24), (16, 1));
  assert_eq!(burst(&mut arena, 16), (16, 1));
  // As many have come back as the drawer has.
  assert_eq!(burst(&mut arena, 32), (0, 0));
  assert_eq!(burst(&mut arena, 1), (1, 1));
  assert_eq!(burst(&mut arena, 320), (0, 0));

  // With bits, a page is as good with a few used slots as without.
  let mut backing = pages(16);
  let mut arena =
    LocalArena::<Bits<Pages4K<Slab>>>::try_from_slice(bytes(&mut backing), options()).unwrap();
  assert_eq!(burst(&mut arena, 24), (16, 1));
  assert_eq!(burst(&mut arena, 32), (16, 1));
}
