//! Configurations for tests and benches: each type here is another configuration with one thing
//! changed, and they can be put into each other. `Detailed<Pages4K<Hybrid>>` is a hybrid arena with
//! granules of 4 KiB that counts everything.

#![allow(dead_code, reason = "no test uses all of them")]

use core::marker::PhantomData;

use rarena_allocator::mem::{Config, DetailedMetrics, Metrics, OnExhausted, SlotTracker};

/// Takes the named parts of a configuration over.
macro_rules! same {
  ($config:ident: $($part:ident)*) => {
    $(same!(@$part $config);)*
  };
  (@Engines $config:ident) => {
    type Engines = $config::Engines;
  };
  (@Metrics $config:ident) => {
    type Metrics = $config::Metrics;
  };
  (@ON_EXHAUSTED $config:ident) => {
    const ON_EXHAUSTED: OnExhausted = $config::ON_EXHAUSTED;
  };
  (@GRANULE_SHIFT $config:ident) => {
    const GRANULE_SHIFT: u32 = $config::GRANULE_SHIFT;
  };
  (@SIZE_CLASSES $config:ident) => {
    const SIZE_CLASSES: &'static [usize] = $config::SIZE_CLASSES;
  };
  (@SLOT_TRACKER $config:ident) => {
    const SLOT_TRACKER: SlotTracker = $config::SLOT_TRACKER;
  };
  (@EPOCH_TAIL_REUSE $config:ident) => {
    const EPOCH_TAIL_REUSE: bool = $config::EPOCH_TAIL_REUSE;
  };
  (@EPOCH_AUTO_RESET $config:ident) => {
    const EPOCH_AUTO_RESET: bool = $config::EPOCH_AUTO_RESET;
  };
}

/// `C` with the metrics `M`.
pub struct Counting<C, M>(PhantomData<(C, M)>);

impl<C: Config, M: Metrics> Config for Counting<C, M> {
  type Metrics = M;
  same!(C: Engines ON_EXHAUSTED GRANULE_SHIFT SIZE_CLASSES SLOT_TRACKER EPOCH_TAIL_REUSE EPOCH_AUTO_RESET);
}

/// `C`, and it counts everything.
pub type Detailed<C> = Counting<C, DetailedMetrics>;

/// `C`, and what the region cannot serve comes from the global allocator, if there is one.
pub struct Fallback<C>(PhantomData<C>);

impl<C: Config> Config for Fallback<C> {
  #[cfg(any(feature = "std", feature = "alloc"))]
  const ON_EXHAUSTED: OnExhausted = OnExhausted::FallbackGlobal;
  same!(C: Engines Metrics GRANULE_SHIFT SIZE_CLASSES SLOT_TRACKER EPOCH_TAIL_REUSE EPOCH_AUTO_RESET);
}

/// `C` with granules of 4 KiB, and with size classes that fit into them.
pub struct Pages4K<C>(PhantomData<C>);

impl<C: Config> Config for Pages4K<C> {
  const GRANULE_SHIFT: u32 = 12;
  const SIZE_CLASSES: &'static [usize] = &[8, 16, 32, 64, 128, 256, 512, 1024, 2048];
  same!(C: Engines Metrics ON_EXHAUSTED SLOT_TRACKER EPOCH_TAIL_REUSE EPOCH_AUTO_RESET);
}

/// `C` with granules of `1 << SHIFT` bytes.
pub struct Granules<C, const SHIFT: u32>(PhantomData<C>);

impl<C: Config, const SHIFT: u32> Config for Granules<C, SHIFT> {
  const GRANULE_SHIFT: u32 = SHIFT;
  same!(C: Engines Metrics ON_EXHAUSTED SIZE_CLASSES SLOT_TRACKER EPOCH_TAIL_REUSE EPOCH_AUTO_RESET);
}

/// A list of size classes, for [`Classes`].
pub trait ClassList: 'static {
  const SIZES: &'static [usize];
}

/// `C` with the size classes `L`.
pub struct Classes<C, L>(PhantomData<(C, L)>);

impl<C: Config, L: ClassList> Config for Classes<C, L> {
  const SIZE_CLASSES: &'static [usize] = L::SIZES;
  same!(C: Engines Metrics ON_EXHAUSTED GRANULE_SHIFT SLOT_TRACKER EPOCH_TAIL_REUSE EPOCH_AUTO_RESET);
}

/// `C` with a bitmap in each slab page, or with a list.
pub struct Tracked<C, const BITMAP: bool>(PhantomData<C>);

impl<C: Config, const BITMAP: bool> Config for Tracked<C, BITMAP> {
  const SLOT_TRACKER: SlotTracker = if BITMAP {
    SlotTracker::Bitmap
  } else {
    SlotTracker::Freelist
  };
  same!(C: Engines Metrics ON_EXHAUSTED GRANULE_SHIFT SIZE_CLASSES EPOCH_TAIL_REUSE EPOCH_AUTO_RESET);
}

/// `C` with a bitmap in each slab page.
pub type Bits<C> = Tracked<C, true>;

/// `C` whose epoch engine reuses the end of a chunk, and whole chunks, only if the flags say so.
pub struct Reuse<C, const TAIL: bool, const AUTO: bool>(PhantomData<C>);

impl<C: Config, const TAIL: bool, const AUTO: bool> Config for Reuse<C, TAIL, AUTO> {
  const EPOCH_TAIL_REUSE: bool = TAIL;
  const EPOCH_AUTO_RESET: bool = AUTO;
  same!(C: Engines Metrics ON_EXHAUSTED GRANULE_SHIFT SIZE_CLASSES SLOT_TRACKER);
}
