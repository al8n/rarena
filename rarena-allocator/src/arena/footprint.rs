//! How much memory an arena takes, before it is made.

use super::{options::ArenaOptions, region::RegionPlan};

/// How much memory an arena takes. `footprint` of both arenas returns it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Footprint {
  /// What the arena takes from the system, or from the global allocator, for its memory.
  ///
  /// In a process that has as many mappings as its system allows, an arena also keeps the addresses that it
  /// has reserved to begin at the right one. They have no RAM behind them.
  reserved_bytes: usize,
  /// The memory that the arena works with. The rest of `reserved_bytes` is lost to alignment, and only on
  /// Windows.
  usable_bytes: usize,
  /// The page map, the lists of the free granules, and in a local arena the places for the blocks at hand. All
  /// of it lies at the start of the usable memory.
  metadata_bytes: usize,
  /// The descriptors that the engines keep of their pages, spans and chunks.
  descriptor_bytes: usize,
  /// What is left for blocks. A TLSF engine keeps a header of a word for each of its blocks in there.
  data_bytes: usize,
  /// How much of the arena's memory is locked in RAM.
  locked_bytes: usize,
  /// The arena itself, `size_of::<Self>()`. The handles without a size take it from the global
  /// allocator.
  control_bytes: usize,
  /// What a shared arena takes from the global allocator for its shards, and for the blocks that its threads keep at
  /// hand. A local arena takes nothing.
  heap_bytes: usize,
}

impl Footprint {
  /// The memory, the arena itself, and what it takes from the global allocator.
  #[inline]
  pub const fn total_bytes(&self) -> usize {
    self
      .reserved_bytes
      .saturating_add(self.control_bytes)
      .saturating_add(self.heap_bytes)
  }

  /// `data` of the window that `region` plans are for blocks, behind `metadata` bytes and the
  /// descriptors.
  pub(super) fn new(
    region: RegionPlan,
    opts: &ArenaOptions,
    metadata: usize,
    data: usize,
    control: usize,
    heap: usize,
  ) -> Self {
    Self {
      reserved_bytes: region.raw_len,
      usable_bytes: region.usable_len,
      metadata_bytes: metadata,
      descriptor_bytes: region
        .usable_len
        .saturating_sub(metadata)
        .saturating_sub(data),
      data_bytes: data,
      locked_bytes: if opts.memory().mlock() {
        region.usable_len
      } else {
        0
      },
      control_bytes: control,
      heap_bytes: heap,
    }
  }
}
