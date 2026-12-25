//! What is fixed about an arena when it is made, and its metrics.

use super::{
  config::{TlsfProfile, tlsf_max_block_size, tlsf_max_span_bytes, tlsf_min_block_size},
  error::{BadOption, InitError},
  math::{bytes_to_granules_ceil, granules_to_bytes},
  sealed,
  stats::{DetailedMetricsStorage, MetricsTracker, NoMetricsStorage},
};
#[cfg(all(feature = "std", not(target_family = "wasm")))]
use crate::page_policy::is_valid_explicit_shift;
use crate::page_policy::{HugePageFallback, HugePagePolicy, PreFault};

/// What an arena counts: [`NoMetrics`] or [`DetailedMetrics`].
///
/// Without them, an arena still knows how much of its memory is in use, and how many of its blocks are
/// live. The metrics count every operation on the way.
#[diagnostic::on_unimplemented(
  message = "`{Self}` does not say what an arena counts",
  label = "expected `NoMetrics` or `DetailedMetrics`"
)]
pub trait Metrics: sealed::Sealed + 'static {
  #[doc(hidden)]
  const ENABLED: bool;
  #[doc(hidden)]
  type Storage: MetricsTracker;
}

/// Counts nothing. It takes no memory and no instruction.
#[derive(Debug, Clone, Copy)]
pub struct NoMetrics;

impl sealed::Sealed for NoMetrics {}
impl Metrics for NoMetrics {
  const ENABLED: bool = false;
  type Storage = NoMetricsStorage;
}

/// Counts the operations and their bytes, for [`ArenaStats::metrics`](super::ArenaStats::metrics).
#[derive(Debug, Clone, Copy)]
pub struct DetailedMetrics;

impl sealed::Sealed for DetailedMetrics {}
impl Metrics for DetailedMetrics {
  const ENABLED: bool = true;
  type Storage = DetailedMetricsStorage;
}

/// Where an arena that makes its own memory gets it from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum BackingKind {
  /// Pages of the system: `mmap` on Unix, `VirtualAlloc` on Windows. It needs `std`, and is the default
  /// there.
  AnonymousMmap,
  /// One block of the global allocator. It cannot be locked in RAM, or consist of huge pages.
  AlignedHeap,
}

/// What `purge` gives back.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum PurgeMode {
  /// The blocks that a local arena keeps at hand, and the empty pages, spans and chunks that the engines
  /// keep. They become free granules, which every engine of the arena can take. The system gets nothing.
  ToPool,
  /// The same, and then the RAM behind all free granules. The arena keeps the addresses, and the system
  /// brings pages in again when they are used. Locked memory stays, and only Linux and Windows take any.
  ReleasePhysical,
}

/// Where the memory of an arena comes from, and what the system does with its pages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(default, deny_unknown_fields))]
pub struct MemoryOptions {
  /// The length of the arena in bytes, with its own tables. It is rounded up to whole granules and
  /// pages. An arena in memory of the caller is as long as that memory.
  virtual_capacity: usize,
  /// Where the memory comes from.
  backing: BackingKind,
  /// Which pages are brought into RAM when the arena is made. A locked arena has all of them there.
  prefault: PreFault,
  /// Whether the whole region is locked in RAM (`mlock`, or `VirtualLock` on Windows), whatever
  /// `prefault` says.
  ///
  /// Explicit huge pages stay in RAM without a lock, and no limit counts them. They are only brought
  /// in.
  mlock: bool,
  /// How large the pages of the arena are.
  ///
  /// With [`HugePagePolicy::Transparent`], an arena that is as long as a huge page begins at one.
  /// Only whole ones inside the arena can be huge, so the best capacity is a multiple of their size.
  huge_pages: HugePagePolicy,
  /// What the constructor does if the system does not give it the explicit huge pages.
  huge_page_fallback: HugePageFallback,
  /// Whether bytes are overwritten with zeros when the arena gets them back: a block that is freed, or
  /// the end that a block gives up when it shrinks.
  zero_on_free: bool,
}

impl MemoryOptions {
  pub(crate) const BAD_BACKING: InitError =
    InitError::UnsupportedOption(BadOption::new("memory.backing"));
  pub(crate) const NO_MLOCK: InitError =
    InitError::UnsupportedOption(BadOption::new("memory.mlock"));

  /// 64 MiB of ordinary pages, which are neither locked nor brought in before they are used.
  #[inline]
  pub const fn new() -> Self {
    #[cfg(all(feature = "std", not(target_family = "wasm")))]
    let default_backing = BackingKind::AnonymousMmap;
    #[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
    let default_backing = BackingKind::AlignedHeap;

    Self {
      virtual_capacity: 64 * 1024 * 1024,
      backing: default_backing,
      prefault: PreFault::None,
      mlock: false,
      huge_pages: HugePagePolicy::None,
      huge_page_fallback: HugePageFallback::Regular,
      zero_on_free: false,
    }
  }
}

impl Default for MemoryOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

/// The options of the [`Epoch`](super::Epoch) engine, which allocates at a cursor.
///
/// It takes its memory from the arena in chunks. A chunk can be used again when all of its blocks are
/// free.
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(default, deny_unknown_fields))]
pub struct EpochOptions {
  /// The length of a chunk in bytes, rounded up to whole granules.
  ///
  /// If the arena has no free run of that length, a chunk is only as long as its first block needs.
  chunk_size: usize,
  /// How many chunks a local arena takes when it is made. With 0, it takes the first one with its first
  /// block, as every shard of a shared arena does.
  ///
  /// An engine also keeps as many chunks without a block for later, and `purge` leaves them there. They
  /// are no reserve: if an arena can serve a request only with their memory, it does.
  initial_chunks: usize,
  /// How many chunks the arena can have at once, in all of its shards together. `None` is no limit.
  ///
  /// A block that is larger than `chunk_size` gets a chunk of its own, which counts like any other. A
  /// chunk that is shorter counts only as the part of a chunk that it is.
  max_chunks: Option<usize>,
  /// Whether an engine that has `initial_chunks` chunks without a block gives the next one back to the
  /// arena at once. Otherwise it keeps all of them until somebody calls `purge`.
  release_excess_chunks: bool,
}

impl EpochOptions {
  pub(crate) const BAD_CHUNK_SIZE: InitError =
    InitError::InvalidOption(BadOption::new("epoch.chunk_size"));
  pub(crate) const BAD_MAX_CHUNKS: InitError =
    InitError::InvalidOption(BadOption::new("epoch.max_chunks"));

  /// Chunks of 1 MiB, one of them from the start, and no limit.
  #[inline]
  pub const fn new() -> Self {
    Self {
      chunk_size: 1024 * 1024,
      initial_chunks: 1,
      max_chunks: None,
      release_excess_chunks: true,
    }
  }
}

impl Default for EpochOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

/// The options of the [`Tlsf`](super::Tlsf) engine, which serves blocks of every size in constant time.
///
/// It takes its memory from the arena in spans. An arena with this engine alone is one span, so the
/// options about spans do not count there.
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(default, deny_unknown_fields))]
pub struct TlsfOptions {
  /// The length of a span in bytes, rounded up to whole granules.
  ///
  /// If the arena has no free run of that length, a span is only as long as its first block needs.
  span_size: usize,
  /// From this size on, in bytes and rounded up to whole granules, a block gets granules of its own.
  ///
  /// A smaller one gets them only if no span can hold it.
  huge_direct_threshold: usize,
  /// What a free block must have left over, in bytes, to be split. Otherwise the whole of it is given
  /// out. The engine splits off no less than its smallest block, so 0 is that.
  split_threshold: usize,
  /// Whether a block that grows takes the free memory behind it, if there is enough. Otherwise it always
  /// moves.
  in_place_grow: bool,
  /// How many spans without a block the engine keeps. In a shared arena, every shard has an engine.
  empty_span_cache_limit: usize,
}

impl TlsfOptions {
  /// Spans of 4 MiB, of which two are kept empty. Blocks from 1 MiB on get granules of their own.
  #[inline]
  pub const fn new() -> Self {
    Self {
      span_size: 4 * 1024 * 1024,
      huge_direct_threshold: 1024 * 1024,
      split_threshold: 0,
      in_place_grow: true,
      empty_span_cache_limit: 2,
    }
  }

  /// The length of a span in granules, if a composite can work with it.
  pub(crate) const fn span_granules<P: TlsfProfile>(
    &self,
    page_shift: u32,
  ) -> Result<u32, InitError> {
    if self.span_size == 0 {
      return Err(InitError::InvalidOption(BadOption::new("tlsf.span_size")));
    }
    if self.huge_direct_threshold == 0 {
      return Err(InitError::InvalidOption(BadOption::new(
        "tlsf.huge_direct_threshold",
      )));
    }
    let Some(span_granules) = bytes_to_granules_ceil(self.span_size, page_shift) else {
      return Err(InitError::ExceedsProfileLimit);
    };
    let Some(physical_span_bytes) = granules_to_bytes(span_granules, page_shift) else {
      return Err(InitError::ExceedsProfileLimit);
    };
    let Some(physical_initial_size) = physical_span_bytes.checked_sub(P::MIN_ALIGN) else {
      return Err(InitError::CapacityTooSmall);
    };
    if physical_initial_size < tlsf_min_block_size::<P>() {
      return Err(InitError::CapacityTooSmall);
    }
    if physical_initial_size > tlsf_max_block_size::<P>() {
      return Err(InitError::ExceedsProfileLimit);
    }
    Ok(span_granules)
  }
}

impl Default for TlsfOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

/// The options of the [`Slab`](super::Slab) engine, which serves blocks of a few sizes from pages of
/// slots.
///
/// The sizes and the length of a page are constants of the [`Config`](super::Config).
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(default, deny_unknown_fields))]
pub struct SlabOptions {
  /// How many pages without a block the engine keeps for each size class. In a shared arena, every shard
  /// has an engine.
  empty_page_cache_limit: usize,
}

impl SlabOptions {
  /// Two empty pages are kept for each size class.
  #[inline]
  pub const fn new() -> Self {
    Self {
      empty_page_cache_limit: 2,
    }
  }
}

impl Default for SlabOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

/// The options that only a [`SyncArena`](super::SyncArena) has.
///
/// Each thread allocates from a shard of its own, and a shard has its own engines. What another thread
/// frees waits in the shard until its thread collects it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(default, deny_unknown_fields))]
pub struct SyncOptions {
  /// How many threads can have a shard of their own at once, from 1 to 4095.
  ///
  /// Every shard takes memory from the arena in units of its own: a TLSF span, an epoch chunk, and a
  /// granule for each size class that its thread uses. All shards together need the sum of these,
  /// times `max_shards`. A thread that finds no room for a whole span or chunk gets one that is only
  /// as long as its first block needs.
  ///
  /// There is one more, which all others share: threads beyond this count, a thread that is ending, and
  /// every thread on a target without native thread-locals or without `std`.
  max_shards: u16,
  /// After how many allocations a thread collects what others have freed in its shard, and how many
  /// blocks it takes at most each time. With 0, it does so only when its shard has no room.
  ///
  /// The same count decides when a thread that has found no free shard looks for one again. With 0, it
  /// does so at each allocation.
  remote_drain_batch: u16,
  /// Whether an allocation that finds no room, or that `EpochOptions::max_chunks` rules out, makes a
  /// pass over all shards and tries once more. The pass gives everything back that no block needs:
  /// what other threads have freed, the empty pages, spans and chunks that a shard keeps, and the
  /// shards of threads that have ended. A later version may let a running thread keep some free blocks
  /// at hand, which a pass does not reach.
  ///
  /// A pass takes the lock of every shard. Without a fallback there is one for each refusal, so a
  /// cache that is always full, and drops an entry whenever it is refused a block, can be faster
  /// without. With one, a pass that did not help is followed by 63 such allocations that
  /// go to the global allocator at once, or fewer if a thread ends.
  scavenge_on_oom: bool,
}

impl SyncOptions {
  /// The largest `max_shards`.
  pub const MAX_SHARDS: u16 = 4095;

  /// 32 shards, which collect after 64 allocations, and a pass over all of them if there is no room.
  #[inline]
  pub const fn new() -> Self {
    Self {
      max_shards: 32,
      remote_drain_batch: 64,
      scavenge_on_oom: true,
    }
  }
}

impl Default for SyncOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

/// What is said about an arena when it is made. A [`Config`](super::Config) says the rest at compile
/// time.
///
/// An arena reads only the options of the engines that it has.
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(default, deny_unknown_fields))]
pub struct Options {
  /// The memory.
  memory: MemoryOptions,
  /// The epoch engine.
  epoch: EpochOptions,
  /// The TLSF engine.
  tlsf: TlsfOptions,
  /// The slab engine.
  slab: SlabOptions,
  /// The shards of a shared arena.
  sync: SyncOptions,
}

impl Options {
  /// The defaults of all parts.
  #[inline]
  pub const fn new() -> Self {
    Self {
      memory: MemoryOptions::new(),
      epoch: EpochOptions::new(),
      tlsf: TlsfOptions::new(),
      slab: SlabOptions::new(),
      sync: SyncOptions::new(),
    }
  }

  /// Options for an arena of which nothing is left to chance: its memory is there and locked in RAM
  /// before the constructor returns, and a constructor that cannot promise that returns an error.
  ///
  /// `capacity` is rounded up to whole granules and pages.
  ///
  /// With [`OnExhausted::ReturnError`](super::OnExhausted::ReturnError), which is the default, such an
  /// arena asks neither the system nor the global allocator for memory from then on until it is
  /// dropped, and gives none back. Two calls are an exception: `purge` with
  /// [`PurgeMode::ReleasePhysical`], which exists for that, and the first use on each thread of a
  /// thread-local handle or of a shared arena, where the standard library registers a destructor. A
  /// shared arena can also wait in the kernel for one of its locks.
  ///
  /// The limit for locked memory is often a few megabytes. `footprint` says how much an arena needs.
  #[inline]
  pub const fn strict(capacity: usize) -> Self {
    let mut opts = Self::new();
    opts.memory.virtual_capacity = capacity;
    opts.memory.prefault = PreFault::All;
    opts.memory.mlock = true;
    opts.memory.huge_page_fallback = HugePageFallback::Error;
    opts
  }

  /// Whether a shared arena can have so many shards.
  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  pub(super) const fn validate_sync(&self) -> Result<(), InitError> {
    if self.sync.max_shards == 0 || self.sync.max_shards > SyncOptions::MAX_SHARDS {
      return Err(InitError::InvalidOption(BadOption::new("sync.max_shards")));
    }
    Ok(())
  }

  /// The checks for the arena that is one TLSF span.
  pub(super) const fn validate_tlsf_standalone<P: TlsfProfile>(
    &self,
    owned: bool,
  ) -> Result<(), InitError> {
    if !owned {
      return self.validate_external_backing();
    }
    if let Err(err) = self.validate_owned_backing() {
      return Err(err);
    }
    if self.memory.virtual_capacity > tlsf_max_span_bytes::<P>() {
      return Err(InitError::ExceedsProfileLimit);
    }
    Ok(())
  }

  /// The checks that do not depend on the size classes or on TLSF, for a granule size that is a
  /// constant of a configuration.
  pub(super) const fn validate_config(
    &self,
    page_shift: u32,
    owned: bool,
    epoch: bool,
  ) -> Result<(), InitError> {
    let backing = if owned {
      self.validate_owned_backing()
    } else {
      self.validate_external_backing()
    };
    if backing.is_ok() && epoch {
      return self.validate_epoch_common(page_shift);
    }
    backing
  }

  const fn validate_owned_backing(&self) -> Result<(), InitError> {
    if self.memory.virtual_capacity == 0 {
      return Err(InitError::CapacityTooSmall);
    }
    #[cfg(not(any(feature = "std", feature = "alloc")))]
    {
      Err(MemoryOptions::BAD_BACKING)
    }
    #[cfg(any(feature = "std", feature = "alloc"))]
    match self.memory.backing {
      #[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
      BackingKind::AnonymousMmap => Err(MemoryOptions::BAD_BACKING),
      #[cfg(all(feature = "std", not(target_family = "wasm")))]
      BackingKind::AnonymousMmap => match self.memory.huge_pages {
        HugePagePolicy::ExplicitShift(shift) if !is_valid_explicit_shift(shift) => Err(
          InitError::InvalidOption(BadOption::new("memory.huge_pages")),
        ),
        _ => Ok(()),
      },
      BackingKind::AlignedHeap => self.validate_external_backing(),
    }
  }

  /// Only memory that the arena has mapped itself can be locked, and can consist of huge pages.
  const fn validate_external_backing(&self) -> Result<(), InitError> {
    if self.memory.mlock {
      return Err(MemoryOptions::NO_MLOCK);
    }
    if !matches!(self.memory.huge_pages, HugePagePolicy::None) {
      return Err(InitError::UnsupportedOption(BadOption::new(
        "memory.huge_pages",
      )));
    }
    Ok(())
  }

  const fn validate_epoch_common(&self, page_shift: u32) -> Result<(), InitError> {
    if self.epoch.chunk_size == 0
      || bytes_to_granules_ceil(self.epoch.chunk_size, page_shift).is_none()
    {
      return Err(EpochOptions::BAD_CHUNK_SIZE);
    }
    let min_chunks = if self.epoch.initial_chunks > 1 {
      self.epoch.initial_chunks
    } else {
      1
    };
    if let Some(max_chunks) = self.epoch.max_chunks
      && max_chunks < min_chunks
    {
      return Err(EpochOptions::BAD_MAX_CHUNKS);
    }
    Ok(())
  }
}

impl Default for Options {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}
