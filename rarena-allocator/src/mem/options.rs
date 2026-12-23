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

/// Owned backing memory strategy selected by [`MemoryOptions`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum BackingKind {
  /// OS anonymous virtual memory (`mmap` on Unix, `VirtualAlloc` on Windows).
  AnonymousMmap,
  /// Aligned heap allocation via the global allocator (`alloc` or `std`).
  AlignedHeap,
}

/// Purge mode for `purge(mode)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum PurgeMode {
  /// Flush empty engine caches back into `GranulePool` without issuing OS memory advice.
  ToPool,
  /// Run `ToPool` and then advise the OS to reclaim physical pages backing unlocked free runs.
  ReleasePhysical,
}

/// Virtual-memory and backing configuration for `mem` arenas.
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
  /// Requested virtual capacity in bytes for owned backings.
  virtual_capacity: usize,
  /// Owned backing strategy (`AnonymousMmap` or `AlignedHeap`).
  backing: BackingKind,
  /// Which pages are brought into RAM when the arena is made. A locked arena has all of them there.
  prefault: PreFault,
  /// Whether the whole region is locked in RAM (`mlock`, or `VirtualLock` on Windows), whatever
  /// `prefault` says.
  ///
  /// Explicit huge pages stay in RAM without a lock, and no limit counts them. They are only brought
  /// in.
  mlock: bool,
  /// Huge-page / large-page reservation policy.
  ///
  /// With [`HugePagePolicy::Transparent`], an arena that is as long as a huge page begins at one.
  /// Only whole ones inside the arena can be huge, so the best capacity is a multiple of their size.
  huge_pages: HugePagePolicy,
  /// Fallback policy when explicit huge pages cannot be reserved.
  huge_page_fallback: HugePageFallback,
  /// Scrub freed user bytes before writing internal free metadata or returning tails.
  zero_on_free: bool,
}

impl MemoryOptions {
  pub(crate) const BAD_BACKING: InitError =
    InitError::UnsupportedOption(BadOption::new("memory.backing"));
  pub(crate) const NO_MLOCK: InitError =
    InitError::UnsupportedOption(BadOption::new("memory.mlock"));

  /// Creates default memory options (`64 MiB` virtual capacity).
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

/// Configuration for the epoch bump engine (`LocalEpochArena` and the epoch views).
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
  /// Target size in bytes of each ordinary epoch chunk (rounded up to a multiple of granule size).
  chunk_size: usize,
  /// Number of ordinary chunks eagerly acquired at initialization (`0` enables lazy first-alloc init).
  ///
  /// `purge` leaves the engine as many, but they are no reserve: if an arena can serve a request only
  /// with the memory of a chunk that has no live block, it does.
  initial_chunks: usize,
  /// Optional hard cap on the owned chunks. A block that is larger than `chunk_size` gets a chunk of
  /// its own, which counts like any other. A chunk that is shorter, because the pool had no longer
  /// run, counts only as the part of a chunk that it is.
  max_chunks: Option<usize>,
  /// Whether idle chunks above `initial_chunks` are automatically returned to `GranulePool`.
  release_excess_chunks: bool,
}

impl EpochOptions {
  pub(crate) const BAD_CHUNK_SIZE: InitError =
    InitError::InvalidOptions(BadOption::new("epoch.chunk_size"));
  pub(crate) const BAD_MAX_CHUNKS: InitError =
    InitError::InvalidOptions(BadOption::new("epoch.max_chunks"));

  /// Creates default epoch options (`1 MiB` chunks, `1` initial chunk, unbounded max chunks).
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

/// Configuration for the TLSF engine (`TlsfCore` / `LocalTlsfArena` and composite TLSF views).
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
  /// Target size in bytes of each fresh composite TLSF span (rounded up to a multiple of granule
  /// size). Ignored by standalone `LocalTlsfArena`.
  ///
  /// If the arena has no free run of that length, a span is only as long as its first block needs.
  span_size: usize,
  /// Size threshold in bytes at or above which composite arenas route directly to `HugeSpan`
  /// (rounded up to a multiple of granule size; defaults to `1 MiB`).
  ///
  /// A smaller block gets granules of its own only if no span can hold it.
  huge_direct_threshold: usize,
  /// Minimum remainder size in bytes required to split a carved or grown/shrunk block. The
  /// effective threshold is `max(M, split_threshold)`.
  split_threshold: usize,
  /// Whether `grow` / `grow_zeroed` attempts to expand in place into a free physical successor.
  in_place_grow: bool,
  /// Maximum number of empty composite TLSF spans cached before retiring directly to the pool.
  empty_span_cache_limit: usize,
}

impl TlsfOptions {
  /// Creates default TLSF options (`4 MiB` composite spans, `1 MiB` huge-direct threshold,
  /// minimum-block split threshold, in-place grow enabled, cache limit `2`).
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
      return Err(InitError::InvalidOptions(BadOption::new("tlsf.span_size")));
    }
    if self.huge_direct_threshold == 0 {
      return Err(InitError::InvalidOptions(BadOption::new(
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

/// Configuration for the small-object slab engine (`LocalSlabArena` and composite
/// slab views).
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
  /// Maximum number of empty slab pages cached per size class before returning excess empty pages
  /// immediately to `GranulePool`.
  empty_page_cache_limit: usize,
}

impl SlabOptions {
  /// Creates default slab options (`2` cached empty pages per size class).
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

/// Configuration for concurrent (`Send + Sync`) sharded arenas.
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
  /// Maximum number of dynamic thread-owned shards (`1..=4095`).
  ///
  /// Every shard takes memory from the arena in units of its own: a TLSF span, an epoch chunk, and a
  /// granule for each size class that its thread uses. All shards together need the sum of these,
  /// times `max_shards`. A thread that finds no room for a whole span or chunk gets one that is only
  /// as long as its first block needs.
  ///
  /// An additional permanent shared overflow shard (`index = max_shards`) always exists for
  /// threads beyond this count, non-native-TLS or `no_std + alloc` callers, and thread-teardown
  /// callers.
  max_shards: u16,
  /// Maximum number of remote-free nodes opportunistically drained on a local fast-path
  /// `allocate` before proceeding (`0` disables opportunistic fast-path draining; slow paths,
  /// `stats`, `purge`, scavenge, and `Drop` always drain completely).
  ///
  /// The same count decides when a thread that has found no free shard looks for one again. With `0`,
  /// it does so at each allocation.
  remote_drain_batch: u16,
  /// Whether an allocation that finds no room, or that `EpochOptions::max_chunks` rules out, makes a
  /// pass over all shards and tries once more. The pass gives everything back that no block needs:
  /// what other threads have freed, the empty pages, spans and chunks that a shard keeps, and the
  /// shards of threads that have ended.
  ///
  /// A pass takes the lock of every shard. Without a fallback there is one for each refusal, so a
  /// cache that is always full, and drops an entry whenever it is refused a block, can be faster
  /// without. With one, a pass that did not help is followed by 63 such allocations that
  /// go to the global allocator at once, or fewer if a thread ends.
  scavenge_on_oom: bool,
}

impl SyncOptions {
  /// Maximum valid dynamic shard count (`4095`).
  ///
  /// Index `max_shards` is reserved for the permanent overflow shard, fitting all shard indices
  /// `0..=4095` into 12 bits of the atomic page map entry.
  pub const MAX_DYNAMIC_SHARDS: u16 = 4095;

  /// Creates default concurrent arena options (`32` dynamic shards, `64`-node fast-path remote
  /// drain batch, automatic scavenge on pool or chunk-cap exhaustion enabled).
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

/// Top-level configuration for `mem` arenas.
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
  /// Virtual-memory and backing configuration.
  memory: MemoryOptions,
  /// Epoch engine configuration.
  epoch: EpochOptions,
  /// TLSF engine configuration.
  tlsf: TlsfOptions,
  /// Slab engine configuration.
  slab: SlabOptions,
  /// Concurrent sharded arena configuration.
  sync: SyncOptions,
}

impl Options {
  /// Creates default arena options.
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
    if self.sync.max_shards == 0 || self.sync.max_shards > SyncOptions::MAX_DYNAMIC_SHARDS {
      return Err(InitError::InvalidOptions(BadOption::new("sync.max_shards")));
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
          InitError::InvalidOptions(BadOption::new("memory.huge_pages")),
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
