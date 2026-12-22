//! Configuration types and sealed policy traits for `mem` arenas.

use super::{
  config::{
    TlsfProfile, is_valid_small_max_shift, tlsf_max_block_size, tlsf_max_span_bytes,
    tlsf_min_block_size,
  },
  error::InitError,
  math::{bytes_to_granules_ceil, granule_size, granules_to_bytes, is_valid_page_shift},
  sealed,
  stats::{DetailedMetricsStorage, MetricsTracker, NoMetricsStorage},
};

/// Sealed out-of-memory policy controlling whether exhausted region allocations return an error
/// or fall back to `std::alloc::Global`.
pub trait OomPolicy: sealed::Sealed + 'static {
  /// Whether exhausted region allocations fall back to the global allocator.
  const FALLBACK_GLOBAL: bool;
}

/// Out-of-memory policy that returns [`core::alloc::AllocError`] without calling any global
/// allocator.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct ReturnError;

impl sealed::Sealed for ReturnError {}

impl OomPolicy for ReturnError {
  const FALLBACK_GLOBAL: bool = false;
}

/// Out-of-memory policy that falls back to `std::alloc::Global` when the arena region is exhausted.
#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct FallbackGlobal;

#[cfg(any(feature = "std", feature = "alloc"))]
impl sealed::Sealed for FallbackGlobal {}

#[cfg(any(feature = "std", feature = "alloc"))]
impl OomPolicy for FallbackGlobal {
  const FALLBACK_GLOBAL: bool = true;
}

/// Sealed compile-time metrics policy controlling per-operation accounting overhead.
///
/// [`NoMetrics`] (the default) uses a zero-sized tracker and adds zero memory or instruction
/// overhead to allocation fast paths.
pub trait MetricsPolicy: sealed::Sealed + 'static {
  /// Whether detailed hot-path metrics counters are enabled.
  const ENABLED: bool;

  #[doc(hidden)]
  type Storage: MetricsTracker;
}

/// Zero-overhead metrics policy (`0` bytes storage, `0` hot-path instructions).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct NoMetrics;

impl sealed::Sealed for NoMetrics {}

impl MetricsPolicy for NoMetrics {
  const ENABLED: bool = false;
  type Storage = NoMetricsStorage;
}

/// Detailed metrics policy recording byte and operation counters across all routes.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct DetailedMetrics;

impl sealed::Sealed for DetailedMetrics {}

impl MetricsPolicy for DetailedMetrics {
  const ENABLED: bool = true;
  type Storage = DetailedMetricsStorage;
}

/// Owned backing memory strategy selected by [`MemoryOptions`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum BackingKind {
  /// OS anonymous virtual memory (`mmap` on Unix, `VirtualAlloc` on Windows).
  AnonymousMmap,
  /// Aligned heap allocation via the global allocator (`alloc` or `std`).
  AlignedHeap,
}

/// Prefaulting policy applied during arena initialization after zeroing the metadata prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PreFault {
  /// Do not prefault data pages at initialization.
  None,
  /// Prefault up to the specified number of bytes past the metadata prefix.
  Bytes(usize),
  /// Prefault the entire usable window.
  All,
}

/// OS huge-page / large-page reservation policy for `AnonymousMmap` backings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum HugePagePolicy {
  /// Regular OS pages.
  None,
  /// Transparent huge pages (`MADV_HUGEPAGE` on Linux; ignored on platforms without THP).
  Transparent,
  /// Explicit 2 MiB huge pages (`MAP_HUGETLB | MAP_HUGE_2MB` on Linux, `MEM_LARGE_PAGES` on Windows).
  Explicit2MiB,
  /// Explicit 1 GiB huge pages (`MAP_HUGETLB | MAP_HUGE_1GB` on Linux).
  Explicit1GiB,
  /// Explicit OS huge pages of size `1usize << shift` bytes (`MAP_HUGETLB | (shift << 26)` on
  /// Linux; matches `GetLargePageMinimum()` on Windows).
  ///
  /// Valid shifts satisfy `12 <= shift`, `(shift as u32) < usize::BITS - 1`, and `shift <= 63`.
  ExplicitShift(u8),
}

#[inline]
pub(crate) const fn is_valid_explicit_shift(shift: u8) -> bool {
  shift >= 12 && (shift as u32) < usize::BITS - 1 && shift <= 63
}

impl HugePagePolicy {
  /// Constructs an explicit huge-page policy for a power-of-two size in bytes.
  ///
  /// Returns `None` if `bytes` is not a power of two, is smaller than `4096`, or exceeds
  /// `isize::MAX`.
  #[inline]
  pub const fn explicit_bytes(bytes: usize) -> Option<Self> {
    if bytes.is_power_of_two() && bytes >= 4096 && bytes <= (isize::MAX as usize) {
      let shift = bytes.trailing_zeros() as u8;
      if is_valid_explicit_shift(shift) {
        return Some(Self::ExplicitShift(shift));
      }
    }
    None
  }
}

/// Fallback behavior when explicit huge pages / large pages cannot be reserved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum HugePageFallback {
  /// Fall back to regular OS pages and increment `hugepage_fallback_events`.
  Regular,
  /// Fail initialization with [`InitError::HugePageUnsupported`].
  Error,
}

/// Purge mode for `purge(mode)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PurgeMode {
  /// Flush empty engine caches back into `GranuleSpanPool` without issuing OS memory advice.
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
pub struct MemoryOptions {
  /// Requested virtual capacity in bytes for owned backings.
  virtual_capacity: usize,
  /// Owned backing strategy (`AnonymousMmap` or `AlignedHeap`).
  backing: BackingKind,
  /// Prefault policy applied at initialization.
  prefault: PreFault,
  /// Lock the initialized range in RAM (`mlock` / `VirtualLock`).
  mlock: bool,
  /// Huge-page / large-page reservation policy.
  huge_pages: HugePagePolicy,
  /// Fallback policy when explicit huge pages cannot be reserved.
  huge_page_fallback: HugePageFallback,
  /// Scrub freed user bytes before writing internal free metadata or returning tails.
  zero_on_free: bool,
}

impl MemoryOptions {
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

/// Configuration for the epoch bump engine (`EpochCore` / `LocalEpochArena`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct EpochOptions {
  /// Target size in bytes of each ordinary epoch chunk (rounded up to a multiple of granule size).
  chunk_size: usize,
  /// Number of ordinary chunks eagerly acquired at initialization (`0` enables lazy first-alloc init).
  initial_chunks: usize,
  /// Optional hard cap on total owned chunks (`owned_ordinary_chunks + owned_oversize_chunks`).
  max_chunks: Option<usize>,
  /// Whether idle chunks above `initial_chunks` are automatically returned to `GranuleSpanPool`.
  release_excess_chunks: bool,
}

impl EpochOptions {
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
pub struct TlsfOptions {
  /// Target size in bytes of each fresh composite TLSF span (rounded up to a multiple of granule
  /// size). Ignored by standalone `LocalTlsfArena`.
  span_size: usize,
  /// Size threshold in bytes at or above which composite arenas route directly to `HugeSpan`
  /// (rounded up to a multiple of granule size; defaults to `1 MiB`).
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

  /// Validates post-rounding composite physical TLSF span geometry against `PAGE_SHIFT` and `P`.
  ///
  /// Returns the rounded span length in granules on success.
  pub const fn validate_composite_span<const PAGE_SHIFT: u32, P: TlsfProfile>(
    &self,
  ) -> Result<u32, InitError> {
    if !is_valid_page_shift(PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if P::MIN_ALIGN > granule_size(PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if self.span_size == 0 || self.huge_direct_threshold == 0 {
      return Err(InitError::InvalidOptions);
    }
    let Some(span_granules) = bytes_to_granules_ceil(self.span_size, PAGE_SHIFT) else {
      return Err(InitError::ExceedsProfileLimit);
    };
    let Some(physical_span_bytes) = granules_to_bytes(span_granules, PAGE_SHIFT) else {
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

/// Configuration for the small-object slab engine (`SlabCore` / `LocalSlabArena` and composite
/// slab views).
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(
  get(by = copy, const, attrs(inline)),
  with(const, attrs(inline)),
  set(const, attrs(inline)),
  view = none
)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SlabOptions {
  /// Maximum number of empty slab pages cached per size class before returning excess empty pages
  /// immediately to `GranuleSpanPool`.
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
pub struct SyncOptions {
  /// Maximum number of dynamic thread-owned shards (`1..=4095`).
  ///
  /// An additional permanent shared overflow shard (`index = max_shards`) always exists for
  /// threads beyond this count, non-native-TLS or `no_std + alloc` callers, and thread-teardown
  /// callers.
  max_shards: u16,
  /// Maximum number of remote-free nodes opportunistically drained on a local fast-path
  /// `allocate` before proceeding (`0` disables opportunistic fast-path draining; slow paths,
  /// `stats`, `purge`, scavenge, and `Drop` always drain completely).
  remote_drain_batch: u16,
  /// Whether pool or `EpochOptions::max_chunks` exhaustion automatically runs one coalesced
  /// cross-shard scavenge pass before failing or invoking `FallbackGlobal`.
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
pub struct Options {
  /// Virtual-memory and backing configuration.
  memory: MemoryOptions,
  /// Epoch engine configuration.
  epoch: EpochOptions,
  /// TLSF engine configuration.
  #[cfg_attr(feature = "serde", serde(default))]
  tlsf: TlsfOptions,
  /// Slab engine configuration.
  #[cfg_attr(feature = "serde", serde(default))]
  slab: SlabOptions,
  /// Concurrent sharded arena configuration.
  #[cfg_attr(feature = "serde", serde(default))]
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

  /// Validates concurrent sharding option invariants (`1 <= max_shards <= 4095`).
  #[inline]
  pub const fn validate_sync(&self) -> Result<(), InitError> {
    if self.sync.max_shards == 0 || self.sync.max_shards > SyncOptions::MAX_DYNAMIC_SHARDS {
      return Err(InitError::InvalidOptions);
    }
    Ok(())
  }

  /// Validates common option invariants for the given `PAGE_SHIFT` (`12..=20`) for an owned backing.
  pub const fn validate<const PAGE_SHIFT: u32>(&self) -> Result<(), InitError> {
    if !is_valid_page_shift(PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if let Err(err) = self.validate_owned_backing() {
      return Err(err);
    }
    self.validate_epoch_common::<PAGE_SHIFT>()
  }

  /// Validates option invariants for a caller-supplied external slice backing (`try_from_slice`).
  pub const fn validate_external_slice<const PAGE_SHIFT: u32>(&self) -> Result<(), InitError> {
    if !is_valid_page_shift(PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if let Err(err) = self.validate_external_backing() {
      return Err(err);
    }
    self.validate_epoch_common::<PAGE_SHIFT>()
  }

  /// Validates option invariants for a standalone `LocalTlsfArena` with an owned backing.
  pub const fn validate_tlsf_standalone<P: TlsfProfile>(&self) -> Result<(), InitError> {
    if let Err(err) = self.validate_owned_backing() {
      return Err(err);
    }
    if self.memory.virtual_capacity > tlsf_max_span_bytes::<P>() {
      return Err(InitError::ExceedsProfileLimit);
    }
    Ok(())
  }

  /// Validates option invariants for a standalone `LocalTlsfArena` backed by an external slice.
  pub const fn validate_tlsf_standalone_external_slice(&self) -> Result<(), InitError> {
    self.validate_external_backing()
  }

  /// Validates option invariants and post-rounding TLSF span geometry for a composite arena with
  /// an owned backing, returning the rounded span length in granules.
  pub const fn validate_tlsf_composite<const PAGE_SHIFT: u32, P: TlsfProfile>(
    &self,
  ) -> Result<u32, InitError> {
    if let Err(err) = self.validate_owned_backing() {
      return Err(err);
    }
    self.tlsf.validate_composite_span::<PAGE_SHIFT, P>()
  }

  /// Validates option invariants and post-rounding TLSF span geometry for a composite arena backed
  /// by an external slice, returning the rounded span length in granules.
  pub const fn validate_tlsf_composite_external_slice<const PAGE_SHIFT: u32, P: TlsfProfile>(
    &self,
  ) -> Result<u32, InitError> {
    if let Err(err) = self.validate_external_backing() {
      return Err(err);
    }
    self.tlsf.validate_composite_span::<PAGE_SHIFT, P>()
  }

  /// Validates option invariants for a standalone `LocalSlabArena` with an owned backing.
  pub const fn validate_slab<const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32>(
    &self,
  ) -> Result<(), InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    self.validate_owned_backing()
  }

  /// Validates option invariants for a standalone `LocalSlabArena` backed by an external slice.
  pub const fn validate_slab_external_slice<const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32>(
    &self,
  ) -> Result<(), InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    self.validate_external_backing()
  }

  /// Validates option invariants for a `LocalSlabTlsfArena` with an owned backing, returning the
  /// rounded composite TLSF span length in granules.
  pub const fn validate_slab_tlsf<
    const PAGE_SHIFT: u32,
    const SMALL_MAX_SHIFT: u32,
    P: TlsfProfile,
  >(
    &self,
  ) -> Result<u32, InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    self.validate_tlsf_composite::<PAGE_SHIFT, P>()
  }

  /// Validates option invariants for a `LocalSlabTlsfArena` backed by an external slice, returning
  /// the rounded composite TLSF span length in granules.
  pub const fn validate_slab_tlsf_external_slice<
    const PAGE_SHIFT: u32,
    const SMALL_MAX_SHIFT: u32,
    P: TlsfProfile,
  >(
    &self,
  ) -> Result<u32, InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    self.validate_tlsf_composite_external_slice::<PAGE_SHIFT, P>()
  }

  /// Validates option invariants for a `LocalTlsfEpochArena` with an owned backing, returning the
  /// rounded composite TLSF span length in granules.
  pub const fn validate_tlsf_epoch<const PAGE_SHIFT: u32, P: TlsfProfile>(
    &self,
  ) -> Result<u32, InitError> {
    if let Err(err) = self.validate::<PAGE_SHIFT>() {
      return Err(err);
    }
    self.tlsf.validate_composite_span::<PAGE_SHIFT, P>()
  }

  /// Validates option invariants for a `LocalTlsfEpochArena` backed by an external slice,
  /// returning the rounded composite TLSF span length in granules.
  pub const fn validate_tlsf_epoch_external_slice<const PAGE_SHIFT: u32, P: TlsfProfile>(
    &self,
  ) -> Result<u32, InitError> {
    if let Err(err) = self.validate_external_slice::<PAGE_SHIFT>() {
      return Err(err);
    }
    self.tlsf.validate_composite_span::<PAGE_SHIFT, P>()
  }

  /// Validates option invariants for a `LocalSlabEpochArena` with an owned backing.
  pub const fn validate_slab_epoch<const PAGE_SHIFT: u32, const SMALL_MAX_SHIFT: u32>(
    &self,
  ) -> Result<(), InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    self.validate::<PAGE_SHIFT>()
  }

  /// Validates option invariants for a `LocalSlabEpochArena` backed by an external slice.
  pub const fn validate_slab_epoch_external_slice<
    const PAGE_SHIFT: u32,
    const SMALL_MAX_SHIFT: u32,
  >(
    &self,
  ) -> Result<(), InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    self.validate_external_slice::<PAGE_SHIFT>()
  }

  /// Validates option invariants for a `LocalHybridArena` with an owned backing, returning the
  /// rounded composite TLSF span length in granules.
  pub const fn validate_hybrid<
    const PAGE_SHIFT: u32,
    const SMALL_MAX_SHIFT: u32,
    P: TlsfProfile,
  >(
    &self,
  ) -> Result<u32, InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if let Err(err) = self.validate::<PAGE_SHIFT>() {
      return Err(err);
    }
    self.tlsf.validate_composite_span::<PAGE_SHIFT, P>()
  }

  /// Validates option invariants for a `LocalHybridArena` backed by an external slice, returning
  /// the rounded composite TLSF span length in granules.
  pub const fn validate_hybrid_external_slice<
    const PAGE_SHIFT: u32,
    const SMALL_MAX_SHIFT: u32,
    P: TlsfProfile,
  >(
    &self,
  ) -> Result<u32, InitError> {
    if !is_valid_small_max_shift(SMALL_MAX_SHIFT, PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if let Err(err) = self.validate_external_slice::<PAGE_SHIFT>() {
      return Err(err);
    }
    self.tlsf.validate_composite_span::<PAGE_SHIFT, P>()
  }

  const fn validate_owned_backing(&self) -> Result<(), InitError> {
    if self.memory.virtual_capacity == 0 {
      return Err(InitError::CapacityTooSmall);
    }
    #[cfg(not(any(feature = "std", feature = "alloc")))]
    {
      Err(InitError::UnsupportedOption)
    }
    #[cfg(any(feature = "std", feature = "alloc"))]
    {
      match self.memory.backing {
        BackingKind::AnonymousMmap => {
          #[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
          {
            return Err(InitError::UnsupportedOption);
          }
          #[cfg(all(feature = "std", not(target_family = "wasm")))]
          if let HugePagePolicy::ExplicitShift(shift) = self.memory.huge_pages
            && !is_valid_explicit_shift(shift)
          {
            return Err(InitError::InvalidOptions);
          }
        }
        BackingKind::AlignedHeap => {
          if self.memory.mlock {
            return Err(InitError::UnsupportedOption);
          }
          if !matches!(self.memory.huge_pages, HugePagePolicy::None) {
            return Err(InitError::UnsupportedOption);
          }
        }
      }
      Ok(())
    }
  }

  const fn validate_external_backing(&self) -> Result<(), InitError> {
    if self.memory.mlock {
      return Err(InitError::UnsupportedOption);
    }
    if !matches!(self.memory.huge_pages, HugePagePolicy::None) {
      return Err(InitError::UnsupportedOption);
    }
    Ok(())
  }

  const fn validate_epoch_common<const PAGE_SHIFT: u32>(&self) -> Result<(), InitError> {
    if self.epoch.chunk_size == 0 {
      return Err(InitError::InvalidOptions);
    }
    if bytes_to_granules_ceil(self.epoch.chunk_size, PAGE_SHIFT).is_none() {
      return Err(InitError::InvalidOptions);
    }
    let min_chunks = if self.epoch.initial_chunks > 1 {
      self.epoch.initial_chunks
    } else {
      1
    };
    if let Some(max_chunks) = self.epoch.max_chunks
      && max_chunks < min_chunks
    {
      return Err(InitError::InvalidOptions);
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
