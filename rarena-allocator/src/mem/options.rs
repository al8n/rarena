//! Configuration types and sealed policy traits for `mem` arenas.

use super::{
  error::InitError,
  math::{bytes_to_granules_ceil, is_valid_page_shift},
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
pub enum HugePagePolicy {
  /// Regular OS pages.
  None,
  /// Transparent huge pages (`MADV_HUGEPAGE` on Linux; ignored on platforms without THP).
  Transparent,
  /// Explicit 2 MiB huge pages (`MAP_HUGETLB | MAP_HUGE_2MB` on Linux, `MEM_LARGE_PAGES` on Windows).
  Explicit2MiB,
  /// Explicit 1 GiB huge pages (`MAP_HUGETLB | MAP_HUGE_1GB` on Linux).
  Explicit1GiB,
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
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct MemoryOptions {
  /// Requested virtual capacity in bytes for owned backings.
  pub virtual_capacity: usize,
  /// Owned backing strategy (`AnonymousMmap` or `AlignedHeap`).
  pub backing: BackingKind,
  /// Prefault policy applied at initialization.
  pub prefault: PreFault,
  /// Lock the initialized range in RAM (`mlock` / `VirtualLock`).
  pub mlock: bool,
  /// Huge-page / large-page reservation policy.
  pub huge_pages: HugePagePolicy,
  /// Fallback policy when explicit huge pages cannot be reserved.
  pub huge_page_fallback: HugePageFallback,
  /// Scrub freed user bytes before writing internal free metadata or returning tails.
  pub zero_on_free: bool,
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

  /// Sets the requested virtual capacity in bytes.
  #[must_use]
  #[inline]
  pub const fn with_virtual_capacity(mut self, bytes: usize) -> Self {
    self.virtual_capacity = bytes;
    self
  }

  /// Sets the owned backing strategy.
  #[must_use]
  #[inline]
  pub const fn with_backing(mut self, backing: BackingKind) -> Self {
    self.backing = backing;
    self
  }

  /// Sets the prefault policy.
  #[must_use]
  #[inline]
  pub const fn with_prefault(mut self, prefault: PreFault) -> Self {
    self.prefault = prefault;
    self
  }

  /// Enables or disables locking memory in RAM.
  #[must_use]
  #[inline]
  pub const fn with_mlock(mut self, mlock: bool) -> Self {
    self.mlock = mlock;
    self
  }

  /// Sets the huge-page reservation policy.
  #[must_use]
  #[inline]
  pub const fn with_huge_pages(mut self, huge_pages: HugePagePolicy) -> Self {
    self.huge_pages = huge_pages;
    self
  }

  /// Sets the huge-page fallback policy.
  #[must_use]
  #[inline]
  pub const fn with_huge_page_fallback(mut self, fallback: HugePageFallback) -> Self {
    self.huge_page_fallback = fallback;
    self
  }

  /// Enables or disables scrubbing user bytes on deallocation and tail-splitting shrink.
  #[must_use]
  #[inline]
  pub const fn with_zero_on_free(mut self, zero_on_free: bool) -> Self {
    self.zero_on_free = zero_on_free;
    self
  }
}

impl Default for MemoryOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

/// Configuration for the epoch bump engine (`EpochCore` / `LocalEpochArena`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct EpochOptions {
  /// Target size in bytes of each ordinary epoch chunk (rounded up to a multiple of granule size).
  pub chunk_size: usize,
  /// Number of ordinary chunks eagerly acquired at initialization (`0` enables lazy first-alloc init).
  pub initial_chunks: usize,
  /// Optional hard cap on total owned chunks (`owned_ordinary_chunks + owned_oversize_chunks`).
  pub max_chunks: Option<usize>,
  /// Whether idle chunks above `initial_chunks` are automatically returned to `GranuleSpanPool`.
  pub release_excess_chunks: bool,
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

  /// Sets the target ordinary chunk size in bytes.
  #[must_use]
  #[inline]
  pub const fn with_chunk_size(mut self, bytes: usize) -> Self {
    self.chunk_size = bytes;
    self
  }

  /// Sets the number of eagerly acquired ordinary chunks (`0` for lazy initialization).
  #[must_use]
  #[inline]
  pub const fn with_initial_chunks(mut self, chunks: usize) -> Self {
    self.initial_chunks = chunks;
    self
  }

  /// Sets the optional hard cap on total owned ordinary plus oversize chunks.
  #[must_use]
  #[inline]
  pub const fn with_max_chunks(mut self, max_chunks: Option<usize>) -> Self {
    self.max_chunks = max_chunks;
    self
  }

  /// Sets whether excess idle chunks above `initial_chunks` are released back to the granule pool.
  #[must_use]
  #[inline]
  pub const fn with_release_excess_chunks(mut self, release: bool) -> Self {
    self.release_excess_chunks = release;
    self
  }
}

impl Default for EpochOptions {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

/// Top-level configuration for `mem` arenas.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Options {
  /// Virtual-memory and backing configuration.
  pub memory: MemoryOptions,
  /// Epoch engine configuration.
  pub epoch: EpochOptions,
}

impl Options {
  /// Creates default arena options.
  #[inline]
  pub const fn new() -> Self {
    Self {
      memory: MemoryOptions::new(),
      epoch: EpochOptions::new(),
    }
  }

  /// Replaces the memory options.
  #[must_use]
  #[inline]
  pub const fn with_memory(mut self, memory: MemoryOptions) -> Self {
    self.memory = memory;
    self
  }

  /// Replaces the epoch options.
  #[must_use]
  #[inline]
  pub const fn with_epoch(mut self, epoch: EpochOptions) -> Self {
    self.epoch = epoch;
    self
  }

  /// Validates common option invariants for the given `PAGE_SHIFT` (`12..=20`) for an owned backing.
  pub const fn validate<const PAGE_SHIFT: u32>(&self) -> Result<(), InitError> {
    if !is_valid_page_shift(PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if self.memory.virtual_capacity == 0 {
      return Err(InitError::CapacityTooSmall);
    }
    match self.memory.backing {
      BackingKind::AnonymousMmap => {
        #[cfg(not(all(feature = "std", not(target_family = "wasm"))))]
        {
          return Err(InitError::UnsupportedOption);
        }
      }
      BackingKind::AlignedHeap => {
        #[cfg(not(any(feature = "std", feature = "alloc")))]
        {
          return Err(InitError::UnsupportedOption);
        }
        #[cfg(any(feature = "std", feature = "alloc"))]
        {
          if self.memory.mlock {
            return Err(InitError::UnsupportedOption);
          }
          if !matches!(self.memory.huge_pages, HugePagePolicy::None) {
            return Err(InitError::UnsupportedOption);
          }
        }
      }
    }
    self.validate_epoch_common::<PAGE_SHIFT>()
  }

  /// Validates option invariants for a caller-supplied external slice backing (`try_from_slice`).
  pub const fn validate_external_slice<const PAGE_SHIFT: u32>(&self) -> Result<(), InitError> {
    if !is_valid_page_shift(PAGE_SHIFT) {
      return Err(InitError::InvalidOptions);
    }
    if self.memory.mlock {
      return Err(InitError::UnsupportedOption);
    }
    if !matches!(self.memory.huge_pages, HugePagePolicy::None) {
      return Err(InitError::UnsupportedOption);
    }
    self.validate_epoch_common::<PAGE_SHIFT>()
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
