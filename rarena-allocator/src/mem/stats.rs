//! Observability snapshots, purge reports, and zero-overhead compile-time metrics tracking.

/// Result report returned by `purge(mode)`.
///
/// For `PurgeMode::ReleasePhysical`, the following conservation identities hold unconditionally:
/// - `advised_attempted_bytes == advised_succeeded_bytes + failed_bytes`
/// - `scanned_free_bytes == advised_attempted_bytes + skipped_bytes`
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct PurgeReport {
  /// Bytes flushed from engine caches into `GranulePool` in Step 1.
  pub(crate) returned_to_pool_bytes: usize,
  /// Total free-run bytes inspected in Step 2 (`0` for `PurgeMode::ToPool`).
  pub(crate) scanned_free_bytes: usize,
  /// Bytes submitted to OS release advice (`madvise` / `VirtualAlloc(MEM_RESET)`).
  pub(crate) advised_attempted_bytes: usize,
  /// Bytes where OS release advice succeeded.
  pub(crate) advised_succeeded_bytes: usize,
  /// Locked, unaligned-edge, empty-range, or unsupported-backing free bytes skipped in Step 2.
  pub(crate) skipped_bytes: usize,
  /// Bytes where OS release advice returned an error.
  pub(crate) failed_bytes: usize,
}

/// Level-0 virtual-memory region and `GranulePool` capacity and occupancy statistics.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct PoolStats {
  /// Caller-requested virtual capacity (or external slice byte length).
  pub(crate) requested_capacity: usize,
  /// Total raw virtual address space currently held by the backing region.
  pub(crate) raw_reserved_bytes: usize,
  /// Bytes committed by the backing region (`>= usable_window_bytes` when alignment slack remains).
  pub(crate) committed_bytes: usize,
  /// Aligned usable window length (`metadata_reserved_bytes + user_data_bytes`).
  pub(crate) usable_window_bytes: usize,
  /// Bytes reserved at the start of the usable window for metadata tables.
  pub(crate) metadata_reserved_bytes: usize,
  /// Bytes available to the data granule pool (`usable_window_bytes - metadata_reserved_bytes`).
  pub(crate) user_data_bytes: usize,
  /// Bytes currently occupied by active `InternalMeta` descriptor granules (`<= user_data_bytes`).
  pub(crate) internal_meta_active_bytes: usize,
  /// Total number of operational data granules (`0..total_data_granules`).
  pub(crate) total_data_granules: u32,
  /// Total number of free granules currently indexed in `GranulePool`.
  pub(crate) free_granules: u32,
  /// Exact length (in granules) of the largest maximal free run currently in `GranulePool`.
  pub(crate) largest_free_span_granules: u32,
  /// Bytes locked in RAM (`mlock` / `VirtualLock`).
  pub(crate) locked_bytes: usize,
}

/// Epoch engine state and chunk accounting snapshot.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct EpochStats {
  /// Whether an active ordinary chunk is currently installed.
  pub(crate) active_chunk: bool,
  /// Current bump cursor in bytes inside the active chunk (`0` if no active chunk).
  pub(crate) active_cursor_bytes: usize,
  /// Capacity in bytes of the active chunk (`0` if no active chunk).
  pub(crate) active_capacity_bytes: usize,
  /// Diagnostic generation counter of the active chunk (`0` if no active chunk).
  pub(crate) active_generation: u64,
  /// Next diagnostic generation counter to assign.
  pub(crate) next_generation: u64,
  /// Number of currently owned ordinary chunks across `Active`, `Sealed`, `SealedEmpty`, and `Idle`.
  pub(crate) owned_ordinary_chunks: usize,
  /// Number of currently owned dedicated `Oversize` chunks.
  pub(crate) owned_oversize_chunks: usize,
  /// Number of chunks currently parked in the `Idle` list.
  pub(crate) idle_chunks: usize,
  /// Number of owned ordinary chunks that are shorter than `chunk_size`. The engine takes them when
  /// the pool has no longer run, or `max_chunks` does not leave as much.
  pub(crate) short_chunks: usize,
  /// Non-resettable live allocation count across all physical epoch chunks.
  pub(crate) epoch_region_live_allocs: usize,
}

/// TLSF engine occupancy and span-cache statistics snapshot.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct TlsfStats {
  /// Number of free physical blocks currently indexed in TLSF segregated buckets.
  pub(crate) free_blocks: usize,
  /// Sum of physical block sizes (including block headers) across all free TLSF blocks.
  pub(crate) free_bytes: usize,
  /// Largest free physical block size (in bytes) currently indexed in TLSF buckets.
  pub(crate) largest_free_block_bytes: usize,
  /// Number of currently active spans owned by the TLSF engine (`1` for standalone arenas).
  pub(crate) active_spans: usize,
  /// Number of active spans that are shorter than `span_size`. The engine takes them when the pool has
  /// no longer run.
  pub(crate) short_spans: usize,
  /// Number of empty spans currently held in the composite TLSF empty-span cache.
  pub(crate) empty_cached_spans: usize,
  /// Configured maximum number of cached empty spans (`0` for standalone arenas).
  pub(crate) empty_span_cache_limit: usize,
}

/// Slab engine page-list occupancy and slot accounting snapshot.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct SlabStats {
  /// Number of configured size classes in the active [`SizeClassTable`](super::SizeClassTable).
  pub(crate) class_count: usize,
  /// Number of slab pages currently on `Partial` lists (`0 < used < slot_cap`).
  pub(crate) partial_pages: usize,
  /// Number of slab pages currently on `Full` lists (`used == slot_cap`).
  pub(crate) full_pages: usize,
  /// Number of empty slab pages currently cached in `EmptyCached` lists (`used == 0`).
  pub(crate) empty_cached_pages: usize,
  /// Configured maximum number of cached empty slab pages per size class.
  pub(crate) empty_page_cache_limit: usize,
  /// Number of currently live allocated slots across all `Partial` and `Full` pages.
  pub(crate) live_slots: usize,
  /// Total slot bytes currently occupied by live allocations (`sum(used * slot_size)`).
  pub(crate) live_slot_bytes: usize,
  /// Total free slots currently available inside `Partial` pages (`sum(slot_cap - used)`).
  pub(crate) free_slots_in_partial_pages: usize,
}

/// Optional detailed hot-path metrics snapshot (present only when `MetricsPolicy = DetailedMetrics`).
///
/// These counters are never reset by `take_diagnostics()`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct MetricsSnapshot {
  /// Sum of currently live returned region allocation lengths in bytes.
  pub(crate) live_returned_bytes: usize,
  /// Monotonic peak of `live_returned_bytes`.
  pub(crate) peak_live_returned_bytes: usize,
  /// Cumulative successful `allocate` / `allocate_zeroed` (and `0 -> nonzero` `grow*`) operations.
  pub(crate) alloc_count: u64,
  /// Cumulative completed `deallocate` (and normal `nonzero -> 0` `shrink`) operations.
  pub(crate) dealloc_count: u64,
  /// Cumulative successful nonzero-to-nonzero `grow`, `grow_zeroed`, and `shrink` operations.
  pub(crate) realloc_count: u64,
  /// Cumulative allocations/relocations satisfied by `FallbackGlobal`.
  pub(crate) fallback_alloc_count: u64,
  /// Cumulative deallocations forwarded to `FallbackGlobal`.
  pub(crate) fallback_dealloc_count: u64,
  /// Cumulative backend-admitted operations that returned `Err(AllocError)`.
  pub(crate) failed_alloc_count: u64,
  /// Cumulative requested bytes across successful allocations and reallocations.
  pub(crate) bytes_requested_total: u64,
  /// Cumulative in-place tail LIFO hits in the `Active` chunk of the epoch engine (`TAIL_LIFO == true`).
  pub(crate) tail_lifo_hits: u64,
  /// Cumulative in-place region `grow` / `grow_zeroed` hits (`old.size() > 0 && new.size() > old.size()`).
  pub(crate) in_place_grow_hits: u64,
}

/// Concurrent sharding and remote-free state snapshot returned inside [`ArenaStats`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct SyncStats {
  /// Configured number of dynamic shard slots (`1..=4095`, excluding the overflow shard).
  pub(crate) max_shards: u16,
  /// Dynamic shards currently in `Active` state (bound to a live thread).
  pub(crate) active_shards: u16,
  /// Dynamic shards currently in `Abandoned` state (eligible for adoption or reaping).
  pub(crate) abandoned_shards: u16,
  /// Dynamic shards currently in `Free` state (empty and quiescent).
  pub(crate) free_shards: u16,
  /// Dynamic shards observed in `Reaping` state during this snapshot.
  pub(crate) reaping_shards: u16,
  /// Dynamic shards permanently in `Exhausted` state after generation saturation.
  pub(crate) exhausted_shards: u16,
  /// Live allocations currently owned by the permanent shared overflow shard.
  pub(crate) overflow_live_allocs: usize,
  /// Live direct `HugeSpan` allocations owned directly by the shared granule pool.
  pub(crate) huge_live_allocs: usize,
}

/// Resettable diagnostic event counters drained and zeroed by `take_diagnostics()`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct DiagnosticsSnapshot {
  /// Backend-admitted allocator calls that failed and returned `Err(AllocError)`.
  pub(crate) oom_events: u64,
  /// Public allocator calls that succeeded by falling back to `Global`.
  pub(crate) fallback_events: u64,
  /// Explicit huge-page reservations that fell back to regular pages under `HugePageFallback::Regular`.
  pub(crate) hugepage_fallback_events: u64,
  /// Completed `purge(mode)` calls returning `Ok(_)`.
  pub(crate) purge_calls: u64,
  /// Non-ZST allocator or maintenance calls rejected due to an in-flight/occupied state.
  pub(crate) reentry_rejected_events: u64,
  /// How often the arena has emptied its caches because it could not serve a request with them. For a
  /// shared arena, that is a pass over all shards. For a local one, it counts if it gave anything back.
  pub(crate) scavenge_calls: u64,
  /// Shard-binding misses that routed to the permanent overflow shard due to shard exhaustion.
  pub(crate) shard_overflow_events: u64,
  /// Frees of a pointer that no engine of the arena knows. They did nothing. An arena that is one
  /// TLSF span cannot tell.
  pub(crate) ignored_frees: u64,
}

/// Point-in-time arena statistics snapshot returned by `stats()`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct ArenaStats {
  /// Backing region and granule pool statistics.
  pub(crate) pool: PoolStats,
  /// Epoch engine statistics (when the arena includes an epoch engine).
  pub(crate) epoch: Option<EpochStats>,
  /// TLSF engine statistics (when the arena includes a TLSF engine).
  pub(crate) tlsf: Option<TlsfStats>,
  /// Slab engine statistics (when the arena includes a slab engine).
  pub(crate) slab: Option<SlabStats>,
  /// Concurrent sharding statistics (`Some(...)` on concurrent arenas, `None` on local/TLS arenas).
  pub(crate) sync: Option<SyncStats>,
  /// Mandatory non-resettable count of currently live in-region allocations.
  pub(crate) region_live_allocs: usize,
  /// Mandatory non-resettable count of currently live `FallbackGlobal` allocations.
  pub(crate) fallback_live_allocs: usize,
  /// The bytes of these allocations: by so much does the arena exceed its capacity now.
  pub(crate) fallback_live_bytes: usize,
  /// Mandatory non-resettable count of in-region frees retained during reentrancy.
  pub(crate) retained_region_frees: usize,
  /// Mandatory non-resettable count of `FallbackGlobal` frees retained during reentrancy.
  pub(crate) retained_fallback_frees: usize,
  /// Optional detailed metrics (`None` under `NoMetrics`, `Some(...)` under `DetailedMetrics`).
  pub(crate) metrics: Option<MetricsSnapshot>,
}

impl ArenaStats {
  /// Returns total live allocations across both the arena region and global fallback.
  #[inline]
  pub const fn total_live_allocs(&self) -> usize {
    self
      .region_live_allocs
      .saturating_add(self.fallback_live_allocs)
  }
}

/// Crate-internal sealed tracker interface guaranteeing zero bytes and zero instructions for `NoMetrics`.
pub trait MetricsTracker: Default + Copy {
  /// Whether the allocator needs to compute and record metric-only events.
  const ENABLED: bool;

  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type GlobalSync: super::sync::SyncMetricsTracker;

  fn record_region_alloc(&mut self, requested: usize, returned: usize);
  fn record_fallback_alloc(&mut self, requested: usize);
  fn record_region_to_region_realloc(
    &mut self,
    prev_phys: usize,
    new_requested: usize,
    new_returned: usize,
  );
  fn record_region_to_global_realloc(&mut self, prev_phys: usize, new_requested: usize);
  fn record_global_to_global_realloc(&mut self, new_requested: usize);
  fn record_region_dealloc(&mut self, prev_phys: usize);
  fn record_fallback_dealloc(&mut self);
  fn record_failed_alloc(&mut self);
  fn record_tail_lifo_hit(&mut self);
  fn record_in_place_grow_hit(&mut self);
  fn snapshot(&self) -> Option<MetricsSnapshot>;
}

/// Zero-sized metrics storage used by [`NoMetrics`](super::options::NoMetrics).
#[derive(Debug, Default, Clone, Copy)]
pub struct NoMetricsStorage;

impl MetricsTracker for NoMetricsStorage {
  const ENABLED: bool = false;

  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type GlobalSync = super::sync::NoSyncMetricsStorage;

  #[inline(always)]
  fn record_region_alloc(&mut self, _requested: usize, _returned: usize) {}

  #[inline(always)]
  fn record_fallback_alloc(&mut self, _requested: usize) {}

  #[inline(always)]
  fn record_region_to_region_realloc(
    &mut self,
    _prev_phys: usize,
    _new_requested: usize,
    _new_returned: usize,
  ) {
  }

  #[inline(always)]
  fn record_region_to_global_realloc(&mut self, _prev_phys: usize, _new_requested: usize) {}

  #[inline(always)]
  fn record_global_to_global_realloc(&mut self, _new_requested: usize) {}

  #[inline(always)]
  fn record_region_dealloc(&mut self, _prev_phys: usize) {}

  #[inline(always)]
  fn record_fallback_dealloc(&mut self) {}

  #[inline(always)]
  fn record_failed_alloc(&mut self) {}

  #[inline(always)]
  fn record_tail_lifo_hit(&mut self) {}

  #[inline(always)]
  fn record_in_place_grow_hit(&mut self) {}

  #[inline(always)]
  fn snapshot(&self) -> Option<MetricsSnapshot> {
    None
  }
}

/// Detailed metrics storage used by [`DetailedMetrics`](super::options::DetailedMetrics).
#[derive(Debug, Default, Clone, Copy)]
pub struct DetailedMetricsStorage {
  inner: MetricsSnapshot,
}

// Nothing here saturates: no process lives until a count of events or a sum of bytes exceeds a `u64`, and
// what is live fits into the region. A saturating operation takes four instructions instead of one.
impl MetricsTracker for DetailedMetricsStorage {
  const ENABLED: bool = true;

  #[cfg(all(
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  ))]
  type GlobalSync = super::sync::DetailedSyncMetricsStorage;

  #[inline]
  fn record_region_alloc(&mut self, requested: usize, returned: usize) {
    self.inner.live_returned_bytes = self.inner.live_returned_bytes.wrapping_add(returned);
    if self.inner.live_returned_bytes > self.inner.peak_live_returned_bytes {
      self.inner.peak_live_returned_bytes = self.inner.live_returned_bytes;
    }
    self.inner.alloc_count = self.inner.alloc_count.wrapping_add(1);
    self.inner.bytes_requested_total = self
      .inner
      .bytes_requested_total
      .wrapping_add(requested as u64);
  }

  #[inline]
  fn record_fallback_alloc(&mut self, requested: usize) {
    self.inner.alloc_count = self.inner.alloc_count.wrapping_add(1);
    self.inner.fallback_alloc_count = self.inner.fallback_alloc_count.wrapping_add(1);
    self.inner.bytes_requested_total = self
      .inner
      .bytes_requested_total
      .wrapping_add(requested as u64);
  }

  #[inline]
  fn record_region_to_region_realloc(
    &mut self,
    prev_phys: usize,
    new_requested: usize,
    new_returned: usize,
  ) {
    self.inner.live_returned_bytes = self
      .inner
      .live_returned_bytes
      .wrapping_sub(prev_phys)
      .wrapping_add(new_returned);
    if self.inner.live_returned_bytes > self.inner.peak_live_returned_bytes {
      self.inner.peak_live_returned_bytes = self.inner.live_returned_bytes;
    }
    self.inner.realloc_count = self.inner.realloc_count.wrapping_add(1);
    self.inner.bytes_requested_total = self
      .inner
      .bytes_requested_total
      .wrapping_add(new_requested as u64);
  }

  #[inline]
  fn record_region_to_global_realloc(&mut self, prev_phys: usize, new_requested: usize) {
    self.inner.live_returned_bytes = self.inner.live_returned_bytes.wrapping_sub(prev_phys);
    self.inner.realloc_count = self.inner.realloc_count.wrapping_add(1);
    self.inner.fallback_alloc_count = self.inner.fallback_alloc_count.wrapping_add(1);
    self.inner.bytes_requested_total = self
      .inner
      .bytes_requested_total
      .wrapping_add(new_requested as u64);
  }

  #[inline]
  fn record_global_to_global_realloc(&mut self, new_requested: usize) {
    self.inner.realloc_count = self.inner.realloc_count.wrapping_add(1);
    self.inner.bytes_requested_total = self
      .inner
      .bytes_requested_total
      .wrapping_add(new_requested as u64);
  }

  #[inline]
  fn record_region_dealloc(&mut self, prev_phys: usize) {
    self.inner.live_returned_bytes = self.inner.live_returned_bytes.wrapping_sub(prev_phys);
    self.inner.dealloc_count = self.inner.dealloc_count.wrapping_add(1);
  }

  #[inline]
  fn record_fallback_dealloc(&mut self) {
    self.inner.dealloc_count = self.inner.dealloc_count.wrapping_add(1);
    self.inner.fallback_dealloc_count = self.inner.fallback_dealloc_count.wrapping_add(1);
  }

  #[inline]
  fn record_failed_alloc(&mut self) {
    self.inner.failed_alloc_count = self.inner.failed_alloc_count.wrapping_add(1);
  }

  #[inline]
  fn record_tail_lifo_hit(&mut self) {
    self.inner.tail_lifo_hits = self.inner.tail_lifo_hits.wrapping_add(1);
  }

  #[inline]
  fn record_in_place_grow_hit(&mut self) {
    self.inner.in_place_grow_hits = self.inner.in_place_grow_hits.wrapping_add(1);
  }

  #[inline]
  fn snapshot(&self) -> Option<MetricsSnapshot> {
    Some(self.inner)
  }
}

/// Internal resettable diagnostic event accumulator stored inside arena backends.
#[derive(Debug, Default, Clone, Copy)]
pub(crate) struct DiagnosticsCounters {
  pub(crate) oom_events: u64,
  pub(crate) fallback_events: u64,
  pub(crate) hugepage_fallback_events: u64,
  pub(crate) purge_calls: u64,
  pub(crate) scavenge_calls: u64,
}

impl DiagnosticsCounters {
  #[inline]
  pub(crate) fn record_oom(&mut self) {
    self.oom_events = self.oom_events.saturating_add(1);
  }

  #[inline]
  pub(crate) fn record_fallback(&mut self) {
    self.fallback_events = self.fallback_events.saturating_add(1);
  }

  #[inline]
  pub(crate) fn record_hugepage_fallback(&mut self) {
    self.hugepage_fallback_events = self.hugepage_fallback_events.saturating_add(1);
  }

  #[inline]
  pub(crate) fn record_purge(&mut self) {
    self.purge_calls = self.purge_calls.saturating_add(1);
  }

  #[inline]
  pub(crate) fn record_scavenge(&mut self) {
    self.scavenge_calls = self.scavenge_calls.saturating_add(1);
  }

  #[inline]
  pub(crate) fn take(
    &mut self,
    reentry_rejected_events: u64,
    ignored_frees: u64,
  ) -> DiagnosticsSnapshot {
    let snap = DiagnosticsSnapshot {
      oom_events: self.oom_events,
      fallback_events: self.fallback_events,
      hugepage_fallback_events: self.hugepage_fallback_events,
      purge_calls: self.purge_calls,
      reentry_rejected_events,
      scavenge_calls: self.scavenge_calls,
      shard_overflow_events: 0,
      ignored_frees,
    };
    self.oom_events = 0;
    self.fallback_events = 0;
    self.hugepage_fallback_events = 0;
    self.purge_calls = 0;
    self.scavenge_calls = 0;
    snap
  }
}
