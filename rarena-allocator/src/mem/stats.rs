//! What an arena says about itself, and how it counts.

/// What one call of `purge` has done.
///
/// The system is asked only with [`PurgeMode::ReleasePhysical`](super::PurgeMode::ReleasePhysical). Then
/// `scanned_free_bytes` is the sum of `advised_attempted_bytes` and `skipped_bytes`, and
/// `advised_attempted_bytes` is that of `advised_succeeded_bytes` and `failed_bytes`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct PurgeReport {
  /// What the engines have given back to the arena.
  pub(crate) returned_to_pool_bytes: usize,
  /// The bytes of all free granules, once the engines had given theirs back.
  pub(crate) scanned_free_bytes: usize,
  /// What the system was asked to take back.
  pub(crate) advised_attempted_bytes: usize,
  /// What the system has taken back.
  pub(crate) advised_succeeded_bytes: usize,
  /// What the system was not asked to take back: locked memory, memory that the arena has not mapped
  /// itself, ends that are no whole pages, and everything on a system that cannot do it.
  pub(crate) skipped_bytes: usize,
  /// What the system has refused to take back.
  pub(crate) failed_bytes: usize,
}

/// The memory of an arena, and how much of it no engine has.
///
/// The numbers that a [`Footprint`](super::Footprint) has too have the same names there. An arena that is
/// one TLSF span has no granules. [`TlsfStats`] tells what is free there.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct PoolStats {
  /// The capacity that the options asked for, or the length of the caller's memory.
  pub(crate) requested_capacity: usize,
  /// What the arena has from the system, from the global allocator or from the caller.
  pub(crate) reserved_bytes: usize,
  /// How much of `reserved_bytes` the arena may write to.
  pub(crate) committed_bytes: usize,
  /// The memory that the arena works with. The rest of `reserved_bytes` is lost to alignment.
  pub(crate) usable_bytes: usize,
  /// The page map, the lists of the free granules, and in a local arena the places for the blocks at hand. All
  /// of it lies at the start of the usable memory.
  pub(crate) metadata_bytes: usize,
  /// The descriptors that the engines keep of their pages, spans and chunks.
  pub(crate) descriptor_bytes: usize,
  /// What is left for blocks. A TLSF engine keeps a header of a word for each of its blocks in there.
  pub(crate) data_bytes: usize,
  /// How much of the arena's memory is locked in RAM.
  pub(crate) locked_bytes: usize,
  /// How many granules `data_bytes` has.
  pub(crate) granules: u32,
  /// How many granules no engine has.
  pub(crate) free_granules: u32,
  /// How many granules the longest free run has.
  pub(crate) longest_free_run: u32,
}

/// The chunks of the epoch engine. For a shared arena, these are the sums over its shards.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct EpochStats {
  /// Whether there is an active chunk, which is the one that the next block can come from.
  pub(crate) active_chunk: bool,
  /// How many bytes of the active chunk have been given out.
  pub(crate) active_cursor_bytes: usize,
  /// The length of the active chunk in bytes.
  pub(crate) active_capacity_bytes: usize,
  /// The number of the active chunk. For a shared arena, the highest one.
  pub(crate) active_generation: u64,
  /// The number that the next chunk gets.
  pub(crate) next_generation: u64,
  /// How many chunks the engine has, without those of `owned_oversize_chunks`.
  pub(crate) owned_ordinary_chunks: usize,
  /// How many blocks have a chunk of their own, because they are longer than `chunk_size`.
  pub(crate) owned_oversize_chunks: usize,
  /// How many chunks without a block the engine keeps for later.
  pub(crate) idle_chunks: usize,
  /// How many chunks are shorter than `chunk_size`. The engine takes such a one if the arena has no
  /// longer run, or if `max_chunks` does not leave as much.
  pub(crate) short_chunks: usize,
  /// How many blocks of the engine are live.
  pub(crate) epoch_region_live_allocs: usize,
}

/// The spans of the TLSF engine, and the free blocks in them. For a shared arena, these are the sums over
/// its shards.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct TlsfStats {
  /// How many free blocks there are.
  pub(crate) free_blocks: usize,
  /// The bytes of all free blocks, with their headers.
  pub(crate) free_bytes: usize,
  /// The bytes of the longest free block, with its header.
  pub(crate) largest_free_block_bytes: usize,
  /// How many spans have a live block. An arena that is one span always counts it.
  pub(crate) active_spans: usize,
  /// How many of the `active_spans` are shorter than `span_size`. The engine takes such a one if the
  /// arena has no longer run.
  pub(crate) short_spans: usize,
  /// How many spans without a block the engine keeps for later.
  pub(crate) empty_cached_spans: usize,
  /// How many spans without a block the engine may keep. In a shared arena, each shard may keep as many.
  pub(crate) empty_span_cache_limit: usize,
}

/// The pages of the slab engine. For a shared arena, these are the sums over its shards.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct SlabStats {
  /// The number of [`SIZE_CLASSES`](super::Config::SIZE_CLASSES).
  pub(crate) class_count: usize,
  /// How many pages have a free slot, and a block that is live or at hand.
  pub(crate) partial_pages: usize,
  /// How many pages have no free slot. A block at hand keeps its slot.
  pub(crate) full_pages: usize,
  /// How many pages without a block the engine keeps for later.
  pub(crate) empty_cached_pages: usize,
  /// How many pages without a block the engine may keep for each size class. In a shared arena, each
  /// shard may keep as many.
  pub(crate) empty_page_cache_limit: usize,
  /// How many blocks of the engine are live.
  pub(crate) live_slots: usize,
  /// The bytes of the slots that these blocks have.
  pub(crate) live_slot_bytes: usize,
  /// How many blocks lie at hand, in a shared arena those of all threads together. They are free, and wait for the
  /// next allocations of their size class. Their pages keep them until `purge` takes them back, or until the arena
  /// needs the memory. What another thread of a shared arena has at hand, it can keep.
  pub(crate) cached_slots: usize,
  /// The bytes of the slots that these blocks have.
  pub(crate) cached_slot_bytes: usize,
  /// How many slots are free in the `partial_pages`.
  pub(crate) free_slots_in_partial_pages: usize,
}

/// What an arena with [`DetailedMetrics`](super::DetailedMetrics) has counted since it was made.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct MetricsSnapshot {
  /// The bytes of the live blocks in the arena. A block counts with the length that `allocate` returned.
  pub(crate) live_returned_bytes: usize,
  /// The most that `live_returned_bytes` has ever been.
  pub(crate) peak_live_returned_bytes: usize,
  /// How many blocks were allocated.
  pub(crate) alloc_count: u64,
  /// How many blocks were freed.
  pub(crate) dealloc_count: u64,
  /// How often a block was resized, in place or not.
  pub(crate) realloc_count: u64,
  /// How many blocks came from the global allocator, with those that moved there when they were resized.
  pub(crate) fallback_alloc_count: u64,
  /// How many blocks went back to the global allocator.
  pub(crate) fallback_dealloc_count: u64,
  /// How many requests were refused.
  pub(crate) failed_alloc_count: u64,
  /// The bytes of all requests that were not refused.
  pub(crate) bytes_requested_total: u64,
  /// How often a block at the cursor of the epoch engine was freed or resized, so that the cursor moved
  /// back or on.
  pub(crate) tail_lifo_hits: u64,
  /// How often a block in the arena has grown without a move.
  pub(crate) in_place_grow_hits: u64,
}

/// The shards of a shared arena, and the blocks outside of them.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct SyncStats {
  /// How many threads can have a shard at once.
  pub(crate) max_shards: u16,
  /// How many shards have a thread.
  pub(crate) active_shards: u16,
  /// How many shards have lost their thread and still hold memory. Another thread can take one over.
  pub(crate) abandoned_shards: u16,
  /// How many shards hold nothing and wait for a thread.
  pub(crate) free_shards: u16,
  /// How many shards were just being emptied.
  pub(crate) reaping_shards: u16,
  /// How many shards can have no other thread any more, because they cannot count further. That takes more
  /// than 2^60 threads.
  pub(crate) exhausted_shards: u16,
  /// How many blocks are live in the shard that all other threads share.
  pub(crate) overflow_live_allocs: usize,
  /// How many live blocks have granules of their own. They belong to no shard.
  pub(crate) huge_live_allocs: usize,
}

/// What has happened to an arena since somebody last called `take_diagnostics`, which returns this and
/// begins again with zeros.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct DiagnosticsSnapshot {
  /// How many requests were refused.
  pub(crate) oom_events: u64,
  /// How many blocks came from the global allocator, because the arena had no room.
  pub(crate) fallback_events: u64,
  /// 1 if the system had no explicit huge pages for the arena, so that it got ordinary ones.
  pub(crate) hugepage_fallback_events: u64,
  /// How often `purge` was called.
  pub(crate) purge_calls: u64,
  /// How often the arena has emptied its caches because it could not serve a request with them. For a
  /// shared arena, that is a pass over all shards. For a local one, it counts if there was anything in them.
  pub(crate) scavenge_calls: u64,
  /// How often a thread has looked for a shard and found none.
  pub(crate) shard_overflow_events: u64,
  /// Frees of a pointer that no engine of the arena knows. They did nothing. An arena that is one
  /// TLSF span cannot tell.
  pub(crate) ignored_frees: u64,
}

/// The state of an arena, as `stats` returns it.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct ArenaStats {
  /// The memory.
  pub(crate) pool: PoolStats,
  /// The epoch engine, if the arena has one.
  pub(crate) epoch: Option<EpochStats>,
  /// The TLSF engine, if the arena has one.
  pub(crate) tlsf: Option<TlsfStats>,
  /// The slab engine, if the arena has one.
  pub(crate) slab: Option<SlabStats>,
  /// The shards, if the arena is a shared one.
  pub(crate) sync: Option<SyncStats>,
  /// How many blocks in the arena are live.
  pub(crate) region_live_allocs: usize,
  /// How many blocks of the global allocator are live.
  pub(crate) fallback_live_allocs: usize,
  /// The bytes of the blocks of the global allocator that are live. By so much does the arena exceed its
  /// capacity now.
  pub(crate) fallback_live_bytes: usize,
  /// What the arena has counted, if it has [`DetailedMetrics`](super::DetailedMetrics).
  pub(crate) metrics: Option<MetricsSnapshot>,
}

impl ArenaStats {
  /// How many blocks are live, in the arena and in the global allocator.
  #[inline]
  pub const fn total_live_allocs(&self) -> usize {
    self
      .region_live_allocs
      .saturating_add(self.fallback_live_allocs)
  }
}

/// What the arenas tell of their operations. [`NoMetrics`](super::NoMetrics) keeps nothing, and takes
/// neither memory nor instructions for that.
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
  /// All blocks of the region are gone.
  fn record_reset(&mut self) {}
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

  fn record_reset(&mut self) {
    self.inner.live_returned_bytes = 0;
  }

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
  pub(crate) fn take(&mut self, ignored_frees: u64) -> DiagnosticsSnapshot {
    let snap = DiagnosticsSnapshot {
      oom_events: self.oom_events,
      fallback_events: self.fallback_events,
      hugepage_fallback_events: self.hugepage_fallback_events,
      purge_calls: self.purge_calls,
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
