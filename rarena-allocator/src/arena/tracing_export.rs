//! Pure caller-driven `tracing` snapshot export functions.
//!
//! No library-controlled allocator, drop, or maintenance method on the `mem` surface invokes any
//! `tracing` subscriber. Callers explicitly capture snapshots via `stats()`, `purge()`, or
//! `take_diagnostics()` and pass them to these functions outside allocator call stacks.

use super::stats::{ArenaStats, DiagnosticsSnapshot, PurgeReport};

/// Emits a structured `tracing` event describing an [`ArenaStats`] snapshot.
pub fn emit_stats(stats: &ArenaStats) {
  let pool = stats.pool();
  let m = stats.metrics().unwrap_or_default();
  let has_metrics = stats.metrics().is_some();
  let epoch_live = stats.epoch().map_or(0, |e| e.epoch_region_live_allocs());
  let epoch_ordinary = stats.epoch().map_or(0, |e| e.owned_ordinary_chunks());
  let epoch_oversize = stats.epoch().map_or(0, |e| e.owned_oversize_chunks());
  let epoch_short = stats.epoch().map_or(0, |e| e.short_chunks());
  let tlsf_free_blocks = stats.tlsf().map_or(0, |t| t.free_blocks());
  let tlsf_free_bytes = stats.tlsf().map_or(0, |t| t.free_bytes());
  let tlsf_largest_free_block_bytes = stats.tlsf().map_or(0, |t| t.largest_free_block_bytes());
  let tlsf_active_spans = stats.tlsf().map_or(0, |t| t.active_spans());
  let tlsf_short_spans = stats.tlsf().map_or(0, |t| t.short_spans());
  let tlsf_empty_cached_spans = stats.tlsf().map_or(0, |t| t.empty_cached_spans());
  let slab_partial_pages = stats.slab().map_or(0, |s| s.partial_pages());
  let slab_full_pages = stats.slab().map_or(0, |s| s.full_pages());
  let slab_empty_cached_pages = stats.slab().map_or(0, |s| s.empty_cached_pages());
  let slab_live_slots = stats.slab().map_or(0, |s| s.live_slots());
  let slab_live_slot_bytes = stats.slab().map_or(0, |s| s.live_slot_bytes());
  let slab_cached_slots = stats.slab().map_or(0, |s| s.cached_slots());
  let slab_cached_slot_bytes = stats.slab().map_or(0, |s| s.cached_slot_bytes());
  let sync = stats.sync().unwrap_or_default();
  let is_sync = stats.sync().is_some();
  tracing::info!(
    target: "rarena::stats",
    requested_capacity = pool.requested_capacity(),
    reserved_bytes = pool.reserved_bytes(),
    committed_bytes = pool.committed_bytes(),
    usable_bytes = pool.usable_bytes(),
    metadata_bytes = pool.metadata_bytes(),
    descriptor_bytes = pool.descriptor_bytes(),
    data_bytes = pool.data_bytes(),
    locked_bytes = pool.locked_bytes(),
    granules = pool.granules(),
    free_granules = pool.free_granules(),
    longest_free_run = pool.longest_free_run(),
    region_live_allocs = stats.region_live_allocs(),
    fallback_live_allocs = stats.fallback_live_allocs(),
    fallback_live_bytes = stats.fallback_live_bytes(),
    epoch_region_live_allocs = epoch_live,
    epoch_ordinary_chunks = epoch_ordinary,
    epoch_oversize_chunks = epoch_oversize,
    epoch_short_chunks = epoch_short,
    tlsf_free_blocks = tlsf_free_blocks,
    tlsf_free_bytes = tlsf_free_bytes,
    tlsf_largest_free_block_bytes = tlsf_largest_free_block_bytes,
    tlsf_active_spans = tlsf_active_spans,
    tlsf_short_spans = tlsf_short_spans,
    tlsf_empty_cached_spans = tlsf_empty_cached_spans,
    slab_partial_pages = slab_partial_pages,
    slab_full_pages = slab_full_pages,
    slab_empty_cached_pages = slab_empty_cached_pages,
    slab_live_slots = slab_live_slots,
    slab_live_slot_bytes = slab_live_slot_bytes,
    slab_cached_slots = slab_cached_slots,
    slab_cached_slot_bytes = slab_cached_slot_bytes,
    sync_arena = is_sync,
    sync_max_shards = sync.max_shards(),
    sync_active_shards = sync.active_shards(),
    sync_abandoned_shards = sync.abandoned_shards(),
    sync_free_shards = sync.free_shards(),
    sync_reaping_shards = sync.reaping_shards(),
    sync_exhausted_shards = sync.exhausted_shards(),
    sync_overflow_live_allocs = sync.overflow_live_allocs(),
    sync_huge_live_allocs = sync.huge_live_allocs(),
    detailed_metrics = has_metrics,
    live_returned_bytes = m.live_returned_bytes(),
    peak_live_returned_bytes = m.peak_live_returned_bytes(),
    alloc_count = m.alloc_count(),
    dealloc_count = m.dealloc_count(),
    realloc_count = m.realloc_count(),
    fallback_alloc_count = m.fallback_alloc_count(),
    fallback_dealloc_count = m.fallback_dealloc_count(),
    failed_alloc_count = m.failed_alloc_count(),
    bytes_requested_total = m.bytes_requested_total(),
    tail_lifo_hits = m.tail_lifo_hits(),
    in_place_grow_hits = m.in_place_grow_hits(),
    "rarena stats snapshot"
  );
}

/// Emits a structured `tracing` event describing a [`PurgeReport`].
pub fn emit_purge(report: &PurgeReport) {
  tracing::info!(
    target: "rarena::purge",
    returned_to_pool_bytes = report.returned_to_pool_bytes(),
    scanned_free_bytes = report.scanned_free_bytes(),
    advised_attempted_bytes = report.advised_attempted_bytes(),
    advised_succeeded_bytes = report.advised_succeeded_bytes(),
    skipped_bytes = report.skipped_bytes(),
    failed_bytes = report.failed_bytes(),
    "rarena purge report"
  );
}

/// Emits a structured `tracing` event describing a [`DiagnosticsSnapshot`].
pub fn emit_diagnostics(diag: &DiagnosticsSnapshot) {
  tracing::info!(
    target: "rarena::diagnostics",
    oom_events = diag.oom_events(),
    fallback_events = diag.fallback_events(),
    hugepage_fallback_events = diag.hugepage_fallback_events(),
    purge_calls = diag.purge_calls(),
    scavenge_calls = diag.scavenge_calls(),
    shard_overflow_events = diag.shard_overflow_events(),
    ignored_frees = diag.ignored_frees(),
    "rarena diagnostics snapshot"
  );
}
