//! Caller-driven `tracing` snapshot export for the `offset` arena surface.

use super::stats::OffsetStats;

/// Emits a structured `tracing` event describing an [`OffsetStats`] snapshot.
pub fn emit_offset_stats(stats: &OffsetStats) {
  tracing::info!(
    target: "rarena::offset::stats",
    capacity = stats.capacity(),
    data_offset = stats.data_offset(),
    allocated = stats.allocated(),
    remaining = stats.remaining(),
    discarded = stats.discarded(),
    freelist_nodes = stats.freelist_nodes(),
    freelist_bytes = stats.freelist_bytes(),
    minimum_segment_size = stats.minimum_segment_size(),
    format_version = ?stats.format_version(),
    read_only = stats.read_only(),
    unify = stats.unify(),
    on_disk = stats.on_disk(),
    "rarena offset stats snapshot"
  );
}
