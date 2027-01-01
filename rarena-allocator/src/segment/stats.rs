use super::FormatVersion;

/// Point-in-time statistics snapshot returned by [`AnySegment::stats`](super::AnySegment::stats).
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct SegmentStats {
  /// Total capacity of the segment in bytes.
  pub(crate) capacity: u32,
  /// Byte offset where allocatable data starts.
  pub(crate) data_offset: u32,
  /// Current high-water bump offset in bytes.
  pub(crate) allocated: u32,
  /// Unallocated bump bytes remaining (`capacity - allocated`).
  pub(crate) remaining: u32,
  /// Cumulative saturating count of discarded bytes.
  pub(crate) discarded: u32,
  /// Number of live reusable segments currently linked in the freelist.
  pub(crate) freelist_nodes: u32,
  /// Sum of reusable bytes across all live segments in the freelist.
  pub(crate) freelist_bytes: u32,
  /// Configured minimum segment size threshold.
  pub(crate) minimum_segment_size: u32,
  /// On-disk / unified memory format version of this segment.
  pub(crate) format_version: FormatVersion,
  /// Whether this segment is mapped read-only.
  pub(crate) read_only: bool,
  /// Whether the segment uses the unified inline-header memory layout.
  pub(crate) unify: bool,
  /// Whether the segment is backed by a persistent on-disk file mapping.
  pub(crate) on_disk: bool,
}
