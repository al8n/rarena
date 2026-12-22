//! Virtual-memory and local/TLS arena allocators implementing Rust 1.100 `core::alloc::Allocator`.

pub(crate) mod config;
pub(crate) mod epoch;
pub(crate) mod error;
pub(crate) mod granule;
pub(crate) mod local;
pub(crate) mod math;
pub(crate) mod options;
pub(crate) mod region;
pub(crate) mod slab;
pub(crate) mod stats;
/// Native thread-local arena definitions for supported targets.
pub mod tls;
pub(crate) mod tlsf;

#[cfg(all(
  feature = "tracing",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]
pub(crate) mod tracing_export;

pub(crate) mod sealed {
  pub trait Sealed {}
}

#[cfg(target_pointer_width = "32")]
pub use config::GeometricClasses32;
pub use config::{
  BitmapTracker, DefaultSlabClasses, DefaultTlsfProfile, FreeTracker, GeometricClasses,
  IntrusiveFreelist, MAX_SLAB_CLASSES, MIN_GUARANTEED_ALIGN, SizeClassTable, TlsfProfile,
};
#[cfg(target_pointer_width = "32")]
pub use config::{TlsfSl4Align8Fl28, TlsfSl5Align8Fl28};
#[cfg(target_pointer_width = "64")]
pub use config::{TlsfSl4Align16Fl28, TlsfSl5Align16Fl32};
pub use error::{
  ControlError, DestroyError, InitError, ResetError, TlsControlError, TlsResetError,
};
pub use local::{
  LocalArenaBackend, LocalEpochArena, LocalEpochArenaRef, LocalEpochBackend, LocalEpochInner,
  LocalEpochRef, LocalHybridArena, LocalHybridInner, LocalHybridRef, LocalSlabArena,
  LocalSlabBackend, LocalSlabEpochArena, LocalSlabEpochArenaRef, LocalSlabEpochInner,
  LocalSlabInner, LocalSlabTlsfArena, LocalSlabTlsfInner, LocalTlsfArena,
  LocalTlsfCompositeBackend, LocalTlsfEpochArena, LocalTlsfEpochArenaRef, LocalTlsfEpochInner,
  LocalTlsfInner,
};
#[cfg(any(feature = "std", feature = "alloc"))]
pub use local::{
  LocalEpochArenaEpochHandle, LocalEpochArenaHandle, LocalEpochHandle, LocalHandle,
  LocalHybridEpochHandle, LocalHybridHandle, LocalSlabArenaHandle, LocalSlabEpochArenaEpochHandle,
  LocalSlabEpochArenaHandle, LocalSlabTlsfArenaHandle, LocalTlsfArenaHandle,
  LocalTlsfEpochArenaEpochHandle, LocalTlsfEpochArenaHandle,
};
#[cfg(any(feature = "std", feature = "alloc"))]
pub use options::FallbackGlobal;
pub use options::{
  BackingKind, DetailedMetrics, EpochOptions, HugePageFallback, HugePagePolicy, MemoryOptions,
  MetricsPolicy, NoMetrics, OomPolicy, Options, PreFault, PurgeMode, ReturnError, SlabOptions,
  TlsfOptions,
};
pub use stats::{
  ArenaStats, DiagnosticsSnapshot, EpochStats, MetricsSnapshot, PoolStats, PurgeReport, SlabStats,
  TlsfStats,
};
/// Measure TLSF operations and page map writes for the operation-count benchmark.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use tlsf::measure_tlsf_vs_pagemap_ops;

#[cfg(test)]
mod tests;
