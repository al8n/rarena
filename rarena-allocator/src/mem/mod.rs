//! Virtual-memory and local/TLS arena allocators implementing Rust 1.100 `core::alloc::Allocator`.

pub(crate) mod epoch;
pub(crate) mod error;
pub(crate) mod granule;
pub(crate) mod local;
pub(crate) mod math;
pub(crate) mod options;
pub(crate) mod region;
pub(crate) mod stats;
/// Native thread-local arena definitions for supported targets.
pub mod tls;

#[cfg(all(
  feature = "tracing",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]
pub(crate) mod tracing_export;

pub(crate) mod sealed {
  pub trait Sealed {}
}

pub use error::{
  ControlError, DestroyError, InitError, ResetError, TlsControlError, TlsResetError,
};
pub use local::{
  LocalArenaBackend, LocalEpochArena, LocalEpochArenaRef, LocalEpochBackend, LocalEpochInner,
  LocalEpochRef,
};
#[cfg(any(feature = "std", feature = "alloc"))]
pub use local::{LocalEpochArenaEpochHandle, LocalEpochArenaHandle, LocalEpochHandle, LocalHandle};
#[cfg(any(feature = "std", feature = "alloc"))]
pub use options::FallbackGlobal;
pub use options::{
  BackingKind, DetailedMetrics, EpochOptions, HugePageFallback, HugePagePolicy, MemoryOptions,
  MetricsPolicy, NoMetrics, OomPolicy, Options, PreFault, PurgeMode, ReturnError,
};
pub use stats::{
  ArenaStats, DiagnosticsSnapshot, EpochStats, MetricsSnapshot, PoolStats, PurgeReport,
};

#[cfg(test)]
mod tests;
