//! Virtual-memory and local/TLS arena allocators implementing Rust 1.100 `core::alloc::Allocator`.

pub(crate) mod error;
pub(crate) mod math;
pub(crate) mod options;
pub(crate) mod stats;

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
#[cfg(any(feature = "std", feature = "alloc"))]
pub use options::FallbackGlobal;
pub use options::{
  BackingKind, DetailedMetrics, EpochOptions, HugePageFallback, HugePagePolicy, MemoryOptions,
  MetricsPolicy, NoMetrics, OomPolicy, Options, PreFault, PurgeMode, ReturnError,
};
pub use stats::{
  ArenaStats, DiagnosticsSnapshot, EpochStats, MetricsSnapshot, PoolStats, PurgeReport,
};
