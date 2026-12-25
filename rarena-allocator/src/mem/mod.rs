//! Arenas in memory, which are [`Allocator`](core::alloc::Allocator)s: for one thread, or shared.
//!
//! - [`LocalArena`] and [`SyncArena`] are the two arenas. A [`Config`] names their engines and all that
//!   is fixed at compile time, and the aliases, [`LocalHybridArena`] for example, take the default of
//!   it. [`Options`] say the rest when an arena is made.
//! - `&`, `Rc` and `Arc` of an arena are allocators too. [`EpochView`] is one for the epoch engine
//!   alone, and [`thread_local_arena!`](crate::thread_local_arena) and
//!   [`static_arena!`](crate::static_arena) make types without a size.

pub(crate) mod config;
pub(crate) mod engine;
pub(crate) mod epoch;
pub(crate) mod error;
#[cfg(any(feature = "std", feature = "alloc"))]
pub(crate) mod footprint;
pub(crate) mod granule;
#[cfg(any(feature = "std", feature = "alloc"))]
pub(crate) mod handle;
pub(crate) mod local;
#[cfg(any(feature = "std", feature = "alloc"))]
pub(crate) mod losses;
pub(crate) mod math;
pub(crate) mod options;
pub(crate) mod region;
pub(crate) mod scrub;
pub(crate) mod slab;
pub(crate) mod stats;
#[cfg(all(
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]
pub(crate) mod sync;
/// What [`thread_local_arena!`](crate::thread_local_arena) needs, on the targets that have it.
#[doc(hidden)]
pub mod tls;
pub(crate) mod tlsf;
pub(crate) mod view;

#[cfg(all(
  feature = "tracing",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]
pub(crate) mod tracing_export;

pub(crate) mod sealed {
  pub trait Sealed {}
}

pub use crate::page_policy::{HugePageFallback, HugePagePolicy, PreFault};
pub use config::{
  CompactTlsf, Config, DEFAULT_SIZE_CLASSES, FullTlsf, OnExhausted, SlotTracker, TlsfProfile,
  assert_config,
};
pub use engine::{
  Engines, Epoch, HasEpoch, HasSlab, HasTlsf, Hybrid, Slab, SlabEpoch, SlabTlsf, Tlsf, TlsfEpoch,
};
pub use error::{BadOption, Busy, DestroyError, InitError, OsError};
#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
pub use footprint::Footprint;
#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
pub use handle::{ArenaHandle, Behind};
pub use local::{
  LocalArena, LocalEpochArena, LocalHybridArena, LocalSlabArena, LocalSlabEpochArena,
  LocalSlabTlsfArena, LocalTlsfArena, LocalTlsfEpochArena,
};
#[cfg(all(any(feature = "std", feature = "alloc"), target_has_atomic = "ptr"))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(
    feature = "mem",
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "ptr"
  )))
)]
pub use losses::{Losses, losses};
pub use options::{
  BackingKind, DetailedMetrics, EpochOptions, MemoryOptions, Metrics, NoMetrics, Options,
  PurgeMode, SlabOptions, SyncOptions, TlsfOptions,
};
pub use stats::{
  ArenaStats, DiagnosticsSnapshot, EpochStats, MetricsSnapshot, PoolStats, PurgeReport, SlabStats,
  SyncStats, TlsfStats,
};
#[cfg(all(
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(
    feature = "mem",
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  )))
)]
pub use sync::{
  SyncArena, SyncEpochArena, SyncHybridArena, SyncSlabArena, SyncSlabEpochArena, SyncSlabTlsfArena,
  SyncTlsfArena, SyncTlsfEpochArena,
};
pub use view::{EpochAccess, EpochView};

#[cfg(all(feature = "std", target_has_atomic = "64", target_has_atomic = "ptr"))]
#[doc(hidden)]
pub use sync::threads;

/// What [`static_arena!`](crate::static_arena) needs.
#[cfg(all(
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]
#[doc(hidden)]
pub mod __private {
  pub use super::handle::StaticSlot;
}

/// Counts what the TLSF engine and the page map do, for the benchmark of the operations.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use tlsf::measure_tlsf_vs_pagemap_ops;

#[cfg(test)]
#[path = "../../tests/support/config.rs"]
mod test_config;
#[cfg(test)]
mod tests;
