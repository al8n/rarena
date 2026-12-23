#![doc = include_str!("../README.md")]
#![cfg_attr(all(not(feature = "std"), not(test)), no_std)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, allow(unused_attributes))]
#![deny(missing_docs)]
#![forbid(unsafe_op_in_unsafe_fn)]

#[cfg(all(
  not(feature = "std"),
  not(test),
  feature = "alloc",
  any(feature = "mem", feature = "offset")
))]
extern crate alloc as std;

#[cfg(any(
  feature = "mem",
  all(feature = "offset", any(feature = "std", feature = "alloc"))
))]
mod page_policy;

/// Virtual-memory and local/TLS arena allocators (`v0.8` `core::alloc::Allocator` surface).
#[cfg(feature = "mem")]
#[cfg_attr(docsrs, doc(cfg(feature = "mem")))]
pub mod mem;

/// Offset-addressed lock-free and single-threaded arena allocators with persistence support.
#[cfg(all(feature = "offset", any(feature = "std", feature = "alloc")))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(feature = "offset", any(feature = "std", feature = "alloc"))))
)]
pub mod offset;

/// Caller-driven `tracing` snapshot export (`emit_stats`, `emit_purge`, `emit_diagnostics`, `emit_offset_stats`).
#[cfg(all(
  any(feature = "mem", feature = "offset"),
  feature = "tracing",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(
    any(feature = "mem", feature = "offset"),
    feature = "tracing",
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "ptr"
  )))
)]
pub mod tracing {
  #[cfg(feature = "mem")]
  #[cfg_attr(docsrs, doc(cfg(feature = "mem")))]
  pub use crate::mem::tracing_export::{emit_diagnostics, emit_purge, emit_stats};

  #[cfg(feature = "offset")]
  #[cfg_attr(docsrs, doc(cfg(feature = "offset")))]
  pub use crate::offset::tracing_export::emit_offset_stats;
}
