#![cfg_attr(not(doctest), doc = include_str!("../README.md"))]
#![cfg_attr(doctest, doc = "The examples of the README are the tests of `Readme`.")]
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

// The README has no line that only a test needs, because not every place hides such lines. So its examples
// are tests here, where all features are that they use.
#[cfg(all(
  doctest,
  feature = "mem",
  feature = "offset",
  feature = "std",
  target_has_atomic = "64"
))]
#[doc = include_str!("../README.md")]
struct Readme;

// The configurations of the unit tests are those of the integration tests, which name this crate.
#[cfg(all(test, feature = "mem"))]
extern crate self as rarena_allocator;

#[cfg(any(
  feature = "mem",
  all(feature = "offset", any(feature = "std", feature = "alloc"))
))]
mod page_policy;

// The module has its own documentation. Another line here would make rustdoc look for its links outside
// the module.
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
