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
  any(feature = "arena", feature = "segment")
))]
extern crate alloc as std;

// The README has no line that only a test needs, because not every place hides such lines. So its examples
// are tests here, where all features are that they use.
#[cfg(all(
  doctest,
  feature = "arena",
  feature = "segment",
  feature = "std",
  target_has_atomic = "64"
))]
#[doc = include_str!("../README.md")]
struct Readme;

// The unit tests share files with the integration tests, which name this crate.
#[cfg(all(
  test,
  any(
    feature = "arena",
    all(feature = "segment", any(feature = "std", feature = "alloc"))
  )
))]
extern crate self as rarena_allocator;

#[cfg(any(
  feature = "arena",
  all(feature = "segment", any(feature = "std", feature = "alloc"))
))]
mod page_policy;

// This module and the next one have their own documentation. Another line here would make rustdoc look for its
// links outside the module.
#[cfg(feature = "arena")]
#[cfg_attr(docsrs, doc(cfg(feature = "arena")))]
pub mod arena;

#[cfg(all(feature = "segment", any(feature = "std", feature = "alloc")))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(feature = "segment", any(feature = "std", feature = "alloc"))))
)]
pub mod segment;

#[cfg(any(
  feature = "arena",
  all(feature = "segment", any(feature = "std", feature = "alloc"))
))]
#[cfg_attr(
  docsrs,
  doc(cfg(any(
    feature = "arena",
    all(feature = "segment", any(feature = "std", feature = "alloc"))
  )))
)]
pub use page_policy::{HugePageFallback, HugePagePolicy, PreFault};

#[cfg(feature = "arena")]
#[cfg_attr(docsrs, doc(cfg(feature = "arena")))]
pub use arena::{
  ArenaOptions, LocalArena, LocalEpochArena, LocalHybridArena, LocalSlabArena, LocalSlabEpochArena,
  LocalSlabTlsfArena, LocalTlsfArena, LocalTlsfEpochArena,
};

#[cfg(all(
  feature = "arena",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(
    feature = "arena",
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64",
    target_has_atomic = "ptr"
  )))
)]
pub use arena::{
  Arena, EpochArena, HybridArena, SlabArena, SlabEpochArena, SlabTlsfArena, TlsfArena,
  TlsfEpochArena,
};

#[cfg(all(feature = "segment", any(feature = "std", feature = "alloc")))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(feature = "segment", any(feature = "std", feature = "alloc"))))
)]
pub use segment::{LocalSegment, SegmentOptions};

#[cfg(all(
  feature = "segment",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64"
))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(
    feature = "segment",
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "64"
  )))
)]
pub use segment::Segment;

/// Caller-driven `tracing` snapshot export (`emit_stats`, `emit_purge`, `emit_diagnostics`, `emit_segment_stats`).
#[cfg(all(
  any(feature = "arena", feature = "segment"),
  feature = "tracing",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(
    any(feature = "arena", feature = "segment"),
    feature = "tracing",
    any(feature = "std", feature = "alloc"),
    target_has_atomic = "ptr"
  )))
)]
pub mod tracing {
  #[cfg(feature = "arena")]
  #[cfg_attr(docsrs, doc(cfg(feature = "arena")))]
  pub use crate::arena::tracing_export::{emit_diagnostics, emit_purge, emit_stats};

  #[cfg(feature = "segment")]
  #[cfg_attr(docsrs, doc(cfg(feature = "segment")))]
  pub use crate::segment::tracing_export::emit_segment_stats;
}
