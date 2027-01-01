#![cfg_attr(not(doctest), doc = include_str!("../README.md"))]
#![cfg_attr(doctest, doc = "The examples of the README are the tests of `Readme`.")]
#![no_std]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, allow(unused_attributes))]
#![deny(missing_docs)]

#[cfg(any(
  feature = "arena",
  all(feature = "segment", any(feature = "std", feature = "alloc"))
))]
pub use rarena_allocator::*;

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
