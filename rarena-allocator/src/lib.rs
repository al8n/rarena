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

/// Virtual-memory and local/TLS arena allocators (`v0.8` `core::alloc::Allocator` surface).
#[cfg(feature = "mem")]
#[cfg_attr(docsrs, doc(cfg(feature = "mem")))]
pub mod mem;

/// Legacy offset-addressed lock-free arena allocator (`v0.7` surface).
#[cfg(all(feature = "offset", any(feature = "std", feature = "alloc")))]
#[cfg_attr(
  docsrs,
  doc(cfg(all(feature = "offset", any(feature = "std", feature = "alloc"))))
)]
pub mod offset;
