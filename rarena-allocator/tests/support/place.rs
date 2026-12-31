//! Where the suites of `offset` have their arenas: on the heap, or in slices.

#![allow(dead_code, reason = "no test uses all of it")]

use core::{arena::MaybeUninit, cell::RefCell, ptr::NonNull, slice};
use std::alloc::{Layout, alloc, dealloc};

use rarena_allocator::segment::{Borrows, Error, FormatVersion, SegmentOptions};

/// Lends blocks of memory, and takes them back when it goes.
///
/// Each is a block of the heap of its own, so that Miri and the address sanitizer see its end.
#[derive(Default)]
pub struct Lender(RefCell<Vec<(NonNull<u8>, Layout)>>);

impl Lender {
  /// Lends `len` bytes at a multiple of 4,096. They have no value.
  #[allow(clippy::mut_from_ref, reason = "each call lends another block")]
  pub fn lend(&self, len: usize) -> &mut [MaybeUninit<u8>] {
    let layout = Layout::from_size_align(len.max(1), 4096).unwrap();
    // SAFETY: The size is not 0.
    let block = NonNull::new(unsafe { alloc(layout) }).unwrap();
    self.0.borrow_mut().push((block, layout));
    // SAFETY: Nobody else has this block, and it stays for as long as the lender is borrowed.
    unsafe { slice::from_raw_parts_mut(block.as_ptr().cast(), len) }
  }
}

impl Drop for Lender {
  fn drop(&mut self) {
    for (block, layout) in self.0.get_mut().drain(..) {
      // SAFETY: It was allocated with this layout, and the borrow is over.
      unsafe { dealloc(block.as_ptr(), layout) };
    }
  }
}

/// Where a suite has its arenas.
#[derive(Clone, Copy)]
pub struct Place<'m> {
  options: SegmentOptions,
  /// Lends a slice for each arena. Without it, they lie on the heap.
  lender: Option<&'m Lender>,
}

impl Place<'_> {
  /// The heap.
  pub fn heap(options: SegmentOptions) -> Self {
    Self {
      options,
      lender: None,
    }
  }

  /// What a suite begins with, unless it chooses the format and the layout itself.
  pub fn options(self) -> SegmentOptions {
    self.options
  }
}

/// Runs `suite` with arenas on the heap, and in slices of each of these kinds.
pub fn everywhere(slices: &[SegmentOptions], suite: impl Fn(Place<'_>)) {
  suite(Place::heap(SegmentOptions::new()));
  for &options in slices {
    in_slices(options, &suite);
  }
}

/// Runs `suite` with arenas in slices.
pub fn in_slices(options: SegmentOptions, suite: impl Fn(Place<'_>)) {
  let (version, unify) = (options.format_version(), options.unify());
  std::println!("in slices, format {version:?}, unify {unify}");
  let lender = Lender::default();
  suite(Place {
    options,
    lender: Some(&lender),
  });
}

/// `options` with each format and each layout.
pub fn every_kind(options: SegmentOptions) -> [SegmentOptions; 4] {
  let v0 = options.with_format_version(FormatVersion::V0);
  [options, options.with_unify(true), v0, v0.with_unify(true)]
}

pub trait AllocIn {
  /// `alloc` or `in_slice`, as the place wants it. The slice ends where the arena does.
  fn alloc_in<'m, A: Borrows<'m>>(self, place: Place<'m>) -> Result<A, Error>;
}

impl AllocIn for SegmentOptions {
  fn alloc_in<'m, A: Borrows<'m>>(self, place: Place<'m>) -> Result<A, Error> {
    match place.lender {
      None => self.alloc(),
      Some(lender) => self.in_slice(lender.lend(self.capacity() as usize)),
    }
  }
}
