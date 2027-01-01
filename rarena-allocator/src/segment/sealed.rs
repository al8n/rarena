use core::cell::Cell;

#[cfg(target_has_atomic = "64")]
use super::common::AtomicU64;
use super::{
  AnySegment, BytesMut, BytesRefMut, Error, Freelist, Meta, Owned, RefMut,
  common::{AtomicUsize, Ordering, UnsafeCell, UnsafeCellExt},
  memory::Memory,
};

pub trait RefCounter {
  fn new(val: usize) -> Self;

  fn fetch_add(&self, val: usize, ordering: Ordering) -> usize;

  fn fetch_sub(&self, val: usize, ordering: Ordering) -> usize;
}

impl RefCounter for AtomicUsize {
  #[inline]
  fn new(val: usize) -> Self {
    AtomicUsize::new(val)
  }

  #[inline]
  fn fetch_add(&self, val: usize, ordering: Ordering) -> usize {
    self.fetch_add(val, ordering)
  }

  #[inline]
  fn fetch_sub(&self, val: usize, ordering: Ordering) -> usize {
    self.fetch_sub(val, ordering)
  }
}

impl RefCounter for UnsafeCell<usize> {
  #[inline]
  fn new(val: usize) -> Self {
    UnsafeCell::new(val)
  }

  #[inline]
  fn fetch_add(&self, value: usize, _ordering: Ordering) -> usize {
    let val = self.as_inner_ref_mut();
    let old = *val;
    *val += value;
    old
  }

  #[inline]
  fn fetch_sub(&self, value: usize, _ordering: Ordering) -> usize {
    let val = self.as_inner_ref_mut();
    let old = *val;
    *val -= value;
    old
  }
}

pub trait GenerationCounter {
  fn new(val: u64) -> Self;
  fn load(&self) -> u64;
  fn bump(&self);
}

#[cfg(target_has_atomic = "64")]
impl GenerationCounter for crossbeam_utils::CachePadded<AtomicU64> {
  #[inline]
  fn new(val: u64) -> Self {
    crossbeam_utils::CachePadded::new(AtomicU64::new(val))
  }

  #[inline(always)]
  fn load(&self) -> u64 {
    (**self).load(Ordering::Acquire)
  }

  #[inline]
  fn bump(&self) {
    (**self).fetch_add(1, Ordering::Release);
  }
}

impl GenerationCounter for Cell<u64> {
  #[inline]
  fn new(val: u64) -> Self {
    Cell::new(val)
  }

  #[inline(always)]
  fn load(&self) -> u64 {
    self.get()
  }

  #[inline]
  fn bump(&self) {
    self.set(self.get().wrapping_add(1));
  }
}

pub trait PathRefCounter: Clone {
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn new(path: std::path::PathBuf) -> Self;

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn as_path(&self) -> &std::path::Path;
}

#[cfg(not(feature = "std"))]
impl<T> PathRefCounter for std::sync::Arc<T> {}

#[cfg(feature = "std")]
impl PathRefCounter for std::sync::Arc<std::path::PathBuf> {
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn new(path: std::path::PathBuf) -> Self {
    std::sync::Arc::new(path)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn as_path(&self) -> &std::path::Path {
    self
  }
}

#[cfg(feature = "std")]
impl PathRefCounter for std::rc::Rc<std::path::PathBuf> {
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn new(path: std::path::PathBuf) -> Self {
    std::rc::Rc::new(path)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn as_path(&self) -> &std::path::Path {
    self
  }
}

#[cfg(not(feature = "std"))]
impl<T> PathRefCounter for std::rc::Rc<T> {}

pub trait HeaderV0Ops: Sized {
  fn new(data_offset: u32, min_segment_size: u32) -> Self;
  fn load_allocated(&self) -> u32;
  fn load_min_segment_size(&self) -> u32;
  fn reset_in_place(&self, data_offset: u32, min_segment_size: u32);
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn discard_freelist_in_place(&self);
  #[cfg(all(loom, test))]
  fn loom_snapshot(&self) -> (u64, u32);
}

pub trait HeaderV1Ops: Sized {
  fn new(data_offset: u32, min_segment_size: u32, page_alignment_cap: u32) -> Self;
  fn load_allocated(&self) -> u32;
  fn load_min_segment_size(&self) -> u32;
  fn reset_in_place(&self, data_offset: u32, min_segment_size: u32);
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn discard_freelist_in_place(&self);
  #[cfg(all(loom, test))]
  fn loom_snapshot(&self) -> (u32, u32, u32, u32, u32, u32, u32, u32, [u8; 8]);
}

/// Sealed trait preventing external implementations of [`Buffer`](super::Buffer).
pub trait SealedBuffer {}

impl<A: AnySegment> SealedBuffer for BytesMut<A> {}
impl<A: AnySegment> SealedBuffer for BytesRefMut<'_, A> {}
impl<T, A: AnySegment> SealedBuffer for Owned<T, A> {}
impl<T, A: AnySegment> SealedBuffer for RefMut<'_, T, A> {}

/// Sealed trait preventing external implementations of [`AnySegment`](super::AnySegment).
#[allow(private_bounds)]
pub trait Sealed:
  Sized
  + Clone
  + From<
    Memory<
      Self::RefCounter,
      Self::PathRefCounter,
      Self::HeaderV0,
      Self::HeaderV1,
      Self::Generation,
    >,
  > + AsRef<
    Memory<
      Self::RefCounter,
      Self::PathRefCounter,
      Self::HeaderV0,
      Self::HeaderV1,
      Self::Generation,
    >,
  >
{
  type PathRefCounter: PathRefCounter;
  type RefCounter: RefCounter;
  type HeaderV0: HeaderV0Ops;
  type HeaderV1: HeaderV1Ops;
  type Generation: GenerationCounter;

  #[doc(hidden)]
  fn generation(&self) -> u64;

  #[doc(hidden)]
  fn effective_page_align_cap(&self) -> usize;

  #[doc(hidden)]
  fn freelist_mode(&self) -> Freelist;

  #[doc(hidden)]
  fn try_bump_chunk(&self, size: u32, align: u32, target_chunk_size: u32) -> Option<(u32, u32)>;

  #[doc(hidden)]
  fn alloc_aligned_raw(
    &self,
    size: u32,
    align: u32,
    absorb_into_ptr_size: bool,
    zero_payload: bool,
  ) -> Result<Option<Meta>, Error>;

  #[doc(hidden)]
  fn try_reclaim_tail(&self, used_end: u32, tail_rem: u32) -> bool;
}
