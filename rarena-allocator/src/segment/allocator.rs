use core::{
  hash::{BuildHasher, Hasher},
  num::NonZeroU32,
  ptr::NonNull,
};

use super::{vacant::ReservationTarget, *};

#[inline]
fn aligned_pointer_offset<T>(base: *const u8, offset: usize, capacity: usize) -> usize {
  let offset = u32::try_from(offset).expect("offset exceeds arena range");
  let aligned =
    align_offset_for_base::<T>(base, offset).expect("aligned offset exceeds arena range") as usize;
  assert!(
    aligned
      .checked_add(mem::size_of::<T>())
      .is_some_and(|end| end <= capacity),
    "aligned pointer out of bounds"
  );
  aligned
}

macro_rules! impl_bytes_utils_for_allocator {
  ($this:ident::$from:ident($ty:ident, $offset:ident)) => {{
    const SIZE: usize = core::mem::size_of::<$ty>();

    let allocated = $this.allocated();
    if $offset.checked_add(SIZE).is_none_or(|end| end > allocated) {
      return Err(Error::OutOfBounds { $offset, allocated });
    }

    // SAFETY: Checked `$offset + SIZE <= allocated`, and caller upholds initialized-extent
    // and synchronization preconditions.
    let buf = unsafe {
      let ptr = $this.raw_ptr().add($offset);
      core::slice::from_raw_parts(ptr, SIZE)
    };

    Ok($ty::$from(buf.try_into().unwrap()))
  }};
  (unsafe $this:ident::$from:ident($ty:ident, $offset:ident)) => {{
    const SIZE: usize = core::mem::size_of::<$ty>();

    // SAFETY: Caller guarantees `$offset..$offset + SIZE` is in-bounds, initialized, and race-free.
    let buf = unsafe {
      let ptr = $this.raw_ptr().add($offset);
      core::slice::from_raw_parts(ptr, SIZE)
    };

    $ty::$from(buf.try_into().unwrap())
  }};
}

macro_rules! define_bytes_utils {
  ($($ty:ident:$endian:literal), +$(,)?) => {
    $(
      paste::paste! {
        #[doc = "Returns a `" $ty "` from the allocator at `offset`."]
        ///
        /// # Safety
        /// - Every byte in `offset..offset + size_of::<T>()` must be initialized.
        /// - No concurrent unsynchronized writes may overlap this range.
        unsafe fn [< get_ $ty _ $endian >](&self, offset: usize) -> Result<$ty, Error> {
          impl_bytes_utils_for_allocator!(self::[< from_ $endian _bytes >]($ty, offset))
        }

        #[doc = "Returns a `" $ty "` from the allocator at `offset` without bounds checking."]
        ///
        /// # Safety
        /// - `offset..offset + size_of::<T>()` must be within allocated memory, initialized,
        ///   and free of concurrent unsynchronized writes.
        unsafe fn [< get_ $ty _ $endian _unchecked>](&self, offset: usize) -> $ty {
          impl_bytes_utils_for_allocator!(unsafe self::[< from_ $endian _bytes >]($ty, offset))
        }
      }
    )*
  };
}

macro_rules! impl_leb128_utils_for_allocator {
  ($this:ident($ty:ident, $offset:ident, $size:literal)) => {{
    let allocated = $this.allocated();
    if $offset >= allocated {
      return Err(Error::OutOfBounds { $offset, allocated });
    }

    // SAFETY: `$offset < allocated`, `gap <= allocated - $offset`, and caller guarantees
    // initialized bytes and no concurrent unsynchronized writes in this range.
    let buf = unsafe {
      let ptr = $this.get_pointer($offset);
      let gap = (allocated - $offset).min($size);
      core::slice::from_raw_parts(ptr, gap)
    };

    paste::paste! {
      varing::[< decode_ $ty _varint >](buf)
        .map_err(|err| Error::DecodeVarint(DecodeVarintError::from_varing(err)))
    }
  }};
}

macro_rules! define_leb128_utils {
  ($($ty:ident:$size:literal), +$(,)?) => {
    $(
      paste::paste! {
        #[doc = "Returns a `" $ty "` in LEB128 format from the allocator at `offset`."]
        ///
        /// # Safety
        /// - Every byte read in `offset..min(allocated, offset + max_varint_len)` must be initialized.
        /// - No concurrent unsynchronized writes may overlap this range.
        unsafe fn [< get_ $ty _varint >](&self, offset: usize) -> Result<(NonZeroUsize, $ty), Error> {
          impl_leb128_utils_for_allocator!(self($ty, offset, $size))
        }
      }
    )*
  };
}

/// Unified interface implemented by [`Segment`](crate::segment::Segment) and
/// [`LocalSegment`](crate::segment::LocalSegment).
///
/// # Order of writes in a file
///
/// The system writes the pages of a mapped file in any order. After a loss of power, each page
/// that was not flushed is found in its old or in its new state. The segment survives that, but an
/// object is only as safe as the order in which it was made reachable:
///
/// - **To add an object:** write it, then call `flush_header_and_range` for its range. Only when
///   that has returned, write the reference that makes it reachable, and flush that with
///   `flush_range`. If the reference can reach the disk before the header, the segment can come back
///   without the object: it then lies behind the end of the segment, and the next allocation
///   overwrites it.
/// - **To free an object:** remove the last reference to it and flush that. Only then free it. A
///   freed range is written to at once, by the free list or by its next owner.
///
/// On macOS, a flush ends in the cache of the drive, and a loss of power can keep a later write
/// and lose an earlier one. To keep the order there, follow each flush with
/// `std::fs::File::sync_all` on the same file.
pub trait AnySegment: sealed::Sealed {
  /// The path handle type of the allocator.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  type Path;

  /// Returns the number of caller-reserved prefix bytes at the start of the segment.
  fn reserved_bytes(&self) -> usize;

  /// Returns the caller-reserved prefix bytes `[0..reserved_bytes)`.
  fn reserved_slice(&self) -> &[u8];

  /// Returns the caller-reserved prefix bytes `[0..reserved_bytes)` mutably.
  ///
  /// # Safety
  /// The caller must ensure there are no concurrent accesses to the reserved slice.
  ///
  /// # Panics
  /// Panics if the segment is read-only and `reserved_bytes() > 0`.
  #[allow(clippy::mut_from_ref)]
  unsafe fn reserved_slice_mut(&self) -> &mut [u8];

  /// Allocates a slot for `T` directly inside segment storage.
  ///
  /// # Safety
  /// - If `T` needs drop and callers invoke [`Buffer::detach`], the caller must drop `T` before
  ///   the segment drops.
  /// - For file-backed segments, `T` must be byte-recoverable across process restarts.
  unsafe fn alloc<T>(&self) -> Result<RefMut<'_, T, Self>, Error>;

  /// Allocates a byte slice aligned for `T` with room for `size_of::<T>() + size` bytes.
  fn alloc_aligned_bytes<T>(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error>;

  /// Allocates an owned byte slice aligned for `T` with room for `size_of::<T>() + size` bytes.
  fn alloc_aligned_bytes_owned<T>(&self, size: u32) -> Result<BytesMut<Self>, Error> {
    self
      .alloc_aligned_bytes::<T>(size)
      .map(|mut b| b.to_owned())
  }

  /// Allocates a byte buffer of `size` bytes (zeroed only when [`AnySegment::zeroed`] is `true`).
  fn alloc_bytes(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error>;

  /// Allocates an owned byte buffer of `size` bytes.
  fn alloc_bytes_owned(&self, size: u32) -> Result<BytesMut<Self>, Error> {
    self.alloc_bytes(size).map(|mut b| b.to_owned())
  }

  /// Allocates a zero-initialized [`BytesRefMut`] of `size` bytes with `len() == size`.
  #[inline]
  fn alloc_bytes_zeroed(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error> {
    match self.alloc_aligned_raw(size, 1, false, true)? {
      None => Ok(BytesRefMut::null(self)),
      Some(allocated) => {
        // SAFETY: `alloc_aligned_raw(..., zero_payload = true)` initialized `ptr_size` bytes.
        Ok(unsafe {
          BytesRefMut::from_target_with_len(
            ReservationTarget::arena_only(self),
            allocated,
            allocated.ptr_size as usize,
            self.freelist_mode() == Freelist::Discard,
          )
        })
      }
    }
  }

  /// Allocates a zero-initialized [`BytesMut`] of `size` bytes with `len() == size`.
  #[inline]
  fn alloc_bytes_zeroed_owned(&self, size: u32) -> Result<BytesMut<Self>, Error> {
    self.alloc_bytes_zeroed(size).map(|mut b| b.to_owned())
  }

  /// Reserves `size` uninitialized bytes as a [`VacantBuffer`] without eager zero-filling.
  #[inline(always)]
  fn alloc_uninit(&self, size: u32) -> Result<VacantBuffer<'_, Self>, Error> {
    self.alloc_uninit_aligned(size, 1)
  }

  /// Reserves `size` uninitialized bytes as an owned [`VacantBufferOwned`] without eager zero-filling.
  #[inline]
  fn alloc_uninit_owned(&self, size: u32) -> Result<VacantBufferOwned<Self>, Error> {
    self.alloc_uninit_aligned_owned(size, 1)
  }

  /// Reserves `size` uninitialized bytes aligned to power-of-two `align` without eager zero-filling.
  #[inline(always)]
  fn alloc_uninit_aligned(&self, size: u32, align: u32) -> Result<VacantBuffer<'_, Self>, Error> {
    let meta = self
      .alloc_aligned_raw(size, align, false, false)?
      .unwrap_or_else(|| Meta::null(self.raw_ptr()));
    Ok(VacantBuffer::new(ReservationTarget::arena_only(self), meta))
  }

  /// Reserves `size` uninitialized bytes aligned to power-of-two `align` as an owned
  /// [`VacantBufferOwned`] without eager zero-filling.
  #[inline]
  fn alloc_uninit_aligned_owned(
    &self,
    size: u32,
    align: u32,
  ) -> Result<VacantBufferOwned<Self>, Error> {
    let meta = self
      .alloc_aligned_raw(size, align, false, false)?
      .unwrap_or_else(|| Meta::null(self.raw_ptr()));
    Ok(VacantBufferOwned::new(self.clone(), meta))
  }

  /// Reserves one contiguous multi-part allocation described by `layout` without eager zero-filling.
  #[inline(always)]
  fn alloc_contiguous(
    &self,
    layout: &ContiguousLayout,
  ) -> Result<ContiguousReservation<'_, Self>, Error> {
    let meta = self
      .alloc_aligned_raw(layout.total_size(), layout.max_align(), false, false)?
      .unwrap_or_else(|| Meta::null(self.raw_ptr()));
    Ok(ContiguousReservation::new(
      ReservationTarget::arena_only(self),
      meta,
      *layout,
    ))
  }

  /// Creates a borrowed [`SubBump`] carving checked `u32` chunks of `chunk_size` bytes from `self`.
  #[inline]
  fn sub_bump(&self, chunk_size: NonZeroU32) -> Result<SubBump<'_, Self>, Error> {
    SubBump::new(self, chunk_size)
  }

  /// Creates a clone-backed [`SubBumpOwned`] carving checked `u32` chunks of `chunk_size` bytes.
  #[inline]
  fn sub_bump_owned(&self, chunk_size: NonZeroU32) -> Result<SubBumpOwned<Self>, Error> {
    SubBumpOwned::new(self.clone(), chunk_size)
  }

  /// Returns a safe [`ReadOnlyView`] when `self.read_only()` is `true`, else [`Error::NotReadOnly`].
  #[inline]
  fn as_read_only(&self) -> Result<ReadOnlyView<'_, Self>, Error> {
    ReadOnlyView::new(self)
  }

  /// Returns a consistent point-in-time [`SegmentStats`] snapshot.
  fn stats(&self) -> SegmentStats;

  /// Allocates a `T` directly in segment storage, returning an [`Owned`] guard.
  ///
  /// # Safety
  /// See [`AnySegment::alloc`].
  ///
  /// ## Example
  ///
  /// ```rust
  /// use rarena_allocator::segment::{Segment, SegmentOptions, AnySegment};
  ///
  /// let arena = SegmentOptions::new().with_capacity(100).alloc::<Segment>().unwrap();
  ///
  /// unsafe {
  ///   let mut data = arena.alloc_owned::<u64>().unwrap();
  ///   data.write(10);
  ///   assert_eq!(*data.as_ref(), 10);
  /// }
  /// ```
  unsafe fn alloc_owned<T>(&self) -> Result<Owned<T, Self>, Error> {
    // SAFETY: Caller upholds `AnySegment::alloc` invariants.
    unsafe { self.alloc::<T>().map(|mut r| r.to_owned()) }
  }

  /// Returns the current high-water bump offset in bytes.
  fn allocated(&self) -> usize;

  /// Returns the allocated prefix `[0..allocated)` as a shared byte slice.
  ///
  /// # Safety
  /// - Every byte in `[0..allocated)` must be initialized.
  /// - No concurrent unsynchronized writes may overlap `[0..allocated)`.
  #[inline]
  unsafe fn allocated_memory(&self) -> &[u8] {
    let allocated = self.allocated();
    // SAFETY: Caller guarantees initialized bytes and absence of concurrent writes over `[0..allocated)`.
    unsafe { core::slice::from_raw_parts(self.raw_ptr(), allocated) }
  }

  /// Returns the raw mutable base pointer of the segment backing.
  fn raw_mut_ptr(&self) -> *mut u8;

  /// Returns the raw const base pointer of the segment backing.
  fn raw_ptr(&self) -> *const u8;

  /// Returns the total capacity of the segment in bytes.
  #[inline]
  fn capacity(&self) -> usize {
    self.as_ref().cap() as usize
  }

  /// Resets the segment back to its initial empty state, invalidating all outstanding reservations
  /// and parked sub-bumps.
  ///
  /// # Safety
  /// - No live pointers, guards, or concurrent operations may access the segment during or after `clear`.
  unsafe fn clear(&self) -> Result<(), Error>;

  /// Returns the byte offset where allocatable data starts.
  #[inline]
  fn data_offset(&self) -> usize {
    self.as_ref().data_offset()
  }

  /// Returns the allocated data section `[data_offset..allocated)` as a shared byte slice.
  ///
  /// # Safety
  /// - Every byte in `[data_offset..allocated)` must be initialized.
  /// - No concurrent unsynchronized writes may overlap `[data_offset..allocated)`.
  #[inline]
  unsafe fn data(&self) -> &[u8] {
    let offset = self.data_offset();
    let allocated = self.allocated();
    let len = allocated.saturating_sub(offset);
    if len == 0 {
      return &[];
    }
    // SAFETY: Caller guarantees initialized bytes and absence of concurrent writes over `[offset..allocated)`.
    unsafe { core::slice::from_raw_parts(self.raw_ptr().add(offset), len) }
  }

  /// Gives `[offset..offset + size)` back to the segment.
  ///
  /// Returns `true` if the bytes were reclaimed, or counted as [`discarded`](Self::discarded)
  /// because they are too few for the free list. Do not count them again. Returns `false`, and
  /// does nothing, when `self.read_only()` or `size == 0`.
  ///
  /// The bytes are overwritten at once. In a file, the last reference to them must have been
  /// removed and flushed before: see [the order of writes](AnySegment#order-of-writes-in-a-file).
  ///
  /// # Safety
  /// - `[offset..offset + size)` must be an exclusively owned live allocation not deallocated twice.
  /// - `offset >= self.data_offset()` and `offset + size <= self.allocated()`.
  unsafe fn dealloc(&self, offset: u32, size: u32) -> bool;

  /// Discards all nodes currently linked in the freelist, returning total discarded bytes.
  fn discard_freelist(&self) -> Result<u32, Error>;

  /// Returns the cumulative saturating count of discarded bytes.
  fn discarded(&self) -> u32;

  /// Flushes the memory-mapped file to disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush(&self) -> std::io::Result<()> {
    self.as_ref().flush()
  }

  /// Writes the whole segment to its file, waits until the file has it, and lets go of this handle.
  ///
  /// Dropping the last handle writes the file as well, but an error of that is lost. `close`
  /// reports it.
  ///
  /// Other handles go on: clones, owned buffers and owned sub-bumps. The file then has what the
  /// segment held when `close` was called. What is written later has to be flushed again.
  ///
  /// There is nothing to write for a segment that no file keeps, and `close` returns `Ok`: one on the
  /// heap, in a slice or in an anonymous memory map, a read-only or a copy-on-write one, and one that
  /// removes its file ([`remove_on_drop`](Self::remove_on_drop)).
  ///
  /// # Errors
  /// Returns the error of the system. The file may lack any of the bytes that were not flushed
  /// before. This handle is gone in this case too.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn close(self) -> std::io::Result<()> {
    self.as_ref().persist()
  }

  /// Asynchronously flushes the memory-mapped file to disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush_async(&self) -> std::io::Result<()> {
    self.as_ref().flush_async()
  }

  /// Flushes outstanding modifications in `[offset..offset + len)` to disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    self.as_ref().flush_range(offset, len)
  }

  /// Asynchronously flushes outstanding modifications in `[offset..offset + len)` to disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush_async_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    self.as_ref().flush_async_range(offset, len)
  }

  /// Flushes the segment metadata prefix `[reserved..data_offset)` to disk.
  ///
  /// See [the order of writes](AnySegment#order-of-writes-in-a-file).
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush_header(&self) -> std::io::Result<()> {
    self.flush_header_and_range(0, 0)
  }

  /// Asynchronously flushes the segment metadata prefix `[reserved..data_offset)` to disk.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush_async_header(&self) -> std::io::Result<()> {
    self.flush_async_header_and_range(0, 0)
  }

  /// Flushes both the segment metadata prefix `[reserved..data_offset)` and `[offset..offset + len)`.
  ///
  /// The two can reach the disk in any order. This is the step between writing an object and
  /// writing the reference to it, not a way to flush that reference: see
  /// [the order of writes](AnySegment#order-of-writes-in-a-file).
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush_header_and_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    self.as_ref().flush_header_and_range(offset, len)
  }

  /// Asynchronously flushes both `[reserved..data_offset)` and `[offset..offset + len)`.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn flush_async_header_and_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    self.as_ref().flush_async_header_and_range(offset, len)
  }

  /// Returns a const pointer at `offset`.
  ///
  /// # Safety
  /// `offset` must be `<= self.capacity()`.
  #[inline]
  unsafe fn get_pointer(&self, offset: usize) -> *const u8 {
    if offset == 0 {
      return self.raw_ptr();
    }
    // SAFETY: Caller guarantees `offset <= self.capacity()`.
    unsafe { self.raw_ptr().add(offset) }
  }

  /// Returns a mutable pointer at `offset`.
  ///
  /// # Safety
  /// `offset` must be `<= self.capacity()`.
  ///
  /// # Panics
  /// Panics if the segment is read-only.
  #[inline]
  unsafe fn get_pointer_mut(&self, offset: usize) -> *mut u8 {
    assert!(!self.read_only(), "ARENA is read-only");
    if offset == 0 {
      return self.raw_mut_ptr();
    }
    // SAFETY: Caller guarantees `offset <= self.capacity()`.
    unsafe { self.raw_mut_ptr().add(offset) }
  }

  /// Returns a const pointer to the first address aligned for `T` at or after `offset`.
  ///
  /// # Safety
  /// A nonzero `offset` must cover both alignment padding and `size_of::<T>()` bytes within capacity.
  ///
  /// # Panics
  /// Panics if the aligned offset overflows `u32`, exceeds capacity, or exceeds the effective
  /// on-disk page alignment cap.
  #[inline]
  unsafe fn get_aligned_pointer<T>(&self, offset: usize) -> *const T {
    if offset == 0 {
      return core::ptr::null();
    }
    assert!(
      !self.is_ondisk() || core::mem::align_of::<T>() <= self.effective_page_align_cap(),
      "alignment exceeds file-backed page alignment"
    );

    let base = self.raw_ptr();
    let aligned = aligned_pointer_offset::<T>(base, offset, self.capacity());
    // SAFETY: `aligned + size_of::<T>() <= capacity` verified above.
    unsafe { base.add(aligned).cast() }
  }

  /// Returns a mutable pointer to the first address aligned for `T` at or after `offset`.
  ///
  /// # Safety
  /// A nonzero `offset` must cover both alignment padding and `size_of::<T>()` bytes within capacity.
  ///
  /// # Panics
  /// Panics if the segment is read-only, the aligned range overflows or exceeds capacity, or
  /// `align_of::<T>()` exceeds the effective on-disk page alignment cap.
  unsafe fn get_aligned_pointer_mut<T>(&self, offset: usize) -> core::ptr::NonNull<T> {
    assert!(!self.read_only(), "ARENA is read-only");
    if offset == 0 {
      return NonNull::dangling();
    }
    assert!(
      !self.is_ondisk() || core::mem::align_of::<T>() <= self.effective_page_align_cap(),
      "alignment exceeds file-backed page alignment"
    );

    let base = self.raw_mut_ptr();
    let aligned = aligned_pointer_offset::<T>(base, offset, self.capacity());
    // SAFETY: `aligned + size_of::<T>() <= capacity` within non-null arena storage.
    unsafe { NonNull::new_unchecked(base.add(aligned).cast()) }
  }

  /// Returns a shared byte slice over `[offset..offset + size)`.
  ///
  /// # Safety
  /// `offset..offset + size` must be within segment bounds, initialized, and free of concurrent writes.
  unsafe fn get_bytes(&self, offset: usize, size: usize) -> &[u8] {
    if size == 0 {
      return &[];
    }
    // SAFETY: Caller guarantees bounds, initialization, and race-free shared reads.
    unsafe {
      let ptr = self.get_pointer(offset);
      core::slice::from_raw_parts(ptr, size)
    }
  }

  /// Reads a `u8` at `offset`.
  ///
  /// # Safety
  /// Byte `offset` must be initialized and free of concurrent unsynchronized writes.
  unsafe fn get_u8(&self, offset: usize) -> Result<u8, Error> {
    let allocated = self.allocated();
    if offset >= allocated {
      return Err(Error::OutOfBounds { offset, allocated });
    }
    // SAFETY: `offset < allocated`, and caller guarantees initialization and synchronization.
    Ok(unsafe { *self.raw_ptr().add(offset) })
  }

  /// Reads an `i8` at `offset`.
  ///
  /// # Safety
  /// Byte `offset` must be initialized and free of concurrent unsynchronized writes.
  unsafe fn get_i8(&self, offset: usize) -> Result<i8, Error> {
    // SAFETY: Forwarded with identical preconditions.
    unsafe { self.get_u8(offset).map(|b| b as i8) }
  }

  /// Reads a `u8` at `offset` without bounds checking.
  ///
  /// # Safety
  /// `offset < allocated`, initialized, and free of concurrent unsynchronized writes.
  unsafe fn get_u8_unchecked(&self, offset: usize) -> u8 {
    // SAFETY: Caller guarantees bounds, initialization, and synchronization.
    unsafe { *self.raw_ptr().add(offset) }
  }

  /// Reads an `i8` at `offset` without bounds checking.
  ///
  /// # Safety
  /// `offset < allocated`, initialized, and free of concurrent unsynchronized writes.
  unsafe fn get_i8_unchecked(&self, offset: usize) -> i8 {
    // SAFETY: Caller guarantees bounds, initialization, and synchronization.
    unsafe { *self.raw_ptr().add(offset) as i8 }
  }

  define_bytes_utils!(
    u16:"be",
    u16:"le",
    u16:"ne",
    u32:"be",
    u32:"le",
    u32:"ne",
    u64:"be",
    u64:"le",
    u64:"ne",
    u128:"be",
    u128:"le",
    u128:"ne",
    i16:"be",
    i16:"le",
    i16:"ne",
    i32:"be",
    i32:"le",
    i32:"ne",
    i64:"be",
    i64:"le",
    i64:"ne",
    i128:"be",
    i128:"le",
    i128:"ne",
  );

  define_leb128_utils!(
    i16:3,
    i32:5,
    i64:10,
    i128:19,
    u16:3,
    u32:5,
    u64:10,
    u128:19,
  );

  /// Returns a mutable byte slice over `[offset..offset + size)`.
  ///
  /// # Safety
  /// `offset..offset + size` must be within bounds, initialized, and exclusively owned.
  ///
  /// # Panics
  /// Panics if the segment is read-only and `size > 0`.
  #[allow(clippy::mut_from_ref)]
  unsafe fn get_bytes_mut(&self, offset: usize, size: usize) -> &mut [u8] {
    if size == 0 {
      return &mut [];
    }
    // SAFETY: Caller guarantees bounds, initialization, and exclusive mutable access.
    unsafe {
      let ptr = self.get_pointer_mut(offset);
      core::slice::from_raw_parts_mut(ptr, size)
    }
  }

  /// Adds `size` to the saturating discarded byte counter.
  fn increase_discarded(&self, size: u32);

  /// Returns `true` if backed by an OS memory mapping.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn is_map(&self) -> bool {
    self.as_ref().flag.contains(MemoryFlags::MMAP)
  }

  /// Returns `true` if backed by an on-disk file.
  #[inline]
  fn is_ondisk(&self) -> bool {
    self.as_ref().flag.contains(MemoryFlags::ON_DISK)
  }

  /// Returns `true` if backed strictly by in-memory storage (heap, slice or anonymous mmap).
  #[inline]
  fn is_inmemory(&self) -> bool {
    !self.is_ondisk()
  }

  /// Returns `true` if backed by an anonymous OS memory mapping.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn is_map_anon(&self) -> bool {
    self.is_map() && !self.is_ondisk()
  }

  /// Returns the pages that the segment got of those that
  /// [`SegmentOptions::with_huge_pages`] asks for.
  ///
  /// - An explicit policy: the segment consists of such pages.
  /// - [`HugePagePolicy::Transparent`]: the system gives the segment huge pages wherever it has one.
  ///   How many there are changes with time, and Linux shows it as `AnonHugePages` in
  ///   `/proc/self/smaps`.
  /// - [`HugePagePolicy::None`]: regular pages, or those of the file system or the heap. That is also
  ///   the answer if the system has refused huge pages, if it does not let the process read its
  ///   setting (in `/sys`), or if the segment is smaller than one.
  ///
  /// For transparent pages this reads the setting of the system, so do not call it often.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn huge_pages(&self) -> HugePagePolicy {
    self.as_ref().huge_pages()
  }

  /// Returns `true` if backed by a file memory mapping.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn is_map_file(&self) -> bool {
    self.is_map() && self.is_ondisk()
  }

  /// Acquires an exclusive advisory lock on the backing file.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn lock_exclusive(&self) -> std::io::Result<()> {
    self.as_ref().lock_exclusive()
  }

  /// Acquires a shared advisory lock on the backing file.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn lock_shared(&self) -> std::io::Result<()> {
    self.as_ref().lock_shared()
  }

  /// Returns the application-defined magic version.
  fn magic_version(&self) -> u16;

  /// Returns the entire segment backing `[0..capacity)` as a shared byte slice.
  ///
  /// # Safety
  /// - Every byte in `[0..capacity)` must be initialized.
  /// - No concurrent unsynchronized writes may overlap `[0..capacity)`.
  #[inline]
  unsafe fn memory(&self) -> &[u8] {
    // SAFETY: Caller guarantees initialization and absence of concurrent writes over `[0..capacity)`.
    unsafe { core::slice::from_raw_parts(self.raw_ptr(), self.capacity()) }
  }

  /// Computes a checksum over `[reserved_bytes..allocated)`.
  ///
  /// # Panics
  /// Panics if `reserved_bytes() > allocated()` or `allocated() > capacity()`.
  ///
  /// # Safety
  /// - All bytes in `reserved_bytes()..allocated()` must be initialized and valid for shared reads.
  /// - No concurrent writes may occur while `checksum` executes, and `cks` must not reentrantly
  ///   mutate or remap this segment.
  unsafe fn checksum<S: BuildHasher>(&self, cks: &S) -> u64 {
    let reserved = self.reserved_bytes();
    let allocated = self.allocated();
    let capacity = self.capacity();
    assert!(
      reserved <= allocated && allocated <= capacity,
      "arena checksum range [{reserved}..{allocated}] out of bounds (capacity={capacity})"
    );

    let total_len = allocated - reserved;
    let data = if total_len == 0 {
      &[]
    } else {
      // SAFETY: Bounds checked above and caller guarantees initialized, race-free bytes.
      unsafe { core::slice::from_raw_parts(self.raw_ptr().add(reserved), total_len) }
    };

    let page_size = self.page_size();
    let full_pages = total_len / page_size;
    let remaining_bytes = total_len % page_size;

    let mut hasher = cks.build_hasher();

    for page_id in 0..full_pages {
      let start = page_id * page_size;
      let end = start + page_size;
      hasher.write(&data[start..end]);
    }

    if remaining_bytes > 0 {
      let start = full_pages * page_size;
      hasher.write(&data[start..total_len]);
    }

    hasher.finish()
  }

  /// Returns the configured minimum segment size threshold.
  fn minimum_segment_size(&self) -> u32;

  /// Sets the minimum segment size threshold.
  fn set_minimum_segment_size(&self, size: u32);

  /// Returns `true` if the segment uses the unified inline-header layout.
  #[inline]
  fn unify(&self) -> bool {
    self.as_ref().unify()
  }

  /// Returns the backing file path when backed by a file memory mapping.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn path(&self) -> Option<&Self::Path>;

  /// Locks the pages of `[offset..offset + len)` in RAM, so that the system does not swap them out.
  ///
  /// The lock ends when the segment is given another capacity. [`SegmentOptions::with_mlock`] locks the whole
  /// segment for good.
  ///
  /// # Errors
  /// - `ErrorKind::Unsupported` on Windows, and for a segment on the heap or in a slice.
  /// - `ErrorKind::InvalidInput` for a range that is out of bounds.
  /// - `ErrorKind::QuotaExceeded` if the system does not let the process lock that much memory. The
  ///   text of the error names the limit.
  ///
  /// # Safety
  /// Caller owns the mapped memory region.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  unsafe fn mlock(&self, offset: usize, len: usize) -> std::io::Result<()> {
    // SAFETY: Caller guarantees ownership of the mapped region.
    unsafe { self.as_ref().mlock(offset, len) }
  }

  /// Unlocks the pages of `[offset..offset + len)` that [`mlock`](Self::mlock) locked.
  ///
  /// # Errors
  /// As for [`mlock`](Self::mlock).
  ///
  /// # Safety
  /// Caller owns the mapped memory region.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  unsafe fn munlock(&self, offset: usize, len: usize) -> std::io::Result<()> {
    // SAFETY: Caller guarantees ownership of the mapped region.
    unsafe { self.as_ref().munlock(offset, len) }
  }

  /// Returns the byte offset of `ptr` relative to the start of this segment.
  ///
  /// # Safety
  /// `ptr` must point within (or one byte past) this segment's backing allocation.
  unsafe fn offset(&self, ptr: *const u8) -> usize;

  /// Returns the non-zero byte offset of `ptr`, or `None` if `offset == 0`.
  ///
  /// # Safety
  /// `ptr` must point within (or one byte past) this segment's backing allocation.
  #[inline]
  unsafe fn non_zero_offset(&self, ptr: *const u8) -> Option<core::num::NonZeroUsize> {
    // SAFETY: Forwarded with identical preconditions.
    unsafe { core::num::NonZeroUsize::new(self.offset(ptr)) }
  }

  /// Returns the host OS page size (`4096` in `no_std` / `wasm` builds).
  fn page_size(&self) -> usize;

  /// Returns `true` if the segment is read-only.
  #[inline]
  fn read_only(&self) -> bool {
    self.as_ref().read_only()
  }

  /// Returns whether eager zero-initialization is enabled.
  #[inline]
  fn zeroed(&self) -> bool {
    self.as_ref().zeroed()
  }

  /// Returns the current reference count across clones of this segment.
  fn refs(&self) -> usize;

  /// Returns the remaining unallocated bump capacity (`capacity - allocated`).
  fn remaining(&self) -> usize;

  /// Configures whether the backing file is removed when the last handle drops.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  fn remove_on_drop(&self, remove_on_drop: bool) {
    self.as_ref().set_remove_on_drop(remove_on_drop);
  }

  /// Moves the bump cursor to `pos`, pruning reclaimed freelist nodes on backward rewind and
  /// invalidating parked sub-bumps.
  ///
  /// # Safety
  /// - No live pointers or concurrent operations may access reclaimed bytes or mutate the segment
  ///   concurrently during `rewind`.
  unsafe fn rewind(&self, pos: Position);

  /// Attempts to acquire an exclusive advisory lock on the backing file without blocking.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn try_lock_exclusive(&self) -> std::io::Result<bool> {
    self.as_ref().try_lock_exclusive()
  }

  /// Attempts to acquire a shared advisory lock on the backing file without blocking.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn try_lock_shared(&self) -> std::io::Result<bool> {
    self.as_ref().try_lock_shared()
  }

  /// Releases any advisory lock held on the backing file.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn unlock(&self) -> std::io::Result<()> {
    self.as_ref().unlock()
  }

  /// Returns the on-disk / unified format version (`0` for v0, `1` for v1).
  fn version(&self) -> u16;
}

/// A segment that lives no longer than `'a`, so that its memory can be a slice borrowed for `'a`.
///
/// [`SegmentOptions::in_slice`] makes such segments, and relies on this. The trait is sealed, as [`AnySegment`]
/// is: a segment implements it for the lifetime in its own type, and for no other.
pub trait Borrows<'a>: AnySegment {}
