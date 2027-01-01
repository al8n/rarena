use core::{mem::MaybeUninit, num::NonZeroUsize, ptr, slice};

use super::{AnySegment, InsufficientData, InsufficientSpace, Meta, sub_bump::SubBumpState};

/// Committed byte span returned by [`VacantBuffer::commit`], [`VacantBuffer::commit_and_trim`],
/// [`VacantBuffer::commit_full`], and their owned counterparts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
pub struct PublishedSpan {
  /// Accessible aligned byte offset (`ptr_offset`) where initialized data begins.
  pub(crate) offset: u32,
  /// Strictly initialized byte length (`0..=capacity`).
  pub(crate) len: u32,
  /// Backing allocation start offset (pass to [`AnySegment::dealloc`]).
  pub(crate) memory_offset: u32,
  /// Exact owned backing byte length after any reclaimed trim (pass to [`AnySegment::dealloc`]).
  pub(crate) memory_size: u32,
}

impl PublishedSpan {
  /// Returns `true` if the published span contains zero initialized bytes.
  #[inline]
  pub const fn is_empty(&self) -> bool {
    self.len == 0
  }
}

pub(crate) struct ReservationTarget<'a, A: AnySegment> {
  arena: &'a A,
  state: Option<&'a mut SubBumpState>,
}

impl<'a, A: AnySegment> ReservationTarget<'a, A> {
  #[inline(always)]
  pub(crate) fn arena_only(arena: &'a A) -> Self {
    Self { arena, state: None }
  }

  #[inline(always)]
  pub(crate) fn sub_bump(arena: &'a A, state: &'a mut SubBumpState) -> Self {
    Self {
      arena,
      state: Some(state),
    }
  }

  #[inline(always)]
  pub(crate) fn arena(&self) -> &'a A {
    self.arena
  }

  /// Attempts non-shrinking tail reclaim of `[used_end .. used_end + tail_rem)`.
  #[inline]
  pub(crate) fn try_reclaim_tail(&mut self, used_end: u32, tail_rem: u32) -> bool {
    if tail_rem == 0 {
      return false;
    }
    let Some(memory_end) = used_end.checked_add(tail_rem) else {
      return false;
    };
    if let Some(state) = &mut self.state
      && state.chunk_gen == self.arena.generation()
      && state.cursor == memory_end
    {
      state.cursor = used_end;
      return true;
    }
    self.arena.try_reclaim_tail(used_end, tail_rem)
  }

  /// Returns an uncommitted reservation back to the owning `SubBump` or parent segment.
  #[inline]
  pub(crate) fn abort_release(&mut self, memory_offset: u32, memory_size: u32) {
    if memory_size == 0 {
      return;
    }
    if let Some(state) = &mut self.state
      && state.chunk_gen == self.arena.generation()
      && memory_offset
        .checked_add(memory_size)
        .is_some_and(|end| end == state.cursor)
    {
      state.cursor = memory_offset;
      return;
    }
    // SAFETY: `memory_offset..memory_offset + memory_size` was exclusively owned by this guard.
    unsafe {
      let _ = self.arena.dealloc(memory_offset, memory_size);
    }
  }
}

macro_rules! vacant_put_endian {
  ($name:ident::$converter:ident($ty:ident, $endian:literal)) => {
    #[doc = "Appends a `"]
    #[doc = stringify!($ty)]
    #[doc = "` in "]
    #[doc = $endian]
    #[doc = " byte order into the spare capacity."]
    #[inline]
    pub fn $name(&mut self, value: $ty) -> Result<(), InsufficientSpace> {
      self.put_slice(&value.$converter())
    }
  };
}

macro_rules! vacant_put_varint {
  ($name:ident($ty:ident)) => {
    paste::paste! {
      #[doc = "Appends a `"]
      #[doc = stringify!($ty)]
      #[doc = "` encoded as LEB128 into the spare capacity."]
      #[inline]
      pub fn $name(&mut self, value: $ty) -> Result<NonZeroUsize, InsufficientSpace> {
        let mut tmp = [0u8; 19];
        let available = self.remaining() as usize;
        let max_len = available.min(tmp.len());
        let n = varing::[<encode_ $ty _varint_to>](value, &mut tmp[..max_len]).map_err(|_| {
          InsufficientSpace::new(varing::[<encoded_ $ty _varint_len>](value), available)
        })?;
        self
          .put_slice(&tmp[..n.get()])
          .expect("varint length validated against remaining capacity");
        Ok(n)
      }
    }
  };
}

macro_rules! impl_vacant_writers {
  () => {
    /// Appends `value` to the initialized prefix.
    #[inline]
    pub fn put_u8(&mut self, value: u8) -> Result<(), InsufficientSpace> {
      self.put_slice(&[value])
    }

    /// Appends `value` to the initialized prefix.
    #[inline]
    pub fn put_i8(&mut self, value: i8) -> Result<(), InsufficientSpace> {
      self.put_u8(value as u8)
    }

    vacant_put_endian!(put_u16_le::to_le_bytes(u16, "little-endian"));
    vacant_put_endian!(put_u16_be::to_be_bytes(u16, "big-endian"));
    vacant_put_endian!(put_u16_ne::to_ne_bytes(u16, "native-endian"));
    vacant_put_endian!(put_u32_le::to_le_bytes(u32, "little-endian"));
    vacant_put_endian!(put_u32_be::to_be_bytes(u32, "big-endian"));
    vacant_put_endian!(put_u32_ne::to_ne_bytes(u32, "native-endian"));
    vacant_put_endian!(put_u64_le::to_le_bytes(u64, "little-endian"));
    vacant_put_endian!(put_u64_be::to_be_bytes(u64, "big-endian"));
    vacant_put_endian!(put_u64_ne::to_ne_bytes(u64, "native-endian"));
    vacant_put_endian!(put_u128_le::to_le_bytes(u128, "little-endian"));
    vacant_put_endian!(put_u128_be::to_be_bytes(u128, "big-endian"));
    vacant_put_endian!(put_u128_ne::to_ne_bytes(u128, "native-endian"));
    vacant_put_endian!(put_usize_le::to_le_bytes(usize, "little-endian"));
    vacant_put_endian!(put_usize_be::to_be_bytes(usize, "big-endian"));
    vacant_put_endian!(put_usize_ne::to_ne_bytes(usize, "native-endian"));
    vacant_put_endian!(put_i16_le::to_le_bytes(i16, "little-endian"));
    vacant_put_endian!(put_i16_be::to_be_bytes(i16, "big-endian"));
    vacant_put_endian!(put_i16_ne::to_ne_bytes(i16, "native-endian"));
    vacant_put_endian!(put_i32_le::to_le_bytes(i32, "little-endian"));
    vacant_put_endian!(put_i32_be::to_be_bytes(i32, "big-endian"));
    vacant_put_endian!(put_i32_ne::to_ne_bytes(i32, "native-endian"));
    vacant_put_endian!(put_i64_le::to_le_bytes(i64, "little-endian"));
    vacant_put_endian!(put_i64_be::to_be_bytes(i64, "big-endian"));
    vacant_put_endian!(put_i64_ne::to_ne_bytes(i64, "native-endian"));
    vacant_put_endian!(put_i128_le::to_le_bytes(i128, "little-endian"));
    vacant_put_endian!(put_i128_be::to_be_bytes(i128, "big-endian"));
    vacant_put_endian!(put_i128_ne::to_ne_bytes(i128, "native-endian"));
    vacant_put_endian!(put_isize_le::to_le_bytes(isize, "little-endian"));
    vacant_put_endian!(put_isize_be::to_be_bytes(isize, "big-endian"));
    vacant_put_endian!(put_isize_ne::to_ne_bytes(isize, "native-endian"));

    vacant_put_varint!(put_u16_varint(u16));
    vacant_put_varint!(put_u32_varint(u32));
    vacant_put_varint!(put_u64_varint(u64));
    vacant_put_varint!(put_u128_varint(u128));
    vacant_put_varint!(put_i16_varint(i16));
    vacant_put_varint!(put_i32_varint(i32));
    vacant_put_varint!(put_i64_varint(i64));
    vacant_put_varint!(put_i128_varint(i128));
  };
}

/// Borrowed cursor over one part's `&mut [MaybeUninit<u8>]` inside a
/// [`ContiguousReservation`](super::ContiguousReservation).
pub struct VacantSlice<'a> {
  buf: &'a mut [MaybeUninit<u8>],
  len: usize,
}

impl core::fmt::Debug for VacantSlice<'_> {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("VacantSlice")
      .field("len", &self.len)
      .field("capacity", &self.buf.len())
      .finish()
  }
}

impl<'a> VacantSlice<'a> {
  #[inline]
  pub(crate) fn new(buf: &'a mut [MaybeUninit<u8>]) -> Self {
    Self { buf, len: 0 }
  }

  /// Returns total capacity of this slice in bytes.
  #[inline]
  pub const fn capacity(&self) -> usize {
    self.buf.len()
  }

  /// Returns the number of initialized bytes written so far.
  #[inline]
  pub const fn len(&self) -> usize {
    self.len
  }

  /// Returns `true` if no bytes have been initialized yet.
  #[inline]
  pub const fn is_empty(&self) -> bool {
    self.len == 0
  }

  /// Returns the remaining uninitialized capacity in bytes.
  #[inline]
  pub const fn remaining(&self) -> usize {
    self.buf.len() - self.len
  }

  /// Returns a shared slice over the strictly initialized prefix `[0..len)`.
  #[inline]
  pub fn filled(&self) -> &[u8] {
    if self.len == 0 {
      return &[];
    }
    // SAFETY: Bytes `[0..self.len)` were initialized through this cursor.
    unsafe { slice::from_raw_parts(self.buf.as_ptr().cast::<u8>(), self.len) }
  }

  /// Returns a mutable slice over the strictly initialized prefix `[0..len)`.
  #[inline]
  pub fn filled_mut(&mut self) -> &mut [u8] {
    if self.len == 0 {
      return &mut [];
    }
    // SAFETY: Bytes `[0..self.len)` were initialized through this cursor.
    unsafe { slice::from_raw_parts_mut(self.buf.as_mut_ptr().cast::<u8>(), self.len) }
  }

  /// Returns a mutable slice over the uninitialized tail `[len..capacity)`.
  #[inline]
  pub fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<u8>] {
    &mut self.buf[self.len..]
  }

  /// Advances the initialized length by `n` bytes after initializing `[len..len + n)`.
  ///
  /// # Panics
  /// Panics if `n > self.remaining()`.
  ///
  /// # Safety
  /// The caller must have initialized all `n` bytes in `self.spare_capacity_mut()[..n]`.
  #[inline]
  pub unsafe fn advance_init(&mut self, n: usize) {
    assert!(
      n <= self.remaining(),
      "advance_init({n}) exceeds remaining capacity ({})",
      self.remaining()
    );
    self.len += n;
  }

  /// Copies `src` into the spare tail and advances `len`.
  #[inline]
  pub fn put_slice(&mut self, src: &[u8]) -> Result<(), InsufficientSpace> {
    let n = src.len();
    if n == 0 {
      return Ok(());
    }
    let rem = self.remaining();
    if self
      .len
      .checked_add(n)
      .is_none_or(|end| end > self.buf.len())
    {
      return Err(InsufficientSpace::new(NonZeroUsize::new(n).unwrap(), rem));
    }
    // SAFETY: `self.len + n <= self.buf.len()`, and `src` cannot alias `&mut self`.
    unsafe {
      ptr::copy_nonoverlapping(
        src.as_ptr(),
        self.buf.as_mut_ptr().add(self.len).cast::<u8>(),
        n,
      );
    }
    self.len += n;
    Ok(())
  }

  /// Writes `n` zero bytes into the spare tail and advances `len`.
  #[inline]
  pub fn fill_zero(&mut self, n: usize) -> Result<(), InsufficientSpace> {
    if n == 0 {
      return Ok(());
    }
    let rem = self.remaining();
    if self
      .len
      .checked_add(n)
      .is_none_or(|end| end > self.buf.len())
    {
      return Err(InsufficientSpace::new(NonZeroUsize::new(n).unwrap(), rem));
    }
    // SAFETY: `self.len + n <= self.buf.len()`.
    unsafe {
      ptr::write_bytes(self.buf.as_mut_ptr().add(self.len).cast::<u8>(), 0, n);
    }
    self.len += n;
    Ok(())
  }

  impl_vacant_writers!();
}

#[cfg(feature = "std")]
impl std::io::Write for VacantSlice<'_> {
  #[inline]
  fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
    self
      .put_slice(buf)
      .map_err(|e| std::io::Error::new(std::io::ErrorKind::WriteZero, e))
      .map(|()| buf.len())
  }

  #[inline]
  fn flush(&mut self) -> std::io::Result<()> {
    Ok(())
  }
}

/// Exclusive uninitialized reservation over a contiguous segment byte range with an explicitly
/// tracked initialized prefix `[0..len)` and uninitialized spare tail `[len..capacity)`.
///
/// Dropping without calling [`commit`](Self::commit), [`commit_and_trim`](Self::commit_and_trim),
/// or [`commit_full`](Self::commit_full) aborts the reservation and returns the backing span.
#[must_use = "Uncommitted VacantBuffer is aborted and returned on drop; call commit*() to publish."]
pub struct VacantBuffer<'a, A: AnySegment> {
  target: ReservationTarget<'a, A>,
  meta: Meta,
  len: u32,
  zero_on_abort: bool,
}

impl<A: AnySegment> core::fmt::Debug for VacantBuffer<'_, A> {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("VacantBuffer")
      .field("offset", &self.meta.ptr_offset)
      .field("len", &self.len)
      .field("capacity", &self.meta.ptr_size)
      .finish()
  }
}

impl<'a, A: AnySegment> VacantBuffer<'a, A> {
  #[inline(always)]
  pub(crate) fn new(target: ReservationTarget<'a, A>, meta: Meta) -> Self {
    Self {
      target,
      meta,
      len: 0,
      zero_on_abort: false,
    }
  }

  /// Returns the accessible aligned start offset (`ptr_offset`) in the segment.
  #[inline(always)]
  pub const fn offset(&self) -> u32 {
    self.meta.ptr_offset
  }

  /// Returns the accessible byte capacity of this reservation.
  #[inline]
  pub const fn capacity(&self) -> u32 {
    self.meta.ptr_size
  }

  /// Returns the backing allocation start offset in the segment.
  #[inline]
  pub const fn memory_offset(&self) -> u32 {
    self.meta.memory_offset
  }

  /// Returns the backing allocation size in bytes.
  #[inline]
  pub const fn memory_size(&self) -> u32 {
    self.meta.memory_size
  }

  /// Returns the number of initialized bytes written so far.
  #[inline]
  pub const fn len(&self) -> u32 {
    self.len
  }

  /// Returns the remaining uninitialized capacity (`capacity() - len()`).
  #[inline]
  pub const fn remaining(&self) -> u32 {
    self.meta.ptr_size - self.len
  }

  /// Returns `true` if no bytes have been initialized yet.
  #[inline]
  pub const fn is_empty(&self) -> bool {
    self.len == 0
  }

  /// Configures whether dropping an uncommitted reservation scrubs written bytes with zeros.
  #[inline]
  pub const fn with_zero_on_abort(mut self, yes: bool) -> Self {
    self.zero_on_abort = yes;
    self
  }

  /// Returns a shared slice strictly over the initialized prefix `[0..len)`.
  #[inline]
  pub fn filled(&self) -> &[u8] {
    if self.len == 0 {
      return &[];
    }
    // SAFETY: Bytes `[ptr_offset .. ptr_offset + self.len)` are initialized and exclusively owned.
    unsafe {
      let ptr = self
        .target
        .arena()
        .raw_ptr()
        .add(self.meta.ptr_offset as usize);
      slice::from_raw_parts(ptr, self.len as usize)
    }
  }

  /// Returns a mutable slice strictly over the initialized prefix `[0..len)`.
  #[inline]
  pub fn filled_mut(&mut self) -> &mut [u8] {
    if self.len == 0 {
      return &mut [];
    }
    // SAFETY: Bytes `[ptr_offset .. ptr_offset + self.len)` are initialized and exclusively owned.
    unsafe {
      let ptr = self
        .target
        .arena()
        .raw_mut_ptr()
        .add(self.meta.ptr_offset as usize);
      slice::from_raw_parts_mut(ptr, self.len as usize)
    }
  }

  /// Returns a mutable slice over the uninitialized tail `[len..capacity)`.
  #[inline]
  pub fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<u8>] {
    let rem = self.remaining() as usize;
    if rem == 0 {
      return &mut [];
    }
    // SAFETY: Bytes `[ptr_offset + self.len .. ptr_offset + ptr_size)` are exclusively owned.
    unsafe {
      let ptr = self
        .target
        .arena()
        .raw_mut_ptr()
        .add((self.meta.ptr_offset + self.len) as usize)
        .cast::<MaybeUninit<u8>>();
      slice::from_raw_parts_mut(ptr, rem)
    }
  }

  /// Advances the initialized length by `n` bytes after initializing `[len..len + n)`.
  ///
  /// # Panics
  /// Panics if `n > self.remaining() as usize`.
  ///
  /// # Safety
  /// The caller must have initialized all `n` bytes in `self.spare_capacity_mut()[..n]`.
  #[inline]
  pub unsafe fn advance_init(&mut self, n: usize) {
    assert!(
      n <= self.remaining() as usize,
      "advance_init({n}) exceeds remaining capacity ({})",
      self.remaining()
    );
    self.len += n as u32;
  }

  /// Copies `src` into the spare tail and advances `len`.
  #[inline]
  pub fn put_slice(&mut self, src: &[u8]) -> Result<(), InsufficientSpace> {
    let n = src.len();
    if n == 0 {
      return Ok(());
    }
    let rem = self.remaining() as usize;
    if (self.len as usize)
      .checked_add(n)
      .is_none_or(|end| end > self.meta.ptr_size as usize)
    {
      return Err(InsufficientSpace::new(NonZeroUsize::new(n).unwrap(), rem));
    }
    // SAFETY: Checked `len + n <= ptr_size`, and `src` cannot alias our exclusive reservation.
    unsafe {
      let dst = self
        .target
        .arena()
        .raw_mut_ptr()
        .add((self.meta.ptr_offset + self.len) as usize);
      ptr::copy_nonoverlapping(src.as_ptr(), dst, n);
    }
    self.len += n as u32;
    Ok(())
  }

  /// Writes `n` zero bytes into the spare tail and advances `len`.
  #[inline]
  pub fn fill_zero(&mut self, n: usize) -> Result<(), InsufficientSpace> {
    if n == 0 {
      return Ok(());
    }
    let rem = self.remaining() as usize;
    if (self.len as usize)
      .checked_add(n)
      .is_none_or(|end| end > self.meta.ptr_size as usize)
    {
      return Err(InsufficientSpace::new(NonZeroUsize::new(n).unwrap(), rem));
    }
    // SAFETY: Checked `len + n <= ptr_size`.
    unsafe {
      let dst = self
        .target
        .arena()
        .raw_mut_ptr()
        .add((self.meta.ptr_offset + self.len) as usize);
      ptr::write_bytes(dst, 0, n);
    }
    self.len += n as u32;
    Ok(())
  }

  impl_vacant_writers!();

  /// Publishes the initialized prefix `[0..len)` without trimming any unused tail.
  #[inline(always)]
  pub fn commit(self) -> PublishedSpan {
    let span = PublishedSpan {
      offset: self.meta.ptr_offset,
      len: self.len,
      memory_offset: self.meta.memory_offset,
      memory_size: self.meta.memory_size,
    };
    core::mem::forget(self);
    span
  }

  /// Publishes the initialized prefix `[0..len)` and attempts non-shrinking reclaim of any
  /// trailing unused bytes.
  ///
  /// From the call on, the memory belongs to the caller and is not given back, whatever happens.
  #[inline(always)]
  pub fn commit_and_trim(self) -> PublishedSpan {
    let mut this = core::mem::ManuallyDrop::new(self);
    let used_end = this.meta.ptr_offset + this.len;
    let memory_end = this.meta.memory_offset + this.meta.memory_size;
    let tail_rem = memory_end.saturating_sub(used_end);
    let reclaimed = if tail_rem > 0 {
      this.target.try_reclaim_tail(used_end, tail_rem)
    } else {
      false
    };
    let memory_size = if reclaimed {
      used_end - this.meta.memory_offset
    } else {
      this.meta.memory_size
    };
    PublishedSpan {
      offset: this.meta.ptr_offset,
      len: this.len,
      memory_offset: this.meta.memory_offset,
      memory_size,
    }
  }

  /// Publishes the reservation only if `self.len() == self.capacity()`, otherwise returning
  /// `self` untouched alongside [`InsufficientData`].
  #[inline]
  pub fn commit_full(self) -> Result<PublishedSpan, (Self, InsufficientData)> {
    if self.len == self.meta.ptr_size {
      Ok(self.commit())
    } else {
      let required = NonZeroUsize::new(self.meta.ptr_size as usize).unwrap();
      let available = self.len as usize;
      Err((self, InsufficientData::with_required(required, available)))
    }
  }
}

impl<A: AnySegment> Drop for VacantBuffer<'_, A> {
  #[inline]
  fn drop(&mut self) {
    if self.meta.memory_size == 0 {
      return;
    }

    let arena = self.target.arena();
    if arena.zeroed() {
      // SAFETY: Exclusive uncommitted reservation inside arena bounds.
      unsafe {
        ptr::write_bytes(
          arena.raw_mut_ptr().add(self.meta.memory_offset as usize),
          0,
          self.meta.memory_size as usize,
        );
      }
    } else if self.zero_on_abort && self.len > 0 {
      // SAFETY: Exclusive uncommitted reservation `[ptr_offset .. ptr_offset + len)`.
      unsafe {
        ptr::write_bytes(
          arena.raw_mut_ptr().add(self.meta.ptr_offset as usize),
          0,
          self.len as usize,
        );
      }
    }

    self
      .target
      .abort_release(self.meta.memory_offset, self.meta.memory_size);
  }
}

#[cfg(feature = "std")]
impl<A: AnySegment> std::io::Write for VacantBuffer<'_, A> {
  #[inline]
  fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
    self
      .put_slice(buf)
      .map_err(|e| std::io::Error::new(std::io::ErrorKind::WriteZero, e))
      .map(|()| buf.len())
  }

  #[inline]
  fn flush(&mut self) -> std::io::Result<()> {
    Ok(())
  }
}

/// Owned (`Clone`-backed) variant of [`VacantBuffer`] for reservations that outlive a local borrow.
#[must_use = "Uncommitted VacantBufferOwned is aborted and returned on drop; call commit*() to publish."]
pub struct VacantBufferOwned<A: AnySegment> {
  arena: A,
  meta: Meta,
  len: u32,
  committed: bool,
  zero_on_abort: bool,
}

impl<A: AnySegment> core::fmt::Debug for VacantBufferOwned<A> {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("VacantBufferOwned")
      .field("offset", &self.meta.ptr_offset)
      .field("len", &self.len)
      .field("capacity", &self.meta.ptr_size)
      .field("committed", &self.committed)
      .finish()
  }
}

impl<A: AnySegment> VacantBufferOwned<A> {
  #[inline]
  pub(crate) fn new(arena: A, meta: Meta) -> Self {
    Self {
      arena,
      meta,
      len: 0,
      committed: false,
      zero_on_abort: false,
    }
  }

  /// Returns the accessible aligned start offset (`ptr_offset`) in the segment.
  #[inline]
  pub const fn offset(&self) -> u32 {
    self.meta.ptr_offset
  }

  /// Returns the accessible byte capacity of this reservation.
  #[inline]
  pub const fn capacity(&self) -> u32 {
    self.meta.ptr_size
  }

  /// Returns the backing allocation start offset in the segment.
  #[inline]
  pub const fn memory_offset(&self) -> u32 {
    self.meta.memory_offset
  }

  /// Returns the backing allocation size in bytes.
  #[inline]
  pub const fn memory_size(&self) -> u32 {
    self.meta.memory_size
  }

  /// Returns the number of initialized bytes written so far.
  #[inline]
  pub const fn len(&self) -> u32 {
    self.len
  }

  /// Returns the remaining uninitialized capacity (`capacity() - len()`).
  #[inline]
  pub const fn remaining(&self) -> u32 {
    self.meta.ptr_size - self.len
  }

  /// Returns `true` if no bytes have been initialized yet.
  #[inline]
  pub const fn is_empty(&self) -> bool {
    self.len == 0
  }

  /// Configures whether dropping an uncommitted reservation scrubs written bytes with zeros.
  #[inline]
  pub const fn with_zero_on_abort(mut self, yes: bool) -> Self {
    self.zero_on_abort = yes;
    self
  }

  /// Returns a shared slice strictly over the initialized prefix `[0..len)`.
  #[inline]
  pub fn filled(&self) -> &[u8] {
    if self.len == 0 {
      return &[];
    }
    // SAFETY: Bytes `[ptr_offset .. ptr_offset + self.len)` are initialized and exclusively owned.
    unsafe {
      let ptr = self.arena.raw_ptr().add(self.meta.ptr_offset as usize);
      slice::from_raw_parts(ptr, self.len as usize)
    }
  }

  /// Returns a mutable slice strictly over the initialized prefix `[0..len)`.
  #[inline]
  pub fn filled_mut(&mut self) -> &mut [u8] {
    if self.len == 0 {
      return &mut [];
    }
    // SAFETY: Bytes `[ptr_offset .. ptr_offset + self.len)` are initialized and exclusively owned.
    unsafe {
      let ptr = self.arena.raw_mut_ptr().add(self.meta.ptr_offset as usize);
      slice::from_raw_parts_mut(ptr, self.len as usize)
    }
  }

  /// Returns a mutable slice over the uninitialized tail `[len..capacity)`.
  #[inline]
  pub fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<u8>] {
    let rem = self.remaining() as usize;
    if rem == 0 {
      return &mut [];
    }
    // SAFETY: Bytes `[ptr_offset + self.len .. ptr_offset + ptr_size)` are exclusively owned.
    unsafe {
      let ptr = self
        .arena
        .raw_mut_ptr()
        .add((self.meta.ptr_offset + self.len) as usize)
        .cast::<MaybeUninit<u8>>();
      slice::from_raw_parts_mut(ptr, rem)
    }
  }

  /// Advances the initialized length by `n` bytes after initializing `[len..len + n)`.
  ///
  /// # Panics
  /// Panics if `n > self.remaining() as usize`.
  ///
  /// # Safety
  /// The caller must have initialized all `n` bytes in `self.spare_capacity_mut()[..n]`.
  #[inline]
  pub unsafe fn advance_init(&mut self, n: usize) {
    assert!(
      n <= self.remaining() as usize,
      "advance_init({n}) exceeds remaining capacity ({})",
      self.remaining()
    );
    self.len += n as u32;
  }

  /// Copies `src` into the spare tail and advances `len`.
  #[inline]
  pub fn put_slice(&mut self, src: &[u8]) -> Result<(), InsufficientSpace> {
    let n = src.len();
    if n == 0 {
      return Ok(());
    }
    let rem = self.remaining() as usize;
    if (self.len as usize)
      .checked_add(n)
      .is_none_or(|end| end > self.meta.ptr_size as usize)
    {
      return Err(InsufficientSpace::new(NonZeroUsize::new(n).unwrap(), rem));
    }
    // SAFETY: Checked `len + n <= ptr_size`, and `src` cannot alias our exclusive reservation.
    unsafe {
      let dst = self
        .arena
        .raw_mut_ptr()
        .add((self.meta.ptr_offset + self.len) as usize);
      ptr::copy_nonoverlapping(src.as_ptr(), dst, n);
    }
    self.len += n as u32;
    Ok(())
  }

  /// Writes `n` zero bytes into the spare tail and advances `len`.
  #[inline]
  pub fn fill_zero(&mut self, n: usize) -> Result<(), InsufficientSpace> {
    if n == 0 {
      return Ok(());
    }
    let rem = self.remaining() as usize;
    if (self.len as usize)
      .checked_add(n)
      .is_none_or(|end| end > self.meta.ptr_size as usize)
    {
      return Err(InsufficientSpace::new(NonZeroUsize::new(n).unwrap(), rem));
    }
    // SAFETY: Checked `len + n <= ptr_size`.
    unsafe {
      let dst = self
        .arena
        .raw_mut_ptr()
        .add((self.meta.ptr_offset + self.len) as usize);
      ptr::write_bytes(dst, 0, n);
    }
    self.len += n as u32;
    Ok(())
  }

  impl_vacant_writers!();

  /// Publishes the initialized prefix `[0..len)` without trimming any unused tail.
  #[inline]
  pub fn commit(mut self) -> PublishedSpan {
    self.committed = true;
    PublishedSpan {
      offset: self.meta.ptr_offset,
      len: self.len,
      memory_offset: self.meta.memory_offset,
      memory_size: self.meta.memory_size,
    }
  }

  /// Publishes the initialized prefix `[0..len)` and attempts non-shrinking reclaim of any
  /// trailing unused bytes.
  ///
  /// From the call on, the memory belongs to the caller and is not given back, whatever happens.
  #[inline]
  pub fn commit_and_trim(mut self) -> PublishedSpan {
    self.committed = true;
    let used_end = self.meta.ptr_offset + self.len;
    let memory_end = self.meta.memory_offset + self.meta.memory_size;
    let tail_rem = memory_end.saturating_sub(used_end);
    let reclaimed = if tail_rem > 0 {
      self.arena.try_reclaim_tail(used_end, tail_rem)
    } else {
      false
    };
    let memory_size = if reclaimed {
      used_end - self.meta.memory_offset
    } else {
      self.meta.memory_size
    };
    PublishedSpan {
      offset: self.meta.ptr_offset,
      len: self.len,
      memory_offset: self.meta.memory_offset,
      memory_size,
    }
  }

  /// Publishes the reservation only if `self.len() == self.capacity()`, otherwise returning
  /// `self` untouched alongside [`InsufficientData`].
  #[inline]
  pub fn commit_full(self) -> Result<PublishedSpan, (Self, InsufficientData)> {
    if self.len == self.meta.ptr_size {
      Ok(self.commit())
    } else {
      let required = NonZeroUsize::new(self.meta.ptr_size as usize).unwrap();
      let available = self.len as usize;
      Err((self, InsufficientData::with_required(required, available)))
    }
  }
}

impl<A: AnySegment> Drop for VacantBufferOwned<A> {
  #[inline]
  fn drop(&mut self) {
    if self.committed || self.meta.memory_size == 0 {
      return;
    }

    if self.arena.zeroed() {
      // SAFETY: Exclusive uncommitted reservation inside arena bounds.
      unsafe {
        ptr::write_bytes(
          self
            .arena
            .raw_mut_ptr()
            .add(self.meta.memory_offset as usize),
          0,
          self.meta.memory_size as usize,
        );
      }
    } else if self.zero_on_abort && self.len > 0 {
      // SAFETY: Exclusive uncommitted reservation `[ptr_offset .. ptr_offset + len)`.
      unsafe {
        ptr::write_bytes(
          self.arena.raw_mut_ptr().add(self.meta.ptr_offset as usize),
          0,
          self.len as usize,
        );
      }
    }

    // SAFETY: `memory_offset..memory_offset + memory_size` is exclusively owned by `self`.
    unsafe {
      let _ = self
        .arena
        .dealloc(self.meta.memory_offset, self.meta.memory_size);
    }
  }
}

#[cfg(feature = "std")]
impl<A: AnySegment> std::io::Write for VacantBufferOwned<A> {
  #[inline]
  fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
    self
      .put_slice(buf)
      .map_err(|e| std::io::Error::new(std::io::ErrorKind::WriteZero, e))
      .map(|()| buf.len())
  }

  #[inline]
  fn flush(&mut self) -> std::io::Result<()> {
    Ok(())
  }
}
