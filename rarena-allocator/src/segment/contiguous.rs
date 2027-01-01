use core::{
  mem::{self, MaybeUninit},
  ptr::{self, NonNull},
  slice,
};

use super::{
  AnySegment, LayoutError, Meta, checked_align_up_u32,
  vacant::{ReservationTarget, VacantSlice},
};

/// Maximum number of parts in a stack-allocated [`ContiguousLayout`].
pub const MAX_CONTIGUOUS_PARTS: usize = 8;

/// Descriptor of one aligned part inside a [`ContiguousLayout`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
pub struct LayoutPart {
  /// Byte offset of this part relative to the base of the contiguous allocation.
  rel_offset: u32,
  /// Byte length of this part.
  size: u32,
  /// Power-of-two alignment requirement of this part.
  align: u32,
}

impl LayoutPart {
  const EMPTY: Self = Self {
    rel_offset: 0,
    size: 0,
    align: 1,
  };
}

/// Checked stack-allocated builder for a single contiguous multi-part allocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ContiguousLayout {
  parts: [LayoutPart; MAX_CONTIGUOUS_PARTS],
  count: u8,
  max_align: u32,
  total_size: u32,
}

impl Default for ContiguousLayout {
  #[inline]
  fn default() -> Self {
    Self::new()
  }
}

impl ContiguousLayout {
  /// Creates an empty contiguous layout (`part_count = 0`, `max_align = 1`, `total_size = 0`).
  #[inline(always)]
  pub const fn new() -> Self {
    Self {
      parts: [LayoutPart::EMPTY; MAX_CONTIGUOUS_PARTS],
      count: 0,
      max_align: 1,
      total_size: 0,
    }
  }

  /// Appends a raw part of `size` bytes with power-of-two alignment `align`, returning the
  /// updated layout and the assigned part index.
  #[inline(always)]
  pub const fn push_layout(mut self, size: u32, align: u32) -> Result<(Self, usize), LayoutError> {
    if !align.is_power_of_two() {
      return Err(LayoutError::InvalidAlignment);
    }
    let idx = self.count as usize;
    if idx >= MAX_CONTIGUOUS_PARTS {
      return Err(LayoutError::TooManyParts);
    }
    let Some(rel_offset) = checked_align_up_u32(self.total_size, align) else {
      return Err(LayoutError::SizeOverflow);
    };
    let Some(new_total) = rel_offset.checked_add(size) else {
      return Err(LayoutError::SizeOverflow);
    };
    self.parts[idx] = LayoutPart {
      rel_offset,
      size,
      align,
    };
    self.count += 1;
    if align > self.max_align {
      self.max_align = align;
    }
    self.total_size = new_total;
    Ok((self, idx))
  }

  /// Appends a typed part sized and aligned for `T`.
  #[inline(always)]
  pub const fn push_typed<T>(self) -> Result<(Self, usize), LayoutError> {
    let size = mem::size_of::<T>();
    let align = mem::align_of::<T>();
    if size > u32::MAX as usize || align > u32::MAX as usize {
      return Err(LayoutError::SizeOverflow);
    }
    self.push_layout(size as u32, align as u32)
  }

  /// Appends a typed slice part for `len` contiguous elements of `T`.
  #[inline(always)]
  pub const fn push_slice<T>(self, len: u32) -> Result<(Self, usize), LayoutError> {
    let elem_size = mem::size_of::<T>();
    if elem_size == 0 {
      return Err(LayoutError::ZeroSizedElement);
    }
    let align = mem::align_of::<T>();
    if elem_size > u32::MAX as usize || align > u32::MAX as usize {
      return Err(LayoutError::SizeOverflow);
    }
    let Some(total) = len.checked_mul(elem_size as u32) else {
      return Err(LayoutError::SizeOverflow);
    };
    self.push_layout(total, align as u32)
  }

  /// Appends an unaligned byte-slice part of `len` bytes (`align = 1`).
  #[inline(always)]
  pub const fn push_bytes(self, len: u32) -> Result<(Self, usize), LayoutError> {
    self.push_layout(len, 1)
  }

  /// Returns the number of parts currently in this layout.
  #[inline(always)]
  pub const fn part_count(&self) -> usize {
    self.count as usize
  }

  /// Returns the descriptor for part `idx`, or `None` if out of range.
  #[inline(always)]
  pub const fn part(&self, idx: usize) -> Option<LayoutPart> {
    if idx < self.count as usize {
      Some(self.parts[idx])
    } else {
      None
    }
  }

  /// Returns the maximum alignment across all parts (`1` when empty).
  #[inline(always)]
  pub const fn max_align(&self) -> u32 {
    self.max_align
  }

  /// Returns the total contiguous byte size across all parts including inter-part padding.
  #[inline(always)]
  pub const fn total_size(&self) -> u32 {
    self.total_size
  }
}

/// Committed multi-part allocation descriptor returned by [`ContiguousReservation::commit`]
/// or [`ContiguousReservation::commit_trim_last`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
pub struct ContiguousPublished {
  /// Accessible aligned base offset (`ptr_offset`) in the segment.
  base_offset: u32,
  /// Backing allocation start offset (pass to [`AnySegment::dealloc`]).
  memory_offset: u32,
  /// Exact owned backing byte length after any reclaimed trim (pass to [`AnySegment::dealloc`]).
  memory_size: u32,
  /// Number of parts in this allocation.
  part_count: u8,
  #[view(skip)]
  part_offsets: [u32; MAX_CONTIGUOUS_PARTS],
  #[view(skip)]
  part_lens: [u32; MAX_CONTIGUOUS_PARTS],
}

impl ContiguousPublished {
  /// Returns the absolute segment byte offset of part `idx`, or `None` if out of range.
  #[inline]
  pub const fn part_offset(&self, idx: usize) -> Option<u32> {
    if idx < self.part_count as usize {
      Some(self.part_offsets[idx])
    } else {
      None
    }
  }

  /// Returns the published byte length of part `idx` (reflecting any trim on the last part),
  /// or `None` if out of range.
  #[inline]
  pub const fn part_len(&self, idx: usize) -> Option<u32> {
    if idx < self.part_count as usize {
      Some(self.part_lens[idx])
    } else {
      None
    }
  }
}

/// Exclusive uninitialized reservation covering all parts of a [`ContiguousLayout`] in one
/// contiguous segment allocation.
///
/// Dropping without calling [`commit`](Self::commit) or [`commit_trim_last`](Self::commit_trim_last)
/// aborts the reservation and returns the entire backing range.
#[must_use = "Uncommitted ContiguousReservation is aborted and returned on drop; call commit*() to publish."]
pub struct ContiguousReservation<'a, A: AnySegment> {
  target: ReservationTarget<'a, A>,
  meta: Meta,
  layout: ContiguousLayout,
  zero_on_abort: bool,
}

impl<A: AnySegment> core::fmt::Debug for ContiguousReservation<'_, A> {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("ContiguousReservation")
      .field("base_offset", &self.meta.ptr_offset)
      .field("memory_offset", &self.meta.memory_offset)
      .field("memory_size", &self.meta.memory_size)
      .field("part_count", &self.layout.count)
      .finish()
  }
}

impl<'a, A: AnySegment> ContiguousReservation<'a, A> {
  #[inline(always)]
  pub(crate) fn new(
    target: ReservationTarget<'a, A>,
    meta: Meta,
    layout: ContiguousLayout,
  ) -> Self {
    Self {
      target,
      meta,
      layout,
      zero_on_abort: false,
    }
  }

  /// Configures whether dropping an uncommitted reservation scrubs its entire backing span.
  #[inline]
  pub const fn with_zero_on_abort(mut self, yes: bool) -> Self {
    self.zero_on_abort = yes;
    self
  }

  /// Returns the accessible aligned base offset in the segment.
  #[inline]
  pub const fn base_offset(&self) -> u32 {
    self.meta.ptr_offset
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

  /// Returns the number of parts in this reservation.
  #[inline]
  pub const fn part_count(&self) -> usize {
    self.layout.part_count()
  }

  /// Returns the absolute segment byte offset of part `idx`, or `None` if out of range.
  #[inline(always)]
  pub const fn part_offset(&self, idx: usize) -> Option<u32> {
    match self.layout.part(idx) {
      Some(part) => Some(self.meta.ptr_offset + part.rel_offset),
      None => None,
    }
  }

  /// Returns part `idx` as a mutable slice of uninitialized bytes.
  #[inline(always)]
  pub fn part_as_uninit_bytes_mut(&mut self, idx: usize) -> Option<&mut [MaybeUninit<u8>]> {
    let part = self.layout.part(idx)?;
    if part.size == 0 {
      return Some(&mut []);
    }
    let off = (self.meta.ptr_offset + part.rel_offset) as usize;
    // SAFETY: `off..off + part.size` lies inside this exclusively owned reservation.
    unsafe {
      let ptr = self
        .target
        .arena()
        .raw_mut_ptr()
        .add(off)
        .cast::<MaybeUninit<u8>>();
      Some(slice::from_raw_parts_mut(ptr, part.size as usize))
    }
  }

  /// Returns a [`VacantSlice`] cursor over part `idx`.
  #[inline(always)]
  pub fn part_vacant(&mut self, idx: usize) -> Option<VacantSlice<'_>> {
    self.part_as_uninit_bytes_mut(idx).map(VacantSlice::new)
  }

  /// Returns part `idx` as `&mut MaybeUninit<T>`, validating size and alignment strictly in `usize`.
  #[inline(always)]
  pub fn part_as_uninit_mut<T>(&mut self, idx: usize) -> Result<&mut MaybeUninit<T>, LayoutError> {
    let count = self.layout.part_count();
    let Some(part) = self.layout.part(idx) else {
      return Err(LayoutError::PartOutOfBounds { index: idx, count });
    };
    let actual_size = mem::size_of::<T>();
    let actual_align = mem::align_of::<T>();
    if actual_size != part.size as usize
      || actual_align > part.align as usize
      || !(part.rel_offset as usize).is_multiple_of(actual_align)
    {
      return Err(LayoutError::TypeMismatch {
        expected_size: part.size,
        actual_size,
        expected_align: part.align,
        actual_align,
      });
    }
    if actual_size == 0 {
      // SAFETY: A dangling aligned pointer is valid for a zero-sized `MaybeUninit<T>`.
      return Ok(unsafe { NonNull::<MaybeUninit<T>>::dangling().as_mut() });
    }
    let off = (self.meta.ptr_offset + part.rel_offset) as usize;
    // SAFETY: Base is aligned to `layout.max_align() >= part.align >= align_of::<T>()`,
    // `rel_offset` is a multiple of `align_of::<T>()`, and `size_of::<T>() == part.size`.
    unsafe {
      let ptr = self
        .target
        .arena()
        .raw_mut_ptr()
        .add(off)
        .cast::<MaybeUninit<T>>();
      debug_assert!(ptr.is_aligned());
      Ok(&mut *ptr)
    }
  }

  /// Returns part `idx` as `&mut [MaybeUninit<T>]`, validating divisibility and alignment strictly
  /// in `usize`.
  #[inline(always)]
  pub fn part_as_uninit_slice_mut<T>(
    &mut self,
    idx: usize,
  ) -> Result<&mut [MaybeUninit<T>], LayoutError> {
    let actual_size = mem::size_of::<T>();
    if actual_size == 0 {
      return Err(LayoutError::ZeroSizedElement);
    }
    let count = self.layout.part_count();
    let Some(part) = self.layout.part(idx) else {
      return Err(LayoutError::PartOutOfBounds { index: idx, count });
    };
    let actual_align = mem::align_of::<T>();
    if !(part.size as usize).is_multiple_of(actual_size)
      || actual_align > part.align as usize
      || !(part.rel_offset as usize).is_multiple_of(actual_align)
    {
      return Err(LayoutError::TypeMismatch {
        expected_size: part.size,
        actual_size,
        expected_align: part.align,
        actual_align,
      });
    }
    let elem_count = (part.size as usize) / actual_size;
    if elem_count == 0 {
      return Ok(&mut []);
    }
    let off = (self.meta.ptr_offset + part.rel_offset) as usize;
    // SAFETY: Base is aligned to `layout.max_align() >= align_of::<T>()`, `rel_offset` is a
    // multiple of `align_of::<T>()`, and `elem_count * size_of::<T>() == part.size`.
    unsafe {
      let ptr = self
        .target
        .arena()
        .raw_mut_ptr()
        .add(off)
        .cast::<MaybeUninit<T>>();
      debug_assert!(ptr.is_aligned());
      Ok(slice::from_raw_parts_mut(ptr, elem_count))
    }
  }

  #[inline(always)]
  fn build_published(
    &self,
    memory_size: u32,
    last_len_override: Option<u32>,
  ) -> ContiguousPublished {
    let mut part_offsets = [0u32; MAX_CONTIGUOUS_PARTS];
    let mut part_lens = [0u32; MAX_CONTIGUOUS_PARTS];
    let count = self.layout.part_count();
    let mut i = 0;
    while i < count {
      let p = self.layout.parts[i];
      part_offsets[i] = self.meta.ptr_offset + p.rel_offset;
      part_lens[i] = p.size;
      i += 1;
    }
    if let Some(last_len) = last_len_override
      && count > 0
    {
      part_lens[count - 1] = last_len;
    }
    ContiguousPublished {
      base_offset: self.meta.ptr_offset,
      memory_offset: self.meta.memory_offset,
      memory_size,
      part_count: self.layout.count,
      part_offsets,
      part_lens,
    }
  }

  /// Publishes all parts of this reservation without trimming any tail bytes.
  #[inline(always)]
  pub fn commit(self) -> ContiguousPublished {
    let published = self.build_published(self.meta.memory_size, None);
    core::mem::forget(self);
    published
  }

  /// Publishes all parts, recording `actual_last_len` for the final part and attempting
  /// non-shrinking reclaim of trailing unused bytes.
  ///
  /// Once the part count and length checks pass, the memory belongs to the caller and is not given
  /// back, whatever happens.
  #[inline(always)]
  pub fn commit_trim_last(self, actual_last_len: u32) -> Result<ContiguousPublished, LayoutError> {
    let count = self.layout.part_count();
    if count == 0 {
      return Err(LayoutError::PartOutOfBounds { index: 0, count: 0 });
    }
    let last = self.layout.parts[count - 1];
    if actual_last_len > last.size {
      return Err(LayoutError::TrimExceedsPart {
        requested_len: actual_last_len,
        part_capacity: last.size,
      });
    }

    let mut this = core::mem::ManuallyDrop::new(self);
    let used_end = this.meta.ptr_offset + last.rel_offset + actual_last_len;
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
    Ok(this.build_published(memory_size, Some(actual_last_len)))
  }
}

impl<A: AnySegment> Drop for ContiguousReservation<'_, A> {
  #[inline]
  fn drop(&mut self) {
    if self.meta.memory_size == 0 {
      return;
    }

    let arena = self.target.arena();
    if self.zero_on_abort || arena.zeroed() {
      // SAFETY: Exclusive uncommitted reservation inside arena bounds; scrub all written parts.
      unsafe {
        ptr::write_bytes(
          arena.raw_mut_ptr().add(self.meta.memory_offset as usize),
          0,
          self.meta.memory_size as usize,
        );
      }
    }

    self
      .target
      .abort_release(self.meta.memory_offset, self.meta.memory_size);
  }
}
