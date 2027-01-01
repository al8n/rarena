use core::{cell::Cell, marker::PhantomData, mem, num::NonZeroU32};

use super::{
  AnySegment, BytesRefMut, ContiguousLayout, ContiguousReservation, Error, Freelist, LayoutError,
  Meta, VacantBuffer, align_offset_for_base_align, aligned_bytes_size, vacant::ReservationTarget,
};

/// Point-in-time local chunk state of a [`SubBump`] or [`SubBumpOwned`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
pub struct SubBumpStats {
  /// Start offset of the currently held chunk (`0` if empty or invalidated).
  chunk_start: u32,
  /// Current local bump cursor (`0` if empty or invalidated).
  cursor: u32,
  /// Exclusive end offset of the currently held chunk (`0` if empty or invalidated).
  end: u32,
  /// Configured refill chunk size in bytes.
  chunk_size: u32,
  /// Remaining unallocated bytes in the currently held chunk (`end - cursor`).
  remaining: u32,
}

#[derive(Debug)]
pub(crate) struct SubBumpState {
  pub(crate) chunk_gen: u64,
  pub(crate) cursor: u32,
  pub(crate) chunk_start: u32,
  pub(crate) end: u32,
  pub(crate) chunk_size: NonZeroU32,
}

impl SubBumpState {
  #[inline]
  pub(crate) fn new(chunk_size: NonZeroU32, generation: u64) -> Self {
    Self {
      chunk_gen: generation,
      cursor: 0,
      chunk_start: 0,
      end: 0,
      chunk_size,
    }
  }

  #[inline]
  fn sync_generation<A: AnySegment>(&mut self, arena: &A) -> u64 {
    let cur_gen = arena.generation();
    if cur_gen != self.chunk_gen {
      self.chunk_start = 0;
      self.cursor = 0;
      self.end = 0;
      self.chunk_gen = cur_gen;
    }
    cur_gen
  }

  #[inline]
  pub(crate) fn flush_with<A: AnySegment>(&mut self, arena: &A) -> u32 {
    let _ = self.sync_generation(arena);
    if self.cursor < self.end {
      let off = self.cursor;
      let rem = self.end - self.cursor;
      self.chunk_start = 0;
      self.cursor = 0;
      self.end = 0;
      // SAFETY: `[off .. off + rem)` was exclusively owned by this `SubBump` under the active generation.
      unsafe {
        let _ = arena.dealloc(off, rem);
      }
      rem
    } else {
      self.chunk_start = 0;
      self.cursor = 0;
      self.end = 0;
      0
    }
  }

  #[inline]
  pub(crate) fn stats_with<A: AnySegment>(&self, arena: &A) -> SubBumpStats {
    if arena.generation() != self.chunk_gen || self.end == 0 {
      return SubBumpStats {
        chunk_start: 0,
        cursor: 0,
        end: 0,
        chunk_size: self.chunk_size.get(),
        remaining: 0,
      };
    }
    SubBumpStats {
      chunk_start: self.chunk_start,
      cursor: self.cursor,
      end: self.end,
      chunk_size: self.chunk_size.get(),
      remaining: self.end.saturating_sub(self.cursor),
    }
  }

  #[inline]
  pub(crate) fn remaining_with<A: AnySegment>(&self, arena: &A) -> u32 {
    if arena.generation() != self.chunk_gen || self.end == 0 {
      0
    } else {
      self.end.saturating_sub(self.cursor)
    }
  }

  /// Refills the local chunk from `arena`'s bump tail so `(size, align)` fits.
  ///
  /// Returns `true` if `self` now holds an active chunk under `arena.generation()` where
  /// `(size, align)` is guaranteed to fit; returns `false` on oversized requests or tail
  /// exhaustion so the caller falls back directly to `arena`.
  #[cold]
  #[inline(never)]
  fn refill_chunk<A: AnySegment>(&mut self, arena: &A, size: u32, align: u32) -> bool {
    let cur_gen = self.sync_generation(arena);
    if size
      .checked_add(align - 1)
      .is_none_or(|worst| worst > self.chunk_size.get())
    {
      return false;
    }
    let _ = self.flush_with(arena);
    if let Some((start, end)) = arena.try_bump_chunk(size, align, self.chunk_size.get()) {
      self.chunk_start = start;
      self.cursor = start;
      self.end = end;
      self.chunk_gen = cur_gen;
      true
    } else {
      false
    }
  }

  #[cold]
  #[inline(never)]
  fn alloc_fallback_raw<A: AnySegment>(
    arena: &A,
    size: u32,
    align: u32,
    absorb_into_ptr_size: bool,
  ) -> Result<Meta, Error> {
    if arena.read_only() {
      return Err(Error::ReadOnly);
    }
    if !align.is_power_of_two() {
      return Err(Error::Layout(LayoutError::InvalidAlignment));
    }
    if arena.is_ondisk() && (align as usize) > arena.effective_page_align_cap() {
      return Err(Error::InsufficientSpace {
        requested: size,
        available: 0,
      });
    }
    if size == 0 {
      return Ok(Meta::null(arena.raw_ptr()));
    }
    Ok(
      arena
        .alloc_aligned_raw(size, align, absorb_into_ptr_size, false)?
        .expect("non-zero allocation returned None"),
    )
  }

  /// Carves `(size, align)` from the local chunk, bypassing oversized requests and falling back
  /// to `arena`'s freelist when the bump tail is exhausted.
  #[inline]
  fn carve_aligned<A: AnySegment>(
    &mut self,
    arena: &A,
    size: u32,
    align: u32,
    absorb_into_ptr_size: bool,
  ) -> Result<(Meta, bool), Error> {
    if size != 0
      && align.is_power_of_two()
      && (!arena.is_ondisk() || (align as usize) <= arena.effective_page_align_cap())
    {
      let base = arena.raw_ptr();
      if arena.generation() == self.chunk_gen
        && let Some(aligned_start) = align_offset_for_base_align(base, self.cursor, align)
        && let Some(aligned_end) = aligned_start.checked_add(size)
        && aligned_end <= self.end
      {
        let mem_off = self.cursor;
        let mem_sz = aligned_end - mem_off;
        self.cursor = aligned_end;
        let mut meta = Meta::new(base, mem_off, mem_sz);
        meta.ptr_offset = aligned_start;
        meta.ptr_size = size;
        return Ok((meta, true));
      }
      if self.refill_chunk(arena, size, align) {
        let aligned_start = align_offset_for_base_align(base, self.cursor, align)
          .expect("try_bump_chunk validated alignment");
        let aligned_end = aligned_start + size;
        debug_assert!(aligned_end <= self.end);
        let mem_off = self.cursor;
        let mem_sz = aligned_end - mem_off;
        self.cursor = aligned_end;
        let mut meta = Meta::new(base, mem_off, mem_sz);
        meta.ptr_offset = aligned_start;
        meta.ptr_size = size;
        return Ok((meta, true));
      }
    }
    let meta = Self::alloc_fallback_raw(arena, size, align, absorb_into_ptr_size)?;
    Ok((meta, false))
  }

  #[inline(always)]
  fn alloc_uninit<'b, A: AnySegment>(
    &'b mut self,
    arena: &'b A,
    size: u32,
  ) -> Result<VacantBuffer<'b, A>, Error> {
    if size != 0 {
      if arena.generation() == self.chunk_gen
        && let Some(next) = self.cursor.checked_add(size)
        && next <= self.end
      {
        let cur = self.cursor;
        self.cursor = next;
        let meta = Meta::new(arena.raw_ptr(), cur, size);
        return Ok(VacantBuffer::new(
          ReservationTarget::sub_bump(arena, self),
          meta,
        ));
      } else if self.refill_chunk(arena, size, 1) {
        let cur = self.cursor;
        self.cursor = cur + size;
        let meta = Meta::new(arena.raw_ptr(), cur, size);
        return Ok(VacantBuffer::new(
          ReservationTarget::sub_bump(arena, self),
          meta,
        ));
      }
    }
    let meta = Self::alloc_fallback_raw(arena, size, 1, false)?;
    Ok(VacantBuffer::new(
      ReservationTarget::arena_only(arena),
      meta,
    ))
  }

  #[inline(always)]
  fn alloc_uninit_aligned<'b, A: AnySegment>(
    &'b mut self,
    arena: &'b A,
    size: u32,
    align: u32,
  ) -> Result<VacantBuffer<'b, A>, Error> {
    if align == 1 {
      return self.alloc_uninit(arena, size);
    }
    if size != 0
      && align.is_power_of_two()
      && (!arena.is_ondisk() || (align as usize) <= arena.effective_page_align_cap())
    {
      let base = arena.raw_ptr();
      if arena.generation() == self.chunk_gen
        && let Some(aligned_start) = align_offset_for_base_align(base, self.cursor, align)
        && let Some(aligned_end) = aligned_start.checked_add(size)
        && aligned_end <= self.end
      {
        let mem_off = self.cursor;
        let mem_sz = aligned_end - mem_off;
        self.cursor = aligned_end;
        let mut meta = Meta::new(base, mem_off, mem_sz);
        meta.ptr_offset = aligned_start;
        meta.ptr_size = size;
        return Ok(VacantBuffer::new(
          ReservationTarget::sub_bump(arena, self),
          meta,
        ));
      } else if self.refill_chunk(arena, size, align) {
        let aligned_start = align_offset_for_base_align(base, self.cursor, align)
          .expect("try_bump_chunk validated alignment");
        let aligned_end = aligned_start + size;
        let mem_off = self.cursor;
        let mem_sz = aligned_end - mem_off;
        self.cursor = aligned_end;
        let mut meta = Meta::new(base, mem_off, mem_sz);
        meta.ptr_offset = aligned_start;
        meta.ptr_size = size;
        return Ok(VacantBuffer::new(
          ReservationTarget::sub_bump(arena, self),
          meta,
        ));
      }
    }
    let meta = Self::alloc_fallback_raw(arena, size, align, false)?;
    Ok(VacantBuffer::new(
      ReservationTarget::arena_only(arena),
      meta,
    ))
  }

  #[inline(always)]
  fn alloc_contiguous<'b, A: AnySegment>(
    &'b mut self,
    arena: &'b A,
    layout: &ContiguousLayout,
  ) -> Result<ContiguousReservation<'b, A>, Error> {
    let size = layout.total_size();
    let align = layout.max_align();
    if size != 0 && (!arena.is_ondisk() || (align as usize) <= arena.effective_page_align_cap()) {
      let base = arena.raw_ptr();
      if arena.generation() == self.chunk_gen
        && let Some(aligned_start) = align_offset_for_base_align(base, self.cursor, align)
        && let Some(aligned_end) = aligned_start.checked_add(size)
        && aligned_end <= self.end
      {
        let mem_off = self.cursor;
        let mem_sz = aligned_end - mem_off;
        self.cursor = aligned_end;
        let mut meta = Meta::new(base, mem_off, mem_sz);
        meta.ptr_offset = aligned_start;
        meta.ptr_size = size;
        return Ok(ContiguousReservation::new(
          ReservationTarget::sub_bump(arena, self),
          meta,
          *layout,
        ));
      } else if self.refill_chunk(arena, size, align) {
        let aligned_start = align_offset_for_base_align(base, self.cursor, align)
          .expect("try_bump_chunk validated alignment");
        let aligned_end = aligned_start + size;
        let mem_off = self.cursor;
        let mem_sz = aligned_end - mem_off;
        self.cursor = aligned_end;
        let mut meta = Meta::new(base, mem_off, mem_sz);
        meta.ptr_offset = aligned_start;
        meta.ptr_size = size;
        return Ok(ContiguousReservation::new(
          ReservationTarget::sub_bump(arena, self),
          meta,
          *layout,
        ));
      }
    }
    let meta = Self::alloc_fallback_raw(arena, size, align, false)?;
    Ok(ContiguousReservation::new(
      ReservationTarget::arena_only(arena),
      meta,
      *layout,
    ))
  }

  #[inline]
  fn alloc_bytes<'b, A: AnySegment>(
    &'b mut self,
    arena: &'b A,
    size: u32,
  ) -> Result<BytesRefMut<'b, A>, Error> {
    let (meta, from_sub) = self.carve_aligned(arena, size, 1, false)?;
    if meta.memory_size == 0 {
      return Ok(BytesRefMut::null(arena));
    }
    if arena.zeroed() {
      // SAFETY: `meta` is exclusively owned by this reservation.
      unsafe { meta.clear(arena) };
    }
    let target = if from_sub {
      ReservationTarget::sub_bump(arena, self)
    } else {
      ReservationTarget::arena_only(arena)
    };
    // SAFETY: `meta` describes an exclusively owned span inside `arena`.
    Ok(unsafe {
      BytesRefMut::from_target_with_len(target, meta, 0, arena.freelist_mode() == Freelist::Discard)
    })
  }

  #[inline]
  fn alloc_bytes_zeroed<'b, A: AnySegment>(
    &'b mut self,
    arena: &'b A,
    size: u32,
  ) -> Result<BytesRefMut<'b, A>, Error> {
    let (meta, from_sub) = self.carve_aligned(arena, size, 1, false)?;
    if meta.memory_size == 0 {
      return Ok(BytesRefMut::null(arena));
    }
    // SAFETY: `meta` is exclusively owned by this reservation.
    unsafe { meta.clear(arena) };
    let target = if from_sub {
      ReservationTarget::sub_bump(arena, self)
    } else {
      ReservationTarget::arena_only(arena)
    };
    // SAFETY: All `meta.ptr_size` bytes at `meta.ptr_offset` were just zeroed above.
    Ok(unsafe {
      BytesRefMut::from_target_with_len(
        target,
        meta,
        meta.ptr_size as usize,
        arena.freelist_mode() == Freelist::Discard,
      )
    })
  }

  #[inline]
  fn alloc_aligned_bytes<'b, A: AnySegment, T>(
    &'b mut self,
    arena: &'b A,
    extra: u32,
  ) -> Result<BytesRefMut<'b, A>, Error> {
    if arena.read_only() {
      return Err(Error::ReadOnly);
    }
    let size = aligned_bytes_size::<T>(arena, extra)?;
    let align_usize = mem::align_of::<T>();
    if arena.is_ondisk() && align_usize > arena.effective_page_align_cap() {
      return Err(Error::InsufficientSpace {
        requested: size,
        available: 0,
      });
    }
    let Ok(align) = u32::try_from(align_usize) else {
      return Err(Error::InsufficientSpace {
        requested: u32::MAX,
        available: arena.remaining() as u32,
      });
    };
    if size == 0 {
      return Ok(BytesRefMut::null(arena));
    }

    let (meta, from_sub) = self.carve_aligned(arena, size, align, true)?;
    if arena.zeroed() {
      // SAFETY: `meta` is exclusively owned by this reservation.
      unsafe { meta.clear(arena) };
    }
    let target = if from_sub {
      ReservationTarget::sub_bump(arena, self)
    } else {
      ReservationTarget::arena_only(arena)
    };
    // SAFETY: `meta` describes an exclusively owned span inside `arena`.
    Ok(unsafe {
      BytesRefMut::from_target_with_len(target, meta, 0, arena.freelist_mode() == Freelist::Discard)
    })
  }
}

/// Caller-owned borrowed sub-bump allocator carving checked `u32` chunks from `&'a A`.
///
/// `Send` iff `A: Sync`; unconditionally `!Sync` so concurrent sharing without `&mut` is forbidden.
#[derive(Debug)]
pub struct SubBump<'a, A: AnySegment> {
  arena: &'a A,
  state: SubBumpState,
  _not_sync: PhantomData<Cell<()>>,
}

impl<'a, A: AnySegment> SubBump<'a, A> {
  #[inline]
  pub(crate) fn new(arena: &'a A, chunk_size: NonZeroU32) -> Result<Self, Error> {
    if arena.read_only() {
      return Err(Error::ReadOnly);
    }
    Ok(Self {
      arena,
      state: SubBumpState::new(chunk_size, arena.generation()),
      _not_sync: PhantomData,
    })
  }

  /// Reserves `size` uninitialized bytes from the local chunk (or parent segment on refill/bypass).
  #[inline(always)]
  pub fn alloc_uninit(&mut self, size: u32) -> Result<VacantBuffer<'_, A>, Error> {
    self.state.alloc_uninit(self.arena, size)
  }

  /// Reserves `size` uninitialized bytes aligned to power-of-two `align`.
  #[inline(always)]
  pub fn alloc_uninit_aligned(
    &mut self,
    size: u32,
    align: u32,
  ) -> Result<VacantBuffer<'_, A>, Error> {
    self.state.alloc_uninit_aligned(self.arena, size, align)
  }

  /// Allocates a [`BytesRefMut`] of `size` bytes (zeroed only when `arena.zeroed()`).
  #[inline]
  pub fn alloc_bytes(&mut self, size: u32) -> Result<BytesRefMut<'_, A>, Error> {
    self.state.alloc_bytes(self.arena, size)
  }

  /// Allocates a zero-initialized [`BytesRefMut`] of `size` bytes with `len() == size`.
  #[inline]
  pub fn alloc_bytes_zeroed(&mut self, size: u32) -> Result<BytesRefMut<'_, A>, Error> {
    self.state.alloc_bytes_zeroed(self.arena, size)
  }

  /// Allocates a [`BytesRefMut`] aligned for `T` holding `size_of::<T>() + extra` bytes.
  #[inline]
  pub fn alloc_aligned_bytes<T>(&mut self, extra: u32) -> Result<BytesRefMut<'_, A>, Error> {
    self.state.alloc_aligned_bytes::<A, T>(self.arena, extra)
  }

  /// Allocates a single contiguous multi-part [`ContiguousReservation`] from the local chunk.
  #[inline(always)]
  pub fn alloc_contiguous(
    &mut self,
    layout: &ContiguousLayout,
  ) -> Result<ContiguousReservation<'_, A>, Error> {
    self.state.alloc_contiguous(self.arena, layout)
  }

  /// Returns the segment that the chunks come from.
  #[inline]
  pub const fn arena(&self) -> &'a A {
    self.arena
  }

  /// Returns any unused local chunk remainder back to the parent segment.
  ///
  /// Returns the number of bytes flushed (`0` if empty or invalidated by a generation change).
  #[inline]
  pub fn flush(&mut self) -> u32 {
    self.state.flush_with(self.arena)
  }

  /// Returns a non-mutating snapshot of this sub-bump's local chunk state.
  #[inline]
  pub fn stats(&self) -> SubBumpStats {
    self.state.stats_with(self.arena)
  }

  /// Returns the remaining bytes in the active local chunk (`0` if empty or invalidated).
  #[inline]
  pub fn remaining(&self) -> u32 {
    self.state.remaining_with(self.arena)
  }

  /// Returns the configured refill chunk size.
  #[inline]
  pub const fn chunk_size(&self) -> NonZeroU32 {
    self.state.chunk_size
  }
}

impl<A: AnySegment> Drop for SubBump<'_, A> {
  #[inline]
  fn drop(&mut self) {
    let _ = self.flush();
  }
}

/// Caller-owned clone-backed sub-bump allocator suitable for thread-local or worker-pool storage.
///
/// `Send` iff `A: Send`; unconditionally `!Sync` so concurrent sharing without `&mut` is forbidden.
#[derive(Debug)]
pub struct SubBumpOwned<A: AnySegment> {
  arena: A,
  state: SubBumpState,
  _not_sync: PhantomData<Cell<()>>,
}

impl<A: AnySegment> SubBumpOwned<A> {
  #[inline]
  pub(crate) fn new(arena: A, chunk_size: NonZeroU32) -> Result<Self, Error> {
    if arena.read_only() {
      return Err(Error::ReadOnly);
    }
    let generation = arena.generation();
    Ok(Self {
      arena,
      state: SubBumpState::new(chunk_size, generation),
      _not_sync: PhantomData,
    })
  }

  /// Reserves `size` uninitialized bytes from the local chunk (or parent segment on refill/bypass).
  #[inline(always)]
  pub fn alloc_uninit(&mut self, size: u32) -> Result<VacantBuffer<'_, A>, Error> {
    self.state.alloc_uninit(&self.arena, size)
  }

  /// Reserves `size` uninitialized bytes aligned to power-of-two `align`.
  #[inline(always)]
  pub fn alloc_uninit_aligned(
    &mut self,
    size: u32,
    align: u32,
  ) -> Result<VacantBuffer<'_, A>, Error> {
    self.state.alloc_uninit_aligned(&self.arena, size, align)
  }

  /// Allocates a [`BytesRefMut`] of `size` bytes (zeroed only when `arena.zeroed()`).
  #[inline]
  pub fn alloc_bytes(&mut self, size: u32) -> Result<BytesRefMut<'_, A>, Error> {
    self.state.alloc_bytes(&self.arena, size)
  }

  /// Allocates a zero-initialized [`BytesRefMut`] of `size` bytes with `len() == size`.
  #[inline]
  pub fn alloc_bytes_zeroed(&mut self, size: u32) -> Result<BytesRefMut<'_, A>, Error> {
    self.state.alloc_bytes_zeroed(&self.arena, size)
  }

  /// Allocates a [`BytesRefMut`] aligned for `T` holding `size_of::<T>() + extra` bytes.
  #[inline]
  pub fn alloc_aligned_bytes<T>(&mut self, extra: u32) -> Result<BytesRefMut<'_, A>, Error> {
    self.state.alloc_aligned_bytes::<A, T>(&self.arena, extra)
  }

  /// Allocates a single contiguous multi-part [`ContiguousReservation`] from the local chunk.
  #[inline(always)]
  pub fn alloc_contiguous(
    &mut self,
    layout: &ContiguousLayout,
  ) -> Result<ContiguousReservation<'_, A>, Error> {
    self.state.alloc_contiguous(&self.arena, layout)
  }

  /// Returns the segment that the chunks come from.
  #[inline]
  pub const fn arena(&self) -> &A {
    &self.arena
  }

  /// Returns any unused local chunk remainder back to the parent segment.
  #[inline]
  pub fn flush(&mut self) -> u32 {
    self.state.flush_with(&self.arena)
  }

  /// Returns a non-mutating snapshot of this sub-bump's local chunk state.
  #[inline]
  pub fn stats(&self) -> SubBumpStats {
    self.state.stats_with(&self.arena)
  }

  /// Returns the remaining bytes in the active local chunk (`0` if empty or invalidated).
  #[inline]
  pub fn remaining(&self) -> u32 {
    self.state.remaining_with(&self.arena)
  }

  /// Returns the configured refill chunk size.
  #[inline]
  pub const fn chunk_size(&self) -> NonZeroU32 {
    self.state.chunk_size
  }
}

impl<A: AnySegment> Drop for SubBumpOwned<A> {
  #[inline]
  fn drop(&mut self) {
    let _ = self.flush();
  }
}
