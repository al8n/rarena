use core::{
  arena::{self, MaybeUninit},
  cell::Cell,
  fmt,
  marker::PhantomData,
  ptr::{self, NonNull},
  slice,
};

#[cfg(all(not(feature = "std"), not(test)))]
use std::boxed::Box;

use super::{
  common::*,
  freelist::{self, SegregatedIndex, V1HeaderOps},
  memory::HeaderStorage,
  sealed::{GenerationCounter, HeaderV0Ops, HeaderV1Ops, RefCounter, Sealed},
  *,
};

#[cfg(feature = "std")]
type Memory = super::memory::Memory<
  UnsafeCell<usize>,
  std::rc::Rc<std::path::PathBuf>,
  sealed::HeaderV0,
  sealed::HeaderV1,
  Cell<u64>,
>;

#[cfg(not(feature = "std"))]
type Memory = super::memory::Memory<
  UnsafeCell<usize>,
  std::rc::Rc<()>,
  sealed::HeaderV0,
  sealed::HeaderV1,
  Cell<u64>,
>;

const SEGMENT_NODE_SIZE: usize = arena::size_of::<SegmentNode>();
const REMOVED_SEGMENT_NODE: u32 = 0;

mod sealed {
  use super::*;

  #[derive(Debug)]
  #[repr(C, align(8))]
  pub struct HeaderV0 {
    pub(super) sentinel: SegmentNode,
    pub(super) allocated: Cell<u32>,
    pub(super) min_segment_size: Cell<u32>,
    pub(super) discarded: Cell<u32>,
    _pad: [u8; 4],
  }

  #[derive(Debug)]
  #[repr(C, align(8))]
  pub struct HeaderV1 {
    pub(super) allocated: Cell<u32>,
    pub(super) min_segment_size: Cell<u32>,
    pub(super) discarded: Cell<u32>,
    pub(super) all_free_head: Cell<u32>,
    pub(super) freelist_count: Cell<u32>,
    pub(super) freelist_bytes: Cell<u32>,
    pub(super) state_flags: Cell<u32>,
    pub(super) header_size: u32,
    pub(super) data_offset: u32,
    pub(super) page_alignment_cap: u32,
    pub(super) reserved_zero: [u8; 8],
  }

  #[cfg(not(all(loom, test)))]
  const _: () = {
    assert!(arena::size_of::<SegmentNode>() == 8);
    assert!(arena::align_of::<SegmentNode>() == 8);
    assert!(arena::size_of::<HeaderV0>() == 24);
    assert!(arena::align_of::<HeaderV0>() == 8);
    assert!(arena::offset_of!(HeaderV0, sentinel) == 0);
    assert!(arena::offset_of!(HeaderV0, allocated) == 8);
    assert!(arena::offset_of!(HeaderV0, min_segment_size) == 12);
    assert!(arena::offset_of!(HeaderV0, discarded) == 16);
    assert!(arena::offset_of!(HeaderV0, _pad) == 20);

    assert!(arena::size_of::<HeaderV1>() == 48);
    assert!(arena::align_of::<HeaderV1>() == 8);
    assert!(arena::offset_of!(HeaderV1, allocated) == 0);
    assert!(arena::offset_of!(HeaderV1, min_segment_size) == 4);
    assert!(arena::offset_of!(HeaderV1, discarded) == 8);
    assert!(arena::offset_of!(HeaderV1, all_free_head) == 12);
    assert!(arena::offset_of!(HeaderV1, freelist_count) == 16);
    assert!(arena::offset_of!(HeaderV1, freelist_bytes) == 20);
    assert!(arena::offset_of!(HeaderV1, state_flags) == 24);
    assert!(arena::offset_of!(HeaderV1, header_size) == 28);
    assert!(arena::offset_of!(HeaderV1, data_offset) == 32);
    assert!(arena::offset_of!(HeaderV1, page_alignment_cap) == 36);
    assert!(arena::offset_of!(HeaderV1, reserved_zero) == 40);
  };

  impl HeaderV0Ops for HeaderV0 {
    #[inline]
    fn new(data_offset: u32, min_segment_size: u32) -> Self {
      Self {
        sentinel: SegmentNode::sentinel(),
        allocated: Cell::new(data_offset),
        min_segment_size: Cell::new(min_segment_size),
        discarded: Cell::new(0),
        _pad: [0; 4],
      }
    }

    #[inline]
    fn load_allocated(&self) -> u32 {
      self.allocated.get()
    }

    #[inline]
    fn load_min_segment_size(&self) -> u32 {
      self.min_segment_size.get()
    }

    #[inline]
    fn reset_in_place(&self, data_offset: u32, min_segment_size: u32) {
      self.sentinel.set(encode_segment_node(
        SENTINEL_SEGMENT_NODE_SIZE,
        SENTINEL_SEGMENT_NODE_OFFSET,
      ));
      self.allocated.set(data_offset);
      self.min_segment_size.set(min_segment_size);
      self.discarded.set(0);
    }

    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[inline]
    fn discard_freelist_in_place(&self) {
      self.sentinel.set(encode_segment_node(
        SENTINEL_SEGMENT_NODE_SIZE,
        SENTINEL_SEGMENT_NODE_OFFSET,
      ));
    }

    #[cfg(all(loom, test))]
    #[inline]
    fn loom_snapshot(&self) -> (u64, u32) {
      (self.sentinel.get(), self.allocated.get())
    }
  }

  impl HeaderV1Ops for HeaderV1 {
    #[inline]
    fn new(data_offset: u32, min_segment_size: u32, page_alignment_cap: u32) -> Self {
      Self {
        allocated: Cell::new(data_offset),
        min_segment_size: Cell::new(min_segment_size),
        discarded: Cell::new(0),
        all_free_head: Cell::new(SENTINEL_SEGMENT_NODE_OFFSET),
        freelist_count: Cell::new(0),
        freelist_bytes: Cell::new(0),
        state_flags: Cell::new(0),
        header_size: arena::size_of::<Self>() as u32,
        data_offset,
        page_alignment_cap,
        reserved_zero: [0; 8],
      }
    }

    #[inline]
    fn load_allocated(&self) -> u32 {
      self.allocated.get()
    }

    #[inline]
    fn load_min_segment_size(&self) -> u32 {
      self.min_segment_size.get()
    }

    #[inline]
    fn reset_in_place(&self, data_offset: u32, min_segment_size: u32) {
      self.allocated.set(data_offset);
      self.min_segment_size.set(min_segment_size);
      self.discarded.set(0);
      self.all_free_head.set(SENTINEL_SEGMENT_NODE_OFFSET);
      self.freelist_count.set(0);
      self.freelist_bytes.set(0);
      self.state_flags.set(0);
    }

    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[inline]
    fn discard_freelist_in_place(&self) {
      self.all_free_head.set(SENTINEL_SEGMENT_NODE_OFFSET);
      self.freelist_count.set(0);
      self.freelist_bytes.set(0);
      self.state_flags.set(0);
    }

    #[cfg(all(loom, test))]
    #[inline]
    fn loom_snapshot(&self) -> (u32, u32, u32, u32, u32, u32, u32, u32, [u8; 8]) {
      (
        self.allocated.get(),
        self.all_free_head.get(),
        self.freelist_count.get(),
        self.freelist_bytes.get(),
        self.state_flags.get(),
        self.header_size,
        self.data_offset,
        self.page_alignment_cap,
        self.reserved_zero,
      )
    }
  }

  impl V1HeaderOps for HeaderV1 {
    #[inline]
    fn load_min_segment_size(&self) -> u32 {
      self.min_segment_size.get()
    }

    #[inline]
    fn add_discarded(&self, size: u32) {
      self
        .discarded
        .set(self.discarded.get().saturating_add(size));
    }

    #[inline]
    fn load_all_free_head(&self) -> u32 {
      self.all_free_head.get()
    }

    #[inline]
    fn store_all_free_head(&self, head: u32) {
      self.all_free_head.set(head);
    }

    #[inline]
    fn load_freelist_count(&self) -> u32 {
      self.freelist_count.get()
    }

    #[inline]
    fn store_freelist_count(&self, count: u32) {
      self.freelist_count.set(count);
    }

    #[inline]
    fn load_freelist_bytes(&self) -> u32 {
      self.freelist_bytes.get()
    }

    #[inline]
    fn store_freelist_bytes(&self, bytes: u32) {
      self.freelist_bytes.set(bytes);
    }

    #[inline]
    fn set_dirty_freelist(&self) {
      let next = self.state_flags.get() | DIRTY_FREELIST_FLAG;
      // SAFETY: `self.state_flags` is exclusively owned by this single-threaded arena; volatile
      // store plus compiler fence prevents dead-store elimination and reordering before mutations.
      unsafe {
        ptr::write_volatile(self.state_flags.as_ptr(), next);
      }
      core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::AcqRel);
    }

    #[inline]
    fn clear_dirty_freelist(&self) {
      let next = self.state_flags.get() & !DIRTY_FREELIST_FLAG;
      core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::AcqRel);
      // SAFETY: `self.state_flags` is exclusively owned by this single-threaded arena; compiler
      // fence plus volatile store orders preceding freelist writes before clearing the dirty bit.
      unsafe {
        ptr::write_volatile(self.state_flags.as_ptr(), next);
      }
    }

    #[inline]
    fn try_release_tail(&self, start: u32, end: u32) -> bool {
      let ends_here = self.allocated.get() == end;
      if ends_here {
        self.allocated.set(start);
      }
      ends_here
    }
  }
}

// Explicit 8-byte alignment preserves binary parity with `Segment` on 32-bit targets
// where `u64` has 4-byte alignment.
#[repr(C, align(8))]
struct SegmentNode(Cell<u64>);

impl fmt::Debug for SegmentNode {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let (size, next) = decode_segment_node(self.0.get());
    f.debug_struct("SegmentNode")
      .field("size", &size)
      .field("next", &next)
      .finish()
  }
}

impl core::ops::Deref for SegmentNode {
  type Target = Cell<u64>;

  #[inline]
  fn deref(&self) -> &Self::Target {
    &self.0
  }
}

impl SegmentNode {
  #[inline]
  fn sentinel() -> Self {
    Self(Cell::new(encode_segment_node(
      SENTINEL_SEGMENT_NODE_SIZE,
      SENTINEL_SEGMENT_NODE_OFFSET,
    )))
  }
}

struct SegmentV0<'a> {
  arena: &'a LocalSegment<'a>,
  ptr_offset: u32,
  data_offset: u32,
  data_size: u32,
}

impl<'a> SegmentV0<'a> {
  #[inline]
  unsafe fn from_offset(arena: &'a LocalSegment<'a>, offset: u32, data_size: u32) -> Self {
    Self {
      arena,
      ptr_offset: offset,
      data_offset: offset + SEGMENT_NODE_SIZE as u32,
      data_size,
    }
  }

  #[inline]
  fn update_next_node(&mut self, next: u32) {
    // SAFETY: Exclusive deallocated range; raw write initializes the complete aligned node.
    unsafe {
      self
        .arena
        .segment_node_ptr(self.ptr_offset)
        .write(SegmentNode(Cell::new(encode_segment_node(
          self.data_size,
          next,
        ))));
    }
  }
}

struct SegmentTrace {
  #[cfg(feature = "tracing")]
  data_size: u32,
  #[cfg(feature = "tracing")]
  ptr_offset: u32,
  #[cfg(feature = "tracing")]
  next_node_offset: u32,
}

/// A single-threaded offset-addressed arena allocator.
///
/// `'a` is how long its memory is there. An arena that has memory of its own is an `LocalSegment<'static>`,
/// and this is what to write as the type of a field. One [in a slice](SegmentOptions::in_slice) lives no
/// longer than the borrow of the slice, and neither does what holds a handle to it.
pub struct LocalSegment<'a> {
  ptr: *mut u8,
  allocated_ptr: NonNull<Cell<u32>>,
  cap: u32,
  inner: NonNull<Memory>,

  reserved: usize,
  data_offset: u32,
  flag: MemoryFlags,
  max_retries: u8,
  unify: bool,
  magic_version: u16,
  format_version: FormatVersion,
  effective_page_align_cap: u32,
  ro: bool,
  freelist: Freelist,
  page_size: u32,
  zeroed: bool,
  _memory: PhantomData<&'a mut [MaybeUninit<u8>]>,
}

impl fmt::Debug for LocalSegment<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let stats = self.stats();
    f.debug_struct("LocalSegment")
      .field("cap", &self.cap)
      .field("data_offset", &self.data_offset)
      .field("allocated", &stats.allocated())
      .field("discarded", &stats.discarded())
      .field("freelist", &self.freelist)
      .field("page_size", &self.page_size)
      .field("reserved", &self.reserved)
      .field("magic_version", &self.magic_version)
      .field("version", &(self.format_version as u16))
      .field("read_only", &self.ro)
      .field("unify", &self.unify)
      .finish()
  }
}

impl Clone for LocalSegment<'_> {
  fn clone(&self) -> Self {
    // SAFETY: `self.inner` points to a live `Memory` with refcount >= 1.
    unsafe {
      let memory = self.inner.as_ref();
      let old_size = memory.refs().fetch_add(1, Ordering::Release);
      if old_size > usize::MAX >> 1 {
        super::abort();
      }

      Self {
        ptr: self.ptr,
        allocated_ptr: self.allocated_ptr,
        cap: self.cap,
        inner: self.inner,
        reserved: self.reserved,
        data_offset: self.data_offset,
        flag: self.flag,
        max_retries: self.max_retries,
        unify: self.unify,
        magic_version: self.magic_version,
        format_version: self.format_version,
        effective_page_align_cap: self.effective_page_align_cap,
        ro: self.ro,
        freelist: self.freelist,
        page_size: self.page_size,
        zeroed: self.zeroed,
        _memory: PhantomData,
      }
    }
  }
}

impl From<Memory> for LocalSegment<'_> {
  fn from(memory: Memory) -> Self {
    let ptr = memory.as_mut_ptr();
    let reserved = memory.reserved();
    let freelist = memory.freelist();
    let cap = memory.cap();
    let flag = memory.flag();
    let unify = memory.unify();
    let magic_version = memory.magic_version();
    let format_version = memory.format_version();
    let effective_page_align_cap = memory.effective_page_align_cap();
    let ro = memory.read_only();
    let max_retries = memory.maximum_retries();
    let zeroed = memory.zeroed();
    let data_offset = memory.data_offset() as u32;

    let inner = Box::into_non_null(Box::new(memory));
    let allocated_ptr = Self::project_allocated_ptr(inner);

    Self {
      ptr,
      allocated_ptr,
      cap,
      inner,
      reserved,
      data_offset,
      flag,
      max_retries,
      unify,
      magic_version,
      format_version,
      effective_page_align_cap,
      ro,
      freelist,
      page_size: *PAGE_SIZE,
      zeroed,
      _memory: PhantomData,
    }
  }
}

impl Sealed for LocalSegment<'_> {
  #[cfg(feature = "std")]
  type PathRefCounter = std::rc::Rc<std::path::PathBuf>;

  #[cfg(not(feature = "std"))]
  type PathRefCounter = std::rc::Rc<()>;

  type RefCounter = UnsafeCell<usize>;
  type HeaderV0 = sealed::HeaderV0;
  type HeaderV1 = sealed::HeaderV1;
  type Generation = Cell<u64>;

  #[inline(always)]
  fn generation(&self) -> u64 {
    self.as_ref().generation.load()
  }

  #[inline(always)]
  fn effective_page_align_cap(&self) -> usize {
    self.effective_page_align_cap as usize
  }

  #[inline]
  fn freelist_mode(&self) -> Freelist {
    self.freelist
  }

  #[inline]
  fn try_bump_chunk(&self, size: u32, align: u32, target_chunk_size: u32) -> Option<(u32, u32)> {
    let allocated_cell = self.allocated_cell();
    let allocated = allocated_cell.get();
    let aligned = align_offset_for_base_align(self.ptr, allocated, align)?;
    let min_end = aligned.checked_add(size)?;
    if min_end > self.cap {
      return None;
    }
    let target_end = allocated
      .saturating_add(target_chunk_size)
      .max(min_end)
      .min(self.cap);
    allocated_cell.set(target_end);
    Some((allocated, target_end))
  }

  #[inline]
  fn alloc_aligned_raw(
    &self,
    size: u32,
    align: u32,
    absorb_into_ptr_size: bool,
    zero_payload: bool,
  ) -> Result<Option<Meta>, Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }
    if !align.is_power_of_two() {
      return Err(Error::Layout(LayoutError::InvalidAlignment));
    }
    if self.flag.contains(MemoryFlags::ON_DISK)
      && (align as usize) > self.effective_page_align_cap as usize
    {
      return Err(Error::InsufficientSpace {
        requested: size,
        available: 0,
      });
    }
    if size == 0 {
      return Ok(None);
    }

    if let Some(mut allocated) = self.try_bump_aligned_raw(size, align) {
      allocated.align_to_runtime(align, Some(size));
      if zero_payload {
        // SAFETY: `allocated` is exclusively owned by this reservation.
        unsafe { allocated.clear(self) };
      }
      return Ok(Some(allocated));
    }

    self.alloc_slow_path_raw(size, align, absorb_into_ptr_size, zero_payload)
  }

  #[inline]
  fn try_reclaim_tail(&self, used_end: u32, tail_rem: u32) -> bool {
    if self.ro || tail_rem == 0 {
      return false;
    }
    let Some(memory_end) = used_end.checked_add(tail_rem) else {
      return false;
    };

    let allocated_cell = self.allocated_cell();
    if allocated_cell.get() == memory_end {
      allocated_cell.set(used_end);
      return true;
    }

    if !self.freelist.has_list() {
      return false;
    }

    let min_node_bytes = match self.format_version {
      FormatVersion::V1 => freelist::NODE_V1_SIZE,
      FormatVersion::V0 => SEGMENT_NODE_SIZE as u32 + 1,
    };
    if tail_rem < min_node_bytes {
      return false;
    }

    match self.format_version {
      FormatVersion::V1 => self.with_segregated_index(|idx| {
        freelist::try_reclaim_insert_v1(
          self.ptr,
          self.data_offset,
          self.cap,
          self.flag.contains(MemoryFlags::ON_DISK),
          self.header_v1(),
          idx,
          used_end,
          tail_rem,
        )
      }),
      FormatVersion::V0 => {
        if !self.validate_segment_v0(used_end, tail_rem) {
          return false;
        }
        match self.freelist {
          Freelist::Optimistic => self
            .try_insert_segment_optimistic_v0(used_end, tail_rem)
            .is_ok(),
          Freelist::Pessimistic => self
            .try_insert_segment_pessimistic_v0(used_end, tail_rem)
            .is_ok(),
          Freelist::None | Freelist::Discard => false,
        }
      }
    }
  }
}

impl AsRef<Memory> for LocalSegment<'_> {
  #[inline]
  fn as_ref(&self) -> &Memory {
    // SAFETY: `self.inner` stays valid until the last `LocalSegment` handle drops.
    unsafe { self.inner.as_ref() }
  }
}

impl AnySegment for LocalSegment<'_> {
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  type Path = std::rc::Rc<std::path::PathBuf>;

  #[inline]
  fn reserved_bytes(&self) -> usize {
    self.reserved
  }

  #[inline]
  fn reserved_slice(&self) -> &[u8] {
    if self.reserved == 0 {
      return &[];
    }
    // SAFETY: `[0..self.reserved)` is initialized at arena creation and `self.ptr` is valid.
    unsafe { slice::from_raw_parts(self.ptr, self.reserved) }
  }

  #[inline]
  unsafe fn reserved_slice_mut(&self) -> &mut [u8] {
    if self.reserved == 0 {
      return &mut [];
    }
    assert!(!self.ro, "ARENA is read-only");
    // SAFETY: Caller guarantees exclusive mutable access to `[0..self.reserved)`.
    unsafe { slice::from_raw_parts_mut(self.ptr, self.reserved) }
  }

  #[inline]
  unsafe fn alloc<T>(&self) -> Result<RefMut<'_, T, Self>, Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }
    let size = aligned_bytes_size::<T>(self, 0)?;
    let align_usize = arena::align_of::<T>();
    if self.flag.contains(MemoryFlags::ON_DISK)
      && align_usize > self.effective_page_align_cap as usize
    {
      return Err(Error::InsufficientSpace {
        requested: size,
        available: 0,
      });
    }
    let Ok(align) = u32::try_from(align_usize) else {
      return Err(Error::InsufficientSpace {
        requested: u32::MAX,
        available: self.remaining() as u32,
      });
    };
    if size == 0 {
      return Ok(RefMut::new_zst(self));
    }

    let allocated = self
      .alloc_aligned_raw(size, align, false, self.zeroed)?
      .expect("non-zero allocation returned None");
    // SAFETY: `allocated.ptr_offset` is aligned for `T` and holds `size_of::<T>()` bytes.
    let ptr = unsafe { NonNull::new_unchecked(self.ptr.add(allocated.ptr_offset as usize).cast()) };
    Ok(RefMut::new_in_arena(ptr, allocated, self))
  }

  #[inline]
  fn alloc_aligned_bytes<T>(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }
    let total = aligned_bytes_size::<T>(self, size)?;
    let align_usize = arena::align_of::<T>();
    if self.flag.contains(MemoryFlags::ON_DISK)
      && align_usize > self.effective_page_align_cap as usize
    {
      return Err(Error::InsufficientSpace {
        requested: total,
        available: 0,
      });
    }
    let Ok(align) = u32::try_from(align_usize) else {
      return Err(Error::InsufficientSpace {
        requested: u32::MAX,
        available: self.remaining() as u32,
      });
    };
    if total == 0 {
      return Ok(BytesRefMut::null(self));
    }

    self
      .alloc_aligned_raw(total, align, true, self.zeroed)
      .map(|a| match a {
        None => BytesRefMut::null(self),
        // SAFETY: `allocated` is exclusively owned by the returned `BytesRefMut`.
        Some(allocated) => unsafe {
          BytesRefMut::new(self, allocated, self.freelist == Freelist::Discard)
        },
      })
  }

  #[inline]
  fn alloc_bytes(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error> {
    self
      .alloc_aligned_raw(size, 1, false, self.zeroed)
      .map(|a| match a {
        None => BytesRefMut::null(self),
        // SAFETY: `allocated` is exclusively owned by the returned `BytesRefMut`.
        Some(allocated) => unsafe {
          BytesRefMut::new(self, allocated, self.freelist == Freelist::Discard)
        },
      })
  }

  #[inline]
  fn stats(&self) -> SegmentStats {
    let allocated = self.allocated_cell().get();
    let remaining = self.cap.saturating_sub(allocated);
    let (discarded, freelist_nodes, freelist_bytes, minimum_segment_size) =
      match self.format_version {
        FormatVersion::V1 => {
          let h = self.header_v1();
          let (nodes, bytes) = if self.as_ref().freelist_discarded() {
            (0, 0)
          } else {
            (h.freelist_count.get(), h.freelist_bytes.get())
          };
          (h.discarded.get(), nodes, bytes, h.min_segment_size.get())
        }
        FormatVersion::V0 => {
          let h = self.header_v0();
          let (nodes, bytes) = if self.freelist.has_list() && !self.as_ref().freelist_discarded() {
            self.v0_freelist_stats()
          } else {
            (0, 0)
          };
          (h.discarded.get(), nodes, bytes, h.min_segment_size.get())
        }
      };

    SegmentStats {
      capacity: self.cap,
      data_offset: self.data_offset,
      allocated,
      remaining,
      discarded,
      freelist_nodes,
      freelist_bytes,
      minimum_segment_size,
      format_version: self.format_version,
      read_only: self.ro,
      unify: self.unify,
      on_disk: self.flag.contains(MemoryFlags::ON_DISK),
    }
  }

  #[inline]
  fn allocated(&self) -> usize {
    self.allocated_cell().get() as usize
  }

  #[inline(always)]
  fn raw_mut_ptr(&self) -> *mut u8 {
    self.ptr
  }

  #[inline(always)]
  fn raw_ptr(&self) -> *const u8 {
    self.ptr
  }

  #[inline(always)]
  fn is_ondisk(&self) -> bool {
    self.flag.contains(MemoryFlags::ON_DISK)
  }

  unsafe fn clear(&self) -> Result<(), Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }
    // SAFETY: Caller guarantees quiescence across all clones; `Memory::clear(&self)` resets
    // fields in-place without forming `&mut Memory`, keeping `allocated_ptr` valid on all clones.
    unsafe {
      self.inner.as_ref().clear();
    }
    Ok(())
  }

  #[inline]
  fn data_offset(&self) -> usize {
    self.data_offset as usize
  }

  #[inline]
  unsafe fn dealloc(&self, offset: u32, size: u32) -> bool {
    if self.ro || size == 0 {
      return false;
    }
    let Some(end) = offset.checked_add(size) else {
      return false;
    };

    let allocated_cell = self.allocated_cell();
    if allocated_cell.get() == end {
      allocated_cell.set(offset);
      return true;
    }

    match self.freelist {
      Freelist::None | Freelist::Discard => {
        self.add_discarded(size);
        #[cfg(feature = "tracing")]
        tracing::debug!("discard {size} bytes");
        true
      }
      Freelist::Optimistic | Freelist::Pessimistic => {
        if offset == 0 {
          return false;
        }
        match self.format_version {
          FormatVersion::V1 => {
            let min_keep = self
              .header_v1()
              .min_segment_size
              .get()
              .max(freelist::NODE_V1_SIZE);
            let Some((node_off, lead, total_size)) =
              freelist::check_v1_segment(offset, size, min_keep)
            else {
              self.add_discarded(size);
              #[cfg(feature = "tracing")]
              tracing::debug!("discard {size} bytes");
              return true;
            };
            self.with_segregated_index(|idx| {
              freelist::commit_v1_segment(
                self.ptr,
                self.data_offset,
                self.cap,
                self.flag.contains(MemoryFlags::ON_DISK),
                self.header_v1(),
                idx,
                node_off,
                lead,
                total_size,
              );
            });
            #[cfg(feature = "tracing")]
            tracing::debug!("create segment from {size} bytes at {offset}");
            true
          }
          FormatVersion::V0 => match self.freelist {
            Freelist::Optimistic => self.optimistic_dealloc_v0(offset, size),
            Freelist::Pessimistic => self.pessimistic_dealloc_v0(offset, size),
            Freelist::None | Freelist::Discard => unreachable!(),
          },
        }
      }
    }
  }

  #[inline]
  fn discard_freelist(&self) -> Result<u32, Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }
    Ok(match self.freelist {
      Freelist::None | Freelist::Discard => 0,
      Freelist::Optimistic | Freelist::Pessimistic => self.discard_freelist_in(),
    })
  }

  #[inline]
  fn discarded(&self) -> u32 {
    match self.format_version {
      FormatVersion::V1 => self.header_v1().discarded.get(),
      FormatVersion::V0 => self.header_v0().discarded.get(),
    }
  }

  #[inline]
  fn increase_discarded(&self, size: u32) {
    if self.ro {
      return;
    }
    self.add_discarded(size);
    #[cfg(feature = "tracing")]
    tracing::debug!("discard {size} bytes");
  }

  #[inline]
  fn magic_version(&self) -> u16 {
    self.magic_version
  }

  #[inline]
  fn minimum_segment_size(&self) -> u32 {
    match self.format_version {
      FormatVersion::V1 => self.header_v1().min_segment_size.get(),
      FormatVersion::V0 => self.header_v0().min_segment_size.get(),
    }
  }

  #[inline]
  fn set_minimum_segment_size(&self, size: u32) {
    if self.ro {
      return;
    }
    match self.format_version {
      FormatVersion::V1 => self.header_v1().min_segment_size.set(size),
      FormatVersion::V0 => self.header_v0().min_segment_size.set(size),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn path(&self) -> Option<&Self::Path> {
    self.as_ref().path()
  }

  #[inline]
  unsafe fn offset(&self, ptr: *const u8) -> usize {
    // SAFETY: Caller guarantees `ptr` lies within (or one byte past) `self.ptr..self.ptr + cap`.
    unsafe { ptr.offset_from(self.ptr) as usize }
  }

  #[inline]
  fn page_size(&self) -> usize {
    self.page_size as usize
  }

  #[inline]
  fn read_only(&self) -> bool {
    self.ro
  }

  #[inline]
  fn refs(&self) -> usize {
    *self.as_ref().refs().as_inner_ref()
  }

  #[inline]
  fn remaining(&self) -> usize {
    (self.cap as usize).saturating_sub(self.allocated())
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn remove_on_drop(&self, remove_on_drop: bool) {
    self.as_ref().set_remove_on_drop(remove_on_drop);
  }

  unsafe fn rewind(&self, pos: Position) {
    if self.ro {
      return;
    }

    let data_offset = self.data_offset;
    let cap = self.cap;
    let allocated_cell = self.allocated_cell();
    let allocated = allocated_cell.get();
    let final_offset = match pos {
      Position::Start(offset) => offset.max(data_offset).min(cap),
      Position::Current(offset) => {
        let offset = (allocated as i64).saturating_add(offset);
        if offset <= data_offset as i64 {
          data_offset
        } else if offset >= cap as i64 {
          cap
        } else {
          offset as u32
        }
      }
      Position::End(offset) => match cap.checked_sub(offset) {
        Some(val) => val.max(data_offset),
        None => data_offset,
      },
    };

    let backward = final_offset < allocated;
    let discarded =
      if backward && matches!(self.freelist, Freelist::Optimistic | Freelist::Pessimistic) {
        match self.format_version {
          FormatVersion::V1 => self.with_segregated_index(|idx| {
            freelist::prune_above_v1(
              self.ptr,
              self.data_offset,
              self.cap,
              self.flag.contains(MemoryFlags::ON_DISK),
              self.header_v1(),
              idx,
              final_offset,
            )
          }),
          FormatVersion::V0 => self.prune_freelist_above_v0(final_offset),
        }
      } else {
        0
      };

    if backward && self.zeroed {
      // SAFETY: Caller guarantees exclusive rewind access over `[final_offset..allocated)`.
      unsafe {
        ptr::write_bytes(
          self.ptr.add(final_offset as usize),
          0,
          (allocated - final_offset) as usize,
        );
      }
    }

    allocated_cell.set(final_offset);
    self.add_discarded(discarded);
    if backward {
      self.as_ref().generation.bump();
    }

    #[cfg(feature = "tracing")]
    if discarded > 0 {
      tracing::debug!("discard {discarded} bytes");
    }
    #[cfg(not(feature = "tracing"))]
    let _ = discarded;
  }

  #[inline]
  fn version(&self) -> u16 {
    self.format_version as u16
  }
}

impl<'a> Borrows<'a> for LocalSegment<'a> {}

impl LocalSegment<'_> {
  /// Truncates or grows the arena to `size` bytes, returning an error if read-only,
  /// if sibling clones or owned sub-bumps exist, or if the new capacity is invalid.
  ///
  /// If `size` is smaller than [`allocated`](AnySegment::allocated), the arena is clamped to
  /// `allocated`. After an error the arena is what it was before, but its file can be longer.
  ///
  /// An arena [in a slice](SegmentOptions::in_slice) does not move. It can have as much as there is in the
  /// slice from its start on.
  ///
  /// `Error::Io` has the kind of an error of the system, and not its text. With the feature `memmap`,
  /// [`truncate`](Self::truncate) returns the text too. It names the limit if a lock was refused.
  pub fn try_truncate(&mut self, mut size: usize) -> Result<(), Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }
    let refs = self.refs();
    if refs > 1 {
      return Err(Error::SharedClones { refs });
    }

    let allocated = self.allocated();
    if allocated >= size {
      size = allocated;
    }

    let res = {
      // SAFETY: `self` holds `&mut Self` and verified `refs == 1`, so `Memory` is exclusively owned.
      let memory = unsafe { self.inner.as_mut() };
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      let res = memory.truncate(allocated, size).map_err(|err| {
        let requested = u32::try_from(size).unwrap_or(u32::MAX);
        match err.kind() {
          std::io::ErrorKind::OutOfMemory => Error::OutOfMemory { requested },
          std::io::ErrorKind::InvalidInput => Error::InsufficientSpace {
            requested,
            available: memory.room(),
          },
          kind => Error::Io(kind),
        }
      });
      #[cfg(not(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))]
      let res = memory.truncate(allocated, size);
      self.ptr = memory.as_mut_ptr();
      self.cap = memory.cap();
      res
    };
    self.allocated_ptr = Self::project_allocated_ptr(self.inner);
    res
  }

  /// Truncates or grows the arena to a new capacity.
  ///
  /// If the new capacity is less than the current allocated size, the arena is clamped to the
  /// allocated size. Returns an error if read-only or while sibling clones or owned sub-bumps
  /// exist.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub fn truncate(&mut self, mut size: usize) -> std::io::Result<()> {
    if self.ro {
      return Err(std::io::Error::new(
        std::io::ErrorKind::PermissionDenied,
        "ARENA is read-only",
      ));
    }
    if self.refs() > 1 {
      return Err(std::io::Error::other(
        "cannot truncate arena while clones or owned sub-bumps exist",
      ));
    }

    let allocated = self.allocated();
    if allocated >= size {
      size = allocated;
    }

    let res = {
      // SAFETY: `self` holds `&mut Self` and verified `refs == 1`, so `Memory` is exclusively owned.
      let memory = unsafe { self.inner.as_mut() };
      let res = memory.truncate(allocated, size);
      self.ptr = memory.as_mut_ptr();
      self.cap = memory.cap();
      res
    };
    self.allocated_ptr = Self::project_allocated_ptr(self.inner);
    res
  }

  /// Truncates or grows the arena to a new capacity.
  ///
  /// # Panics
  /// Panics if the arena is read-only, if sibling clones or owned sub-bumps exist, if `size`
  /// exceeds arena limits, or if there is no memory. Prefer [`try_truncate`](Self::try_truncate) for
  /// fallible handling.
  #[cfg(not(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))]
  pub fn truncate(&mut self, size: usize) {
    self.try_truncate(size).expect("cannot truncate arena");
  }

  #[inline]
  fn project_allocated_ptr(inner: NonNull<Memory>) -> NonNull<Cell<u32>> {
    let inner_ptr = inner.as_ptr();
    // SAFETY: `inner_ptr` points to a live heap-allocated `Memory` whose `header_storage`
    // discriminant never changes. `Cell<u32>` is interior-mutable (`UnsafeCell`), so raw
    // projection stays valid across `Memory::clear(&self)` and clones.
    unsafe {
      let ptr: *const Cell<u32> = match &*ptr::addr_of!((*inner_ptr).header_storage) {
        HeaderStorage::UnifiedV0(off) => {
          let base = *ptr::addr_of!((*inner_ptr).ptr);
          let hdr = base.add(*off as usize).cast::<sealed::HeaderV0>();
          ptr::addr_of!((*hdr).allocated)
        }
        HeaderStorage::UnifiedV1(off) => {
          let base = *ptr::addr_of!((*inner_ptr).ptr);
          let hdr = base.add(*off as usize).cast::<sealed::HeaderV1>();
          ptr::addr_of!((*hdr).allocated)
        }
        HeaderStorage::HeapV0(h) => ptr::addr_of!(h.allocated),
        HeaderStorage::HeapV1(h) => ptr::addr_of!(h.allocated),
      };
      NonNull::new_unchecked(ptr.cast_mut())
    }
  }

  #[inline]
  fn allocated_cell(&self) -> &Cell<u32> {
    // SAFETY: `allocated_ptr` points to the live `Cell<u32>` inside `Memory` or its backing.
    unsafe { self.allocated_ptr.as_ref() }
  }

  #[inline]
  fn header_v0(&self) -> &sealed::HeaderV0 {
    self.as_ref().header_v0()
  }

  #[inline]
  fn header_v1(&self) -> &sealed::HeaderV1 {
    self.as_ref().header_v1()
  }

  #[inline]
  fn with_segregated_index<R>(&self, f: impl FnOnce(&mut SegregatedIndex) -> R) -> R {
    let idx = self
      .as_ref()
      .segregated_index
      .as_ref()
      .expect("segregated index missing on writable v1 freelist arena");
    with_cell_mut(idx, f)
  }

  #[inline]
  fn add_discarded(&self, size: u32) {
    if size == 0 {
      return;
    }
    match self.format_version {
      FormatVersion::V1 => {
        let d = &self.header_v1().discarded;
        d.set(d.get().saturating_add(size));
      }
      FormatVersion::V0 => {
        let d = &self.header_v0().discarded;
        d.set(d.get().saturating_add(size));
      }
    }
  }

  #[inline]
  fn try_bump_aligned_raw(&self, size: u32, align: u32) -> Option<Meta> {
    let allocated_cell = self.allocated_cell();
    let offset = allocated_cell.get();
    let want = if align <= 1 {
      offset.checked_add(size).filter(|&want| want <= self.cap)?
    } else {
      aligned_bytes_end_align(self.ptr, offset, size, align, self.cap)?
    };
    allocated_cell.set(want);
    Some(Meta::new(self.ptr, offset, want - offset))
  }

  fn alloc_slow_path_raw(
    &self,
    requested: u32,
    align: u32,
    absorb_into_ptr_size: bool,
    zero_payload: bool,
  ) -> Result<Option<Meta>, Error> {
    if matches!(self.freelist, Freelist::None | Freelist::Discard) {
      return Err(Error::InsufficientSpace {
        requested,
        available: self.remaining() as u32,
      });
    }

    let (allocated, remainder_event) = match self.format_version {
      FormatVersion::V1 => {
        let remaining = self.remaining() as u32;
        let popped = self.with_segregated_index(|idx| {
          freelist::pop_or_merge_v1(
            self.ptr,
            self.data_offset,
            self.cap,
            self.flag.contains(MemoryFlags::ON_DISK),
            self.freelist,
            remaining,
            self.header_v1(),
            idx,
            requested,
            align,
            absorb_into_ptr_size,
          )
        });
        match popped {
          Ok((meta, _steps)) => (meta, None),
          Err(err) => {
            // The merge pass may have moved the end of the arena.
            let mut bumped = self.try_bump_aligned_raw(requested, align).ok_or(err)?;
            bumped.align_to_runtime(align, Some(requested));
            (bumped, None)
          }
        }
      }
      FormatVersion::V0 => {
        let (mut meta, event) = match self.freelist {
          Freelist::Optimistic => self.alloc_slow_path_optimistic_v0(requested, align)?,
          Freelist::Pessimistic => self.alloc_slow_path_pessimistic_v0(requested, align)?,
          Freelist::None | Freelist::Discard => unreachable!(),
        };
        meta.align_to_runtime(
          align,
          if absorb_into_ptr_size {
            None
          } else {
            Some(requested)
          },
        );
        (meta, event)
      }
    };

    if zero_payload {
      // SAFETY: The unlinked segment belongs exclusively to this allocation.
      unsafe { allocated.clear(self) };
    }

    #[cfg(feature = "tracing")]
    {
      if let Some(trace) = remainder_event {
        tracing::debug!(
          "create segment node ({} bytes) at {}, next segment {}",
          trace.data_size,
          trace.ptr_offset,
          trace.next_node_offset
        );
      }
      tracing::debug!(
        "allocate {} bytes at offset {} from segment",
        allocated.ptr_size,
        allocated.ptr_offset
      );
    }
    #[cfg(not(feature = "tracing"))]
    let _ = remainder_event;

    Ok(Some(allocated))
  }

  fn v0_freelist_stats(&self) -> (u32, u32) {
    let mut nodes = 0u32;
    let mut bytes = 0u32;
    let mut offset = decode_segment_node(self.header_v0().sentinel.get()).1;
    while offset != SENTINEL_SEGMENT_NODE_OFFSET {
      let (size, next) = decode_segment_node(self.get_segment_node(offset).get());
      if size != REMOVED_SEGMENT_NODE {
        nodes = nodes.saturating_add(1);
        bytes = bytes.saturating_add(size);
      }
      offset = next;
    }
    (nodes, bytes)
  }

  #[inline]
  fn find_position_v0(&self, val: u32, check: impl Fn(u32, u32) -> bool) -> (u64, &Cell<u64>) {
    let header = self.header_v0();
    let mut current: &Cell<u64> = &header.sentinel;
    let mut current_node = current.get();
    let (mut current_node_size, mut next_offset) = decode_segment_node(current_node);

    loop {
      if next_offset == SENTINEL_SEGMENT_NODE_OFFSET {
        return (current_node, current);
      }

      let next = self.get_segment_node(next_offset);
      let next_node = next.get();
      let (next_node_size, next_next_offset) = decode_segment_node(next_node);

      if next_node_size == REMOVED_SEGMENT_NODE {
        current_node = encode_segment_node(current_node_size, next_next_offset);
        current.set(current_node);
        next_offset = next_next_offset;
        continue;
      }

      if check(val, next_node_size) {
        return (current_node, current);
      }

      current = next;
      current_node = next_node;
      current_node_size = next_node_size;
      next_offset = next_next_offset;
    }
  }

  #[inline]
  #[allow(clippy::type_complexity)]
  fn find_prev_and_next_v0(
    &self,
    check: impl Fn(u32, u32) -> bool,
  ) -> Option<((u64, &Cell<u64>), (u64, &Cell<u64>))> {
    let header = self.header_v0();
    let mut current: &Cell<u64> = &header.sentinel;
    let mut current_node = current.get();
    let (mut current_node_size, mut next_offset) = decode_segment_node(current_node);

    loop {
      if next_offset == SENTINEL_SEGMENT_NODE_OFFSET {
        return None;
      }

      let next = self.get_segment_node(next_offset);
      let next_node = next.get();
      let (next_node_size, next_next_offset) = decode_segment_node(next_node);

      if next_node_size == REMOVED_SEGMENT_NODE {
        current_node = encode_segment_node(current_node_size, next_next_offset);
        current.set(current_node);
        next_offset = next_next_offset;
        continue;
      }

      if check(next_offset, next_node_size) {
        return Some(((current_node, current), (next_node, next)));
      }

      current = next;
      current_node = next_node;
      current_node_size = next_node_size;
      next_offset = next_next_offset;
    }
  }

  #[inline]
  fn try_insert_segment_optimistic_v0(&self, offset: u32, size: u32) -> Result<SegmentTrace, u32> {
    let mut segment_node = self.try_new_segment_v0(offset, size)?;
    loop {
      let (current_node_val, current) =
        self.find_position_v0(segment_node.data_size, |val, next_size| val >= next_size);
      let (node_size, next_node_offset) = decode_segment_node(current_node_val);
      if segment_node.ptr_offset == next_node_offset {
        continue;
      }
      segment_node.update_next_node(next_node_offset);
      current.set(encode_segment_node(node_size, segment_node.ptr_offset));
      self.add_discarded(segment_node.data_offset - offset);
      return Ok(SegmentTrace {
        #[cfg(feature = "tracing")]
        data_size: segment_node.data_size,
        #[cfg(feature = "tracing")]
        ptr_offset: segment_node.ptr_offset,
        #[cfg(feature = "tracing")]
        next_node_offset,
      });
    }
  }

  #[inline]
  fn optimistic_dealloc_v0(&self, offset: u32, size: u32) -> bool {
    match self.try_insert_segment_optimistic_v0(offset, size) {
      Ok(trace) => {
        #[cfg(feature = "tracing")]
        tracing::debug!(
          "create segment node ({} bytes) at {}, next segment {}",
          trace.data_size,
          trace.ptr_offset,
          trace.next_node_offset
        );
        #[cfg(not(feature = "tracing"))]
        let _ = trace;
        true
      }
      Err(discarded) => {
        #[cfg(feature = "tracing")]
        if discarded > 0 {
          tracing::debug!("discard {discarded} bytes");
        }
        discarded > 0
      }
    }
  }

  #[inline]
  fn try_insert_segment_pessimistic_v0(&self, offset: u32, size: u32) -> Result<SegmentTrace, u32> {
    let mut segment_node = self.try_new_segment_v0(offset, size)?;
    let (current_node_val, current) =
      self.find_position_v0(segment_node.data_size, |val, next_size| val <= next_size);
    let (node_size, next_node_offset) = decode_segment_node(current_node_val);
    segment_node.update_next_node(next_node_offset);
    current.set(encode_segment_node(node_size, segment_node.ptr_offset));
    self.add_discarded(segment_node.data_offset - offset);
    Ok(SegmentTrace {
      #[cfg(feature = "tracing")]
      data_size: segment_node.data_size,
      #[cfg(feature = "tracing")]
      ptr_offset: segment_node.ptr_offset,
      #[cfg(feature = "tracing")]
      next_node_offset,
    })
  }

  #[inline]
  fn pessimistic_dealloc_v0(&self, offset: u32, size: u32) -> bool {
    match self.try_insert_segment_pessimistic_v0(offset, size) {
      Ok(trace) => {
        #[cfg(feature = "tracing")]
        tracing::debug!(
          "create segment node ({} bytes) at {}, next segment {}",
          trace.data_size,
          trace.ptr_offset,
          trace.next_node_offset
        );
        #[cfg(not(feature = "tracing"))]
        let _ = trace;
        true
      }
      Err(discarded) => {
        #[cfg(feature = "tracing")]
        if discarded > 0 {
          tracing::debug!("discard {discarded} bytes");
        }
        discarded > 0
      }
    }
  }

  #[inline]
  fn alloc_slow_path_pessimistic_v0(
    &self,
    requested: u32,
    align: u32,
  ) -> Result<(Meta, Option<SegmentTrace>), Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }

    let Some(((prev_node_val, prev_node), (next_node_val, _))) =
      self.find_prev_and_next_v0(|offset, available| {
        aligned_segment_size_align(
          self.ptr,
          offset + SEGMENT_NODE_SIZE as u32,
          align,
          requested,
        )
        .is_some_and(|needed| needed <= available)
      })
    else {
      return Err(Error::InsufficientSpace {
        requested,
        available: self.remaining() as u32,
      });
    };

    let (prev_node_size, next_node_offset) = decode_segment_node(prev_node_val);
    let (next_node_size, next_next_node_offset) = decode_segment_node(next_node_val);

    // SAFETY: `next_node_offset` came from a validated free-list node.
    let segment_node = unsafe { SegmentV0::from_offset(self, next_node_offset, next_node_size) };
    let needed =
      aligned_segment_size_align(self.ptr, segment_node.data_offset, align, requested).unwrap();
    let remaining = next_node_size - needed;

    prev_node.set(encode_segment_node(prev_node_size, next_next_node_offset));

    let mut memory_size = next_node_size;
    let data_end_offset = segment_node.data_offset + needed;
    let mut remainder_event = None;
    if self.validate_segment_v0(data_end_offset, remaining) {
      memory_size -= remaining;
      if let Ok(event) = self.try_insert_segment_pessimistic_v0(data_end_offset, remaining) {
        remainder_event = Some(event);
      }
    }

    let mut allocated = Meta::new(self.ptr, segment_node.data_offset, memory_size);
    allocated.ptr_size = needed;
    Ok((allocated, remainder_event))
  }

  #[inline]
  fn alloc_slow_path_optimistic_v0(
    &self,
    requested: u32,
    align: u32,
  ) -> Result<(Meta, Option<SegmentTrace>), Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }

    let header = self.header_v0();
    let mut current: &Cell<u64> = &header.sentinel;
    let (mut current_node_size, mut next_offset) = decode_segment_node(current.get());
    let mut first_miss: Option<(u32, u32)> = None;

    let (node_offset, node_size, next_next_offset, needed) = loop {
      if next_offset == SENTINEL_SEGMENT_NODE_OFFSET {
        return Err(match first_miss {
          Some((req, available)) => Error::InsufficientSpace {
            requested: req,
            available,
          },
          None => Error::InsufficientSpace {
            requested,
            available: self.remaining() as u32,
          },
        });
      }

      let next = self.get_segment_node(next_offset);
      let (next_node_size, next_next_offset) = decode_segment_node(next.get());

      if next_node_size == REMOVED_SEGMENT_NODE {
        current.set(encode_segment_node(current_node_size, next_next_offset));
        next_offset = next_next_offset;
        continue;
      }

      let data_offset = next_offset + SEGMENT_NODE_SIZE as u32;
      let needed = aligned_segment_size_align(self.ptr, data_offset, align, requested);
      if next_node_size < requested {
        let (req, available) = first_miss.unwrap_or((needed.unwrap_or(requested), next_node_size));
        return Err(Error::InsufficientSpace {
          requested: req,
          available,
        });
      }
      if let Some(needed) = needed
        && needed <= next_node_size
      {
        break (next_offset, next_node_size, next_next_offset, needed);
      }

      first_miss.get_or_insert((needed.unwrap_or(requested), next_node_size));
      current = next;
      current_node_size = next_node_size;
      next_offset = next_next_offset;
    };

    let remaining = node_size - needed;
    // SAFETY: `node_offset` came from a validated free-list node.
    let segment_node = unsafe { SegmentV0::from_offset(self, node_offset, node_size) };
    current.set(encode_segment_node(current_node_size, next_next_offset));

    let mut memory_size = node_size;
    let data_end_offset = segment_node.data_offset + needed;
    let mut remainder_event = None;
    if self.validate_segment_v0(data_end_offset, remaining) {
      memory_size -= remaining;
      if let Ok(event) = self.try_insert_segment_optimistic_v0(data_end_offset, remaining) {
        remainder_event = Some(event);
      }
    }

    let mut allocated = Meta::new(self.ptr, segment_node.data_offset, memory_size);
    allocated.ptr_size = needed;
    Ok((allocated, remainder_event))
  }

  fn prune_freelist_above_v0(&self, limit: u32) -> u32 {
    let mut discarded = 0u32;
    let header = self.header_v0();
    let mut current: &Cell<u64> = &header.sentinel;
    let (mut current_node_size, mut next_offset) = decode_segment_node(current.get());

    while next_offset != SENTINEL_SEGMENT_NODE_OFFSET {
      let next = self.get_segment_node(next_offset);
      let (next_node_size, next_next_offset) = decode_segment_node(next.get());

      if next_node_size == REMOVED_SEGMENT_NODE {
        current.set(encode_segment_node(current_node_size, next_next_offset));
        next_offset = next_next_offset;
        continue;
      }

      let data_offset = next_offset + SEGMENT_NODE_SIZE as u32;
      let node_end = data_offset + next_node_size;
      if node_end > limit {
        current.set(encode_segment_node(current_node_size, next_next_offset));
        if limit > data_offset {
          discarded = discarded.saturating_add(limit - data_offset);
        }
        next_offset = next_next_offset;
      } else {
        current = next;
        current_node_size = next_node_size;
        next_offset = next_next_offset;
      }
    }

    discarded
  }

  #[inline]
  fn discard_freelist_in(&self) -> u32 {
    let discarded = match self.format_version {
      FormatVersion::V1 => self.with_segregated_index(|idx| {
        freelist::discard_freelist_v1(
          self.flag.contains(MemoryFlags::ON_DISK),
          self.header_v1(),
          idx,
        )
      }),
      FormatVersion::V0 => {
        let mut discarded = 0u32;
        let header = self.header_v0();
        let (sentinel_size, mut offset) = decode_segment_node(header.sentinel.get());
        if offset != SENTINEL_SEGMENT_NODE_OFFSET {
          while offset != SENTINEL_SEGMENT_NODE_OFFSET {
            let node = self.get_segment_node(offset);
            let (node_size, next_offset) = decode_segment_node(node.get());
            discarded = discarded.saturating_add(node_size);
            offset = next_offset;
          }
          header.sentinel.set(encode_segment_node(
            sentinel_size,
            SENTINEL_SEGMENT_NODE_OFFSET,
          ));
        }
        self.add_discarded(discarded);
        discarded
      }
    };
    #[cfg(feature = "tracing")]
    tracing::debug!("discard {discarded} bytes");
    discarded
  }

  #[inline]
  fn validate_segment_v0(&self, offset: u32, size: u32) -> bool {
    if offset == 0 || size <= SEGMENT_NODE_SIZE as u32 {
      return false;
    }
    let Some(aligned_offset) = checked_align_up_8(offset) else {
      return false;
    };
    let padding = aligned_offset - offset;
    let Some(overhead) = padding.checked_add(SEGMENT_NODE_SIZE as u32) else {
      return false;
    };
    if overhead >= size {
      return false;
    }
    (size - overhead) >= self.header_v0().min_segment_size.get()
  }

  #[inline]
  fn try_new_segment_v0(&self, offset: u32, size: u32) -> Result<SegmentV0<'_>, u32> {
    if offset == 0 || size == 0 {
      return Err(0);
    }
    if size <= SEGMENT_NODE_SIZE as u32 {
      self.add_discarded(size);
      return Err(size);
    }
    let Some(aligned_offset) = checked_align_up_8(offset) else {
      self.add_discarded(size);
      return Err(size);
    };
    let padding = aligned_offset - offset;
    let Some(overhead) = padding.checked_add(SEGMENT_NODE_SIZE as u32) else {
      self.add_discarded(size);
      return Err(size);
    };
    if overhead >= size {
      self.add_discarded(size);
      return Err(size);
    }
    let available_bytes = size - overhead;
    if available_bytes < self.header_v0().min_segment_size.get() {
      self.add_discarded(size);
      return Err(size);
    }
    Ok(SegmentV0 {
      arena: self,
      ptr_offset: aligned_offset,
      data_offset: aligned_offset + SEGMENT_NODE_SIZE as u32,
      data_size: available_bytes,
    })
  }

  #[inline]
  fn segment_node_ptr(&self, offset: u32) -> *mut SegmentNode {
    let off = offset as usize;
    assert!(
      off >= self.data_offset as usize
        && off.is_multiple_of(arena::align_of::<SegmentNode>())
        && off
          .checked_add(SEGMENT_NODE_SIZE)
          .is_some_and(|end| end <= self.cap as usize)
    );
    // SAFETY: Bounds and 8-byte alignment checked above.
    unsafe { self.ptr.add(off).cast::<SegmentNode>() }
  }

  #[inline]
  fn get_segment_node(&self, offset: u32) -> &Cell<u64> {
    // SAFETY: Checked offset refers to an initialized free-list node.
    unsafe { &*self.segment_node_ptr(offset) }
  }

  #[cfg(test)]
  #[cfg(feature = "std")]
  #[allow(dead_code)]
  pub(super) fn print_segment_list(&self) {
    match self.format_version {
      FormatVersion::V0 => {
        let mut offset = decode_segment_node(self.header_v0().sentinel.get()).1;
        while offset != SENTINEL_SEGMENT_NODE_OFFSET {
          let (size, next) = decode_segment_node(self.get_segment_node(offset).get());
          std::println!("node_size: {size}, next_node_offset: {next}");
          offset = next;
        }
      }
      FormatVersion::V1 => {
        let mut cur = self.header_v1().all_free_head.get();
        while cur != SENTINEL_SEGMENT_NODE_OFFSET {
          // SAFETY: Validated node offset inside `self.ptr..self.ptr + cap`.
          let node = unsafe { ptr::read(self.ptr.add(cur as usize).cast::<freelist::NodeV1>()) };
          std::println!(
            "node_size: {}, next_node_offset: {}",
            node.total_size,
            node.next_all
          );
          cur = node.next_all;
        }
      }
    }
  }
}

#[cfg(feature = "allocator_api2")]
#[cfg_attr(docsrs, doc(cfg(feature = "allocator_api2")))]
unsafe impl allocator_api2::alloc::Allocator for LocalSegment<'_> {
  impl_core_allocator!(LocalSegment<'_>, allocator_api2::alloc);
}

/// The last handle lets go of the memory. An arena that is kept in a file is written to it, but an
/// error of that is lost: `AnySegment::close` reports it.
impl Drop for LocalSegment<'_> {
  fn drop(&mut self) {
    // SAFETY: Reference-counted teardown of the shared `Memory` allocation.
    unsafe {
      let memory_ptr = self.inner.as_ptr();
      let memory = &*memory_ptr;
      if memory.refs().fetch_sub(1, Ordering::Release) != 1 {
        return;
      }
      let mut memory = Box::from_raw(memory_ptr);
      memory.unmount();
    }
  }
}

#[cfg(test)]
mod tests;
