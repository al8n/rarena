use core::{
  arena::{self, MaybeUninit},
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
  sealed::{GenerationCounter, HeaderV0Ops, HeaderV1Ops, Sealed},
  *,
};

#[cfg(feature = "std")]
type Memory = super::memory::Memory<
  AtomicUsize,
  std::sync::Arc<std::path::PathBuf>,
  sealed::HeaderV0,
  sealed::HeaderV1,
  crossbeam_utils::CachePadded<AtomicU64>,
>;

#[cfg(not(feature = "std"))]
type Memory = super::memory::Memory<
  AtomicUsize,
  std::sync::Arc<()>,
  sealed::HeaderV0,
  sealed::HeaderV1,
  crossbeam_utils::CachePadded<AtomicU64>,
>;

const SEGMENT_NODE_SIZE: usize = arena::size_of::<SegmentNode>();
const REMOVED_SEGMENT_NODE: u32 = 0;

mod sealed {
  use super::*;

  #[derive(Debug)]
  #[repr(C, align(8))]
  pub struct HeaderV0 {
    pub(super) sentinel: SegmentNode,
    pub(super) allocated: AtomicU32,
    pub(super) min_segment_size: AtomicU32,
    pub(super) discarded: AtomicU32,
    #[cfg(not(all(loom, test)))]
    _pad: [u8; 4],
  }

  #[derive(Debug)]
  #[repr(C, align(8))]
  pub struct HeaderV1 {
    pub(super) allocated: AtomicU32,
    pub(super) min_segment_size: AtomicU32,
    pub(super) discarded: AtomicU32,
    pub(super) all_free_head: AtomicU32,
    pub(super) freelist_count: AtomicU32,
    pub(super) freelist_bytes: AtomicU32,
    pub(super) state_flags: AtomicU32,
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
        allocated: AtomicU32::new(data_offset),
        min_segment_size: AtomicU32::new(min_segment_size),
        discarded: AtomicU32::new(0),
        #[cfg(not(all(loom, test)))]
        _pad: [0; 4],
      }
    }

    #[inline]
    fn load_allocated(&self) -> u32 {
      self.allocated.load(Ordering::Acquire)
    }

    #[inline]
    fn load_min_segment_size(&self) -> u32 {
      self.min_segment_size.load(Ordering::Acquire)
    }

    #[inline]
    fn reset_in_place(&self, data_offset: u32, min_segment_size: u32) {
      self.sentinel.store(
        encode_segment_node(SENTINEL_SEGMENT_NODE_SIZE, SENTINEL_SEGMENT_NODE_OFFSET),
        Ordering::Release,
      );
      self.allocated.store(data_offset, Ordering::Release);
      self
        .min_segment_size
        .store(min_segment_size, Ordering::Release);
      self.discarded.store(0, Ordering::Release);
    }

    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[inline]
    fn discard_freelist_in_place(&self) {
      self.sentinel.store(
        encode_segment_node(SENTINEL_SEGMENT_NODE_SIZE, SENTINEL_SEGMENT_NODE_OFFSET),
        Ordering::Release,
      );
    }

    #[cfg(all(loom, test))]
    #[inline]
    fn loom_snapshot(&self) -> (u64, u32) {
      (
        self.sentinel.load(Ordering::Acquire),
        self.allocated.load(Ordering::Acquire),
      )
    }
  }

  impl HeaderV1Ops for HeaderV1 {
    #[inline]
    fn new(data_offset: u32, min_segment_size: u32, page_alignment_cap: u32) -> Self {
      Self {
        allocated: AtomicU32::new(data_offset),
        min_segment_size: AtomicU32::new(min_segment_size),
        discarded: AtomicU32::new(0),
        all_free_head: AtomicU32::new(SENTINEL_SEGMENT_NODE_OFFSET),
        freelist_count: AtomicU32::new(0),
        freelist_bytes: AtomicU32::new(0),
        state_flags: AtomicU32::new(0),
        header_size: arena::size_of::<Self>() as u32,
        data_offset,
        page_alignment_cap,
        reserved_zero: [0; 8],
      }
    }

    #[inline]
    fn load_allocated(&self) -> u32 {
      self.allocated.load(Ordering::Acquire)
    }

    #[inline]
    fn load_min_segment_size(&self) -> u32 {
      self.min_segment_size.load(Ordering::Acquire)
    }

    #[inline]
    fn reset_in_place(&self, data_offset: u32, min_segment_size: u32) {
      self.allocated.store(data_offset, Ordering::Release);
      self
        .min_segment_size
        .store(min_segment_size, Ordering::Release);
      self.discarded.store(0, Ordering::Release);
      self
        .all_free_head
        .store(SENTINEL_SEGMENT_NODE_OFFSET, Ordering::Release);
      self.freelist_count.store(0, Ordering::Release);
      self.freelist_bytes.store(0, Ordering::Release);
      self.state_flags.store(0, Ordering::Release);
    }

    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[inline]
    fn discard_freelist_in_place(&self) {
      self
        .all_free_head
        .store(SENTINEL_SEGMENT_NODE_OFFSET, Ordering::Release);
      self.freelist_count.store(0, Ordering::Release);
      self.freelist_bytes.store(0, Ordering::Release);
      self.state_flags.store(0, Ordering::Release);
    }

    #[cfg(all(loom, test))]
    #[inline]
    fn loom_snapshot(&self) -> (u32, u32, u32, u32, u32, u32, u32, u32, [u8; 8]) {
      (
        self.allocated.load(Ordering::Acquire),
        self.all_free_head.load(Ordering::Acquire),
        self.freelist_count.load(Ordering::Acquire),
        self.freelist_bytes.load(Ordering::Acquire),
        self.state_flags.load(Ordering::Acquire),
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
      self.min_segment_size.load(Ordering::Acquire)
    }

    #[inline]
    fn add_discarded(&self, size: u32) {
      saturating_add_atomic(&self.discarded, size);
    }

    #[inline]
    fn load_all_free_head(&self) -> u32 {
      self.all_free_head.load(Ordering::Acquire)
    }

    #[inline]
    fn store_all_free_head(&self, head: u32) {
      self.all_free_head.store(head, Ordering::Release);
    }

    #[inline]
    fn load_freelist_count(&self) -> u32 {
      self.freelist_count.load(Ordering::Acquire)
    }

    #[inline]
    fn store_freelist_count(&self, count: u32) {
      self.freelist_count.store(count, Ordering::Release);
    }

    #[inline]
    fn load_freelist_bytes(&self) -> u32 {
      self.freelist_bytes.load(Ordering::Acquire)
    }

    #[inline]
    fn store_freelist_bytes(&self, bytes: u32) {
      self.freelist_bytes.store(bytes, Ordering::Release);
    }

    #[inline]
    fn set_dirty_freelist(&self) {
      self
        .state_flags
        .fetch_or(DIRTY_FREELIST_FLAG, Ordering::AcqRel);
    }

    #[inline]
    fn clear_dirty_freelist(&self) {
      self
        .state_flags
        .fetch_and(!DIRTY_FREELIST_FLAG, Ordering::AcqRel);
    }

    #[inline]
    fn try_release_tail(&self, start: u32, end: u32) -> bool {
      self
        .allocated
        .compare_exchange(end, start, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
    }
  }
}

#[inline]
fn saturating_add_atomic(counter: &AtomicU32, size: u32) {
  if size == 0 {
    return;
  }
  let mut cur = counter.load(Ordering::Relaxed);
  loop {
    let next = cur.saturating_add(size);
    if next == cur {
      return;
    }
    match counter.compare_exchange_weak(cur, next, Ordering::Release, Ordering::Relaxed) {
      Ok(_) => return,
      Err(actual) => cur = actual,
    }
  }
}

#[repr(transparent)]
struct SegmentNode {
  size_and_next: AtomicU64,
}

impl fmt::Debug for SegmentNode {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let (size, next) = decode_segment_node(self.size_and_next.load(Ordering::Acquire));
    f.debug_struct("SegmentNode")
      .field("size", &size)
      .field("next", &next)
      .finish()
  }
}

impl core::ops::Deref for SegmentNode {
  type Target = AtomicU64;

  #[inline]
  fn deref(&self) -> &Self::Target {
    &self.size_and_next
  }
}

impl SegmentNode {
  #[inline]
  fn sentinel() -> Self {
    Self {
      size_and_next: AtomicU64::new(encode_segment_node(
        SENTINEL_SEGMENT_NODE_SIZE,
        SENTINEL_SEGMENT_NODE_OFFSET,
      )),
    }
  }
}

struct SegmentV0 {
  ptr_offset: u32,
  data_size: u32,
  overhead: u32,
}

struct Link<'a> {
  node: &'a AtomicU64,
  size: u32,
  next: u32,
}

impl<'a> Link<'a> {
  #[inline]
  fn load(node: &'a AtomicU64) -> Self {
    let (size, next) = decode_segment_node(node.load(Ordering::Acquire));
    Self { node, size, next }
  }

  #[inline]
  fn set_next(&mut self, next: u32) {
    self
      .node
      .store(encode_segment_node(self.size, next), Ordering::Release);
    self.next = next;
  }
}

struct FreelistGuard<'a> {
  arena: &'a Segment<'a>,
}

impl Drop for FreelistGuard<'_> {
  fn drop(&mut self) {
    self
      .arena
      .as_ref()
      .freelist_locked
      .store(false, Ordering::Release);
  }
}

/// A concurrent arena with lock-free bump allocation. A process-local guard
/// serializes free-list operations across clones of this arena.
///
/// `'a` is how long its memory is there. An arena that has memory of its own is an `Segment<'static>`,
/// and this is what to write as the type of a field. One [in a slice](SegmentOptions::in_slice) lives no
/// longer than the borrow of the slice, and neither does what holds a handle to it.
pub struct Segment<'a> {
  ptr: *mut u8,
  allocated_ptr: NonNull<AtomicU32>,
  data_offset: u32,
  reserved: usize,
  flag: MemoryFlags,
  max_retries: u8,
  inner: NonNull<Memory>,
  unify: bool,
  magic_version: u16,
  format_version: FormatVersion,
  effective_page_align_cap: u32,
  ro: bool,
  cap: u32,
  freelist: Freelist,
  page_size: u32,
  zeroed: bool,
  _memory: PhantomData<&'a mut [MaybeUninit<u8>]>,
}

impl fmt::Debug for Segment<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let stats = self.stats();
    f.debug_struct("Segment")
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

impl Clone for Segment<'_> {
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
        data_offset: self.data_offset,
        reserved: self.reserved,
        flag: self.flag,
        max_retries: self.max_retries,
        inner: self.inner,
        unify: self.unify,
        magic_version: self.magic_version,
        format_version: self.format_version,
        effective_page_align_cap: self.effective_page_align_cap,
        ro: self.ro,
        cap: self.cap,
        freelist: self.freelist,
        page_size: self.page_size,
        zeroed: self.zeroed,
        _memory: PhantomData,
      }
    }
  }
}

impl From<Memory> for Segment<'_> {
  fn from(memory: Memory) -> Self {
    let ptr = memory.as_mut_ptr();
    let freelist = memory.freelist();
    let reserved = memory.reserved();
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
      data_offset,
      reserved,
      flag,
      max_retries,
      inner,
      unify,
      magic_version,
      format_version,
      effective_page_align_cap,
      ro,
      cap,
      freelist,
      page_size: *PAGE_SIZE,
      zeroed,
      _memory: PhantomData,
    }
  }
}

impl Sealed for Segment<'_> {
  #[cfg(feature = "std")]
  type PathRefCounter = std::sync::Arc<std::path::PathBuf>;

  #[cfg(not(feature = "std"))]
  type PathRefCounter = std::sync::Arc<()>;

  type RefCounter = AtomicUsize;
  type HeaderV0 = sealed::HeaderV0;
  type HeaderV1 = sealed::HeaderV1;
  type Generation = crossbeam_utils::CachePadded<AtomicU64>;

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
    let allocated_atom = self.allocated_atomic();
    let mut allocated = allocated_atom.load(Ordering::Acquire);
    loop {
      let aligned = align_offset_for_base_align(self.ptr, allocated, align)?;
      let min_end = aligned.checked_add(size)?;
      if min_end > self.cap {
        return None;
      }
      let target_end = allocated
        .saturating_add(target_chunk_size)
        .max(min_end)
        .min(self.cap);
      match allocated_atom.compare_exchange_weak(
        allocated,
        target_end,
        Ordering::AcqRel,
        Ordering::Acquire,
      ) {
        Ok(start) => return Some((start, target_end)),
        Err(actual) => allocated = actual,
      }
    }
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
        // SAFETY: `allocated` is exclusively owned after bump CAS.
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

    let allocated_atom = self.allocated_atomic();
    if allocated_atom
      .compare_exchange(memory_end, used_end, Ordering::Release, Ordering::Relaxed)
      .is_ok()
    {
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

    let mut guard = self.lock_freelist();
    if allocated_atom
      .compare_exchange(memory_end, used_end, Ordering::AcqRel, Ordering::Acquire)
      .is_ok()
    {
      drop(guard);
      return true;
    }

    let reclaimed = match self.format_version {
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
        if let Some(seg) = self.try_new_segment_v0(used_end, tail_rem) {
          guard.insert_segment_v0(seg);
          true
        } else {
          false
        }
      }
    };
    drop(guard);
    reclaimed
  }
}

impl AsRef<Memory> for Segment<'_> {
  #[inline]
  fn as_ref(&self) -> &Memory {
    // SAFETY: `self.inner` stays valid until the last `Segment` handle drops.
    unsafe { self.inner.as_ref() }
  }
}

impl AnySegment for Segment<'_> {
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  type Path = std::sync::Arc<std::path::PathBuf>;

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
    let _guard = (!self.ro).then(|| self.lock_freelist());
    let allocated = self.allocated_atomic().load(Ordering::Acquire);
    let remaining = self.cap.saturating_sub(allocated);
    let (discarded, freelist_nodes, freelist_bytes, minimum_segment_size) =
      match self.format_version {
        FormatVersion::V1 => {
          let h = self.header_v1();
          let discarded = h.discarded.load(Ordering::Acquire);
          let min_seg = h.min_segment_size.load(Ordering::Acquire);
          let (nodes, bytes) = if self.as_ref().freelist_discarded() {
            (0, 0)
          } else {
            (
              h.freelist_count.load(Ordering::Acquire),
              h.freelist_bytes.load(Ordering::Acquire),
            )
          };
          (discarded, nodes, bytes, min_seg)
        }
        FormatVersion::V0 => {
          let h = self.header_v0();
          let discarded = h.discarded.load(Ordering::Acquire);
          let min_seg = h.min_segment_size.load(Ordering::Acquire);
          let (nodes, bytes) = if self.freelist.has_list() && !self.as_ref().freelist_discarded() {
            self.v0_freelist_stats_locked()
          } else {
            (0, 0)
          };
          (discarded, nodes, bytes, min_seg)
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
    self.allocated_atomic().load(Ordering::Acquire) as usize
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
    // SAFETY: Caller guarantees quiescence across all handles; `Memory::clear(&self)` resets
    // fields in-place without forming `&mut Memory`, keeping `allocated_ptr` valid on all clones.
    unsafe {
      self.inner.as_ref().clear();
    }
    Ok(())
  }

  #[inline]
  unsafe fn dealloc(&self, offset: u32, size: u32) -> bool {
    if self.ro || size == 0 {
      return false;
    }
    let Some(end) = offset.checked_add(size) else {
      return false;
    };

    let allocated_atom = self.allocated_atomic();
    if allocated_atom
      .compare_exchange(end, offset, Ordering::Release, Ordering::Relaxed)
      .is_ok()
    {
      return true;
    }

    match self.freelist {
      Freelist::None | Freelist::Discard => {
        let guard = self.lock_freelist();
        if allocated_atom
          .compare_exchange(end, offset, Ordering::AcqRel, Ordering::Acquire)
          .is_ok()
        {
          drop(guard);
          return true;
        }
        self.add_discarded(size);
        drop(guard);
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
            let guard = self.lock_freelist();
            let min_keep = self
              .header_v1()
              .min_segment_size
              .load(Ordering::Acquire)
              .max(freelist::NODE_V1_SIZE);
            // Sample segment eligibility before retrying the tail CAS so observing a raised
            // minimum_segment_size synchronizes with any preceding tail rollback.
            let candidate = freelist::check_v1_segment(offset, size, min_keep);
            if allocated_atom
              .compare_exchange(end, offset, Ordering::AcqRel, Ordering::Acquire)
              .is_ok()
            {
              drop(guard);
              return true;
            }
            let Some((node_off, lead, total_size)) = candidate else {
              self.add_discarded(size);
              drop(guard);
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
            drop(guard);
            #[cfg(feature = "tracing")]
            tracing::debug!("create segment from {size} bytes at {offset}");
            true
          }
          FormatVersion::V0 => {
            let mut guard = self.lock_freelist();
            let segment = self.try_new_segment_v0(offset, size);
            if allocated_atom
              .compare_exchange(end, offset, Ordering::AcqRel, Ordering::Acquire)
              .is_ok()
            {
              drop(guard);
              return true;
            }
            let Some(segment) = segment else {
              self.add_discarded(size);
              drop(guard);
              #[cfg(feature = "tracing")]
              tracing::debug!("discard {size} bytes");
              return true;
            };
            guard.insert_segment_v0(segment);
            drop(guard);
            #[cfg(feature = "tracing")]
            tracing::debug!("create segment from {size} bytes at {offset}");
            true
          }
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
    let _guard = (!self.ro).then(|| self.lock_freelist());
    match self.format_version {
      FormatVersion::V1 => self.header_v1().discarded.load(Ordering::Acquire),
      FormatVersion::V0 => self.header_v0().discarded.load(Ordering::Acquire),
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
      FormatVersion::V1 => self.header_v1().min_segment_size.load(Ordering::Acquire),
      FormatVersion::V0 => self.header_v0().min_segment_size.load(Ordering::Acquire),
    }
  }

  #[inline]
  fn set_minimum_segment_size(&self, size: u32) {
    if self.ro {
      return;
    }
    let _guard = self.lock_freelist();
    match self.format_version {
      FormatVersion::V1 => self
        .header_v1()
        .min_segment_size
        .store(size, Ordering::Release),
      FormatVersion::V0 => self
        .header_v0()
        .min_segment_size
        .store(size, Ordering::Release),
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
    self.as_ref().refs().load(Ordering::Acquire)
  }

  #[inline]
  fn remaining(&self) -> usize {
    (self.cap as usize).saturating_sub(self.allocated())
  }

  unsafe fn rewind(&self, pos: Position) {
    if self.ro {
      return;
    }

    let allocated_atom = self.allocated_atomic();
    let allocated = allocated_atom.load(Ordering::Acquire);
    let data_offset = self.data_offset;
    let cap = self.cap;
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
        let mut guard = self.lock_freelist();
        let discarded = match self.format_version {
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
          FormatVersion::V0 => guard.prune_above_v0(final_offset),
        };
        if self.zeroed {
          // SAFETY: Caller guarantees exclusive rewind access over `[final_offset..allocated)`.
          unsafe {
            ptr::write_bytes(
              self.ptr.add(final_offset as usize),
              0,
              (allocated - final_offset) as usize,
            );
          }
        }
        allocated_atom.store(final_offset, Ordering::Release);
        self.add_discarded(discarded);
        drop(guard);
        discarded
      } else {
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
        allocated_atom.store(final_offset, Ordering::Release);
        0
      };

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

impl<'a> Borrows<'a> for Segment<'a> {}

// SAFETY: The handles share what they change through atomics, and the free list under its guard. The
// memory is the arena's own, or a `&mut [MaybeUninit<u8>]`, which any thread may have.
unsafe impl Send for Segment<'_> {}
// SAFETY: As above.
unsafe impl Sync for Segment<'_> {}
impl core::panic::UnwindSafe for Segment<'_> {}
impl core::panic::RefUnwindSafe for Segment<'_> {}

#[cfg(feature = "allocator_api2")]
#[cfg_attr(docsrs, doc(cfg(feature = "allocator_api2")))]
unsafe impl allocator_api2::alloc::Allocator for Segment<'_> {
  impl_core_allocator!(Segment<'_>, allocator_api2::alloc);
}

impl Segment<'_> {
  #[inline]
  fn project_allocated_ptr(inner: NonNull<Memory>) -> NonNull<AtomicU32> {
    let inner_ptr = inner.as_ptr();
    // SAFETY: `inner_ptr` points to a live heap-allocated `Memory` whose `header_storage`
    // discriminant never changes. `AtomicU32` is interior-mutable (`UnsafeCell`), so raw
    // projection stays valid across `Memory::clear(&self)` and clones.
    unsafe {
      let ptr: *const AtomicU32 = match &*ptr::addr_of!((*inner_ptr).header_storage) {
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
  fn allocated_atomic(&self) -> &AtomicU32 {
    // SAFETY: `allocated_ptr` points to the live `AtomicU32` inside `Memory` or its backing.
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
    match self.format_version {
      FormatVersion::V1 => saturating_add_atomic(&self.header_v1().discarded, size),
      FormatVersion::V0 => saturating_add_atomic(&self.header_v0().discarded, size),
    }
  }

  #[inline]
  fn lock_freelist(&self) -> FreelistGuard<'_> {
    let lock = &self.as_ref().freelist_locked;
    #[cfg(not(all(loom, test)))]
    let backoff = crossbeam_utils::Backoff::new();
    while lock
      .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
      .is_err()
    {
      #[cfg(all(loom, test))]
      loom::thread::yield_now();
      #[cfg(not(all(loom, test)))]
      backoff.snooze();
    }
    FreelistGuard { arena: self }
  }

  #[inline]
  fn read_v0_node_raw(&self, offset: u32) -> (u32, u32) {
    let off = offset as usize;
    assert!(
      off >= self.data_offset as usize
        && off.is_multiple_of(arena::align_of::<SegmentNode>())
        && off
          .checked_add(SEGMENT_NODE_SIZE)
          .is_some_and(|end| end <= self.cap as usize)
    );
    // SAFETY: Bounds and 8-byte alignment checked above; caller holds freelist lock or arena is read-only.
    let node = unsafe { &*self.ptr.add(off).cast::<SegmentNode>() };
    decode_segment_node(node.load(Ordering::Acquire))
  }

  fn v0_freelist_stats_locked(&self) -> (u32, u32) {
    let mut nodes = 0u32;
    let mut bytes = 0u32;
    let mut offset = decode_segment_node(self.header_v0().sentinel.load(Ordering::Acquire)).1;
    while offset != SENTINEL_SEGMENT_NODE_OFFSET {
      let (size, next) = self.read_v0_node_raw(offset);
      if size != REMOVED_SEGMENT_NODE {
        nodes = nodes.saturating_add(1);
        bytes = bytes.saturating_add(size);
      }
      offset = next;
    }
    (nodes, bytes)
  }

  #[inline]
  fn try_bump_bytes(&self, size: u32) -> Option<Meta> {
    let allocated_atom = self.allocated_atomic();
    let mut allocated = allocated_atom.load(Ordering::Acquire);
    while let Some(want) = allocated.checked_add(size).filter(|&want| want <= self.cap) {
      match allocated_atom.compare_exchange_weak(
        allocated,
        want,
        Ordering::AcqRel,
        Ordering::Acquire,
      ) {
        Ok(offset) => return Some(Meta::new(self.ptr, offset, size)),
        Err(actual) => allocated = actual,
      }
    }
    None
  }

  #[inline]
  fn try_bump_aligned_raw(&self, size: u32, align: u32) -> Option<Meta> {
    if align <= 1 {
      return self.try_bump_bytes(size);
    }
    let allocated_atom = self.allocated_atomic();
    let mut allocated = allocated_atom.load(Ordering::Acquire);
    while let Some(want) = aligned_bytes_end_align(self.ptr, allocated, size, align, self.cap) {
      match allocated_atom.compare_exchange_weak(
        allocated,
        want,
        Ordering::AcqRel,
        Ordering::Acquire,
      ) {
        Ok(offset) => return Some(Meta::new(self.ptr, offset, want - offset)),
        Err(actual) => allocated = actual,
      }
    }
    None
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

    let mut attempts = 1;
    let (allocated, from_memory) = loop {
      let mut guard = self.lock_freelist();
      if let Some(mut bumped) = self.try_bump_aligned_raw(requested, align) {
        drop(guard);
        bumped.align_to_runtime(align, Some(requested));
        break (bumped, true);
      }

      let pop_res = match self.format_version {
        FormatVersion::V1 => {
          let remaining = self.remaining() as u32;
          self
            .with_segregated_index(|idx| {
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
            })
            .map(|(meta, _steps)| meta)
        }
        FormatVersion::V0 => guard.allocate_v0_aligned(requested, align).map(|mut meta| {
          meta.align_to_runtime(
            align,
            if absorb_into_ptr_size {
              None
            } else {
              Some(requested)
            },
          );
          meta
        }),
      };

      match pop_res {
        Ok(allocated) => {
          drop(guard);
          break (allocated, false);
        }
        Err(err) => {
          if let Some(mut bumped) = self.try_bump_aligned_raw(requested, align) {
            drop(guard);
            bumped.align_to_runtime(align, Some(requested));
            break (bumped, true);
          }
          drop(guard);
          if attempts >= self.max_retries {
            return Err(err);
          }
          attempts += 1;
        }
      }
    };

    if zero_payload {
      // SAFETY: `allocated` is exclusively owned after bump CAS or physical unlink.
      unsafe { allocated.clear(self) };
    }
    #[cfg(feature = "tracing")]
    if from_memory {
      tracing::debug!(
        "allocate {} bytes at offset {} from memory",
        allocated.memory_size,
        allocated.memory_offset
      );
    } else {
      tracing::debug!(
        "allocate {} bytes at offset {} from segment",
        allocated.ptr_size,
        allocated.ptr_offset
      );
    }
    #[cfg(not(feature = "tracing"))]
    let _ = from_memory;

    Ok(Some(allocated))
  }

  fn discard_freelist_in(&self) -> u32 {
    let guard = self.lock_freelist();
    let discarded = match self.format_version {
      FormatVersion::V1 => self.with_segregated_index(|idx| {
        freelist::discard_freelist_v1(
          self.flag.contains(MemoryFlags::ON_DISK),
          self.header_v1(),
          idx,
        )
      }),
      FormatVersion::V0 => {
        let mut head = Link::load(&self.header_v0().sentinel);
        let mut offset = head.next;
        let mut discarded = 0u32;
        while offset != SENTINEL_SEGMENT_NODE_OFFSET {
          let node = guard.link_v0(offset);
          discarded = discarded.saturating_add(node.size);
          offset = node.next;
        }
        if head.next != SENTINEL_SEGMENT_NODE_OFFSET {
          head.set_next(SENTINEL_SEGMENT_NODE_OFFSET);
          self.add_discarded(discarded);
        }
        discarded
      }
    };
    drop(guard);
    #[cfg(feature = "tracing")]
    tracing::debug!("discard {discarded} bytes");
    discarded
  }

  #[inline]
  fn try_new_segment_v0(&self, offset: u32, size: u32) -> Option<SegmentV0> {
    if size <= SEGMENT_NODE_SIZE as u32 {
      return None;
    }
    let ptr_offset = checked_align_up_8(offset)?;
    let overhead = (ptr_offset - offset).checked_add(SEGMENT_NODE_SIZE as u32)?;
    if size <= overhead {
      return None;
    }
    let data_size = size - overhead;
    (data_size >= self.header_v0().min_segment_size.load(Ordering::Acquire)).then_some(SegmentV0 {
      ptr_offset,
      data_size,
      overhead,
    })
  }

  #[cfg(test)]
  #[cfg(feature = "std")]
  #[allow(dead_code)]
  pub(super) fn print_segment_list(&self) {
    let mut nodes = std::vec::Vec::new();
    {
      let guard = self.lock_freelist();
      match self.format_version {
        FormatVersion::V0 => {
          let mut offset = Link::load(&self.header_v0().sentinel).next;
          while offset != SENTINEL_SEGMENT_NODE_OFFSET {
            let node = guard.link_v0(offset);
            nodes.push((node.size, node.next));
            offset = node.next;
          }
        }
        FormatVersion::V1 => {
          let mut cur = self.header_v1().all_free_head.load(Ordering::Acquire);
          while cur != SENTINEL_SEGMENT_NODE_OFFSET {
            // SAFETY: Validated node offset held under `FreelistGuard`.
            let node = unsafe { ptr::read(self.ptr.add(cur as usize).cast::<freelist::NodeV1>()) };
            nodes.push((node.total_size, node.next_all));
            cur = node.next_all;
          }
        }
      }
    }
    for (node_size, next_node_offset) in nodes {
      std::println!("node_size: {node_size}, next_node_offset: {next_node_offset}");
    }
  }
}

impl FreelistGuard<'_> {
  #[inline]
  fn link_v0(&self, offset: u32) -> Link<'_> {
    let off = offset as usize;
    assert!(
      off >= self.arena.data_offset as usize
        && off.is_multiple_of(arena::align_of::<SegmentNode>())
        && off
          .checked_add(SEGMENT_NODE_SIZE)
          .is_some_and(|end| end <= self.arena.cap as usize)
    );
    // SAFETY: Non-sentinel offset was published after initializing an aligned `SegmentNode`.
    let node = unsafe { &*self.arena.ptr.add(off).cast::<SegmentNode>() };
    Link::load(node)
  }

  fn find_v0(&self, matches: impl Fn(u32, u32) -> bool) -> (Link<'_>, Option<Link<'_>>) {
    let mut prev = Link::load(&self.arena.header_v0().sentinel);
    while prev.next != SENTINEL_SEGMENT_NODE_OFFSET {
      let offset = prev.next;
      let node = self.link_v0(offset);
      if node.size == REMOVED_SEGMENT_NODE {
        prev.set_next(node.next);
      } else if matches(offset, node.size) {
        return (prev, Some(node));
      } else {
        prev = node;
      }
    }
    (prev, None)
  }

  fn insert_segment_v0(&mut self, segment: SegmentV0) {
    let (mut prev, _) = self.find_v0(|_, size| match self.arena.freelist {
      Freelist::Optimistic => segment.data_size >= size,
      Freelist::Pessimistic => segment.data_size <= size,
      Freelist::None | Freelist::Discard => unreachable!(),
    });

    // SAFETY: Exclusive deallocated span with checked alignment and bounds.
    unsafe {
      self
        .arena
        .ptr
        .add(segment.ptr_offset as usize)
        .cast::<SegmentNode>()
        .write(SegmentNode {
          size_and_next: AtomicU64::new(encode_segment_node(segment.data_size, prev.next)),
        });
    }
    prev.set_next(segment.ptr_offset);
    self.arena.add_discarded(segment.overhead);
  }

  fn try_insert_v0(&mut self, offset: u32, size: u32) -> bool {
    let Some(segment) = self.arena.try_new_segment_v0(offset, size) else {
      return false;
    };
    self.insert_segment_v0(segment);
    true
  }

  fn prune_above_v0(&mut self, limit: u32) -> u32 {
    let mut prev = Link::load(&self.arena.header_v0().sentinel);
    let mut discarded = 0u32;
    while prev.next != SENTINEL_SEGMENT_NODE_OFFSET {
      let offset = prev.next;
      let node = self.link_v0(offset);
      if node.size == REMOVED_SEGMENT_NODE {
        prev.set_next(node.next);
        continue;
      }
      let data_offset = offset + SEGMENT_NODE_SIZE as u32;
      let node_end = data_offset + node.size;
      if node_end > limit {
        prev.set_next(node.next);
        if limit > data_offset {
          discarded = discarded.saturating_add(limit - data_offset);
        }
      } else {
        prev = node;
      }
    }
    discarded
  }

  fn allocate_v0_aligned(&mut self, requested: u32, align: u32) -> Result<Meta, Error> {
    let (mut prev, node, needed) = if self.arena.freelist == Freelist::Optimistic {
      let mut prev = Link::load(&self.arena.header_v0().sentinel);
      let mut first_miss: Option<(u32, u32)> = None;
      loop {
        if prev.next == SENTINEL_SEGMENT_NODE_OFFSET {
          return Err(match first_miss {
            Some((req, available)) => Error::InsufficientSpace {
              requested: req,
              available,
            },
            None => Error::InsufficientSpace {
              requested,
              available: self.arena.remaining() as u32,
            },
          });
        }

        let offset = prev.next;
        let node = self.link_v0(offset);
        if node.size == REMOVED_SEGMENT_NODE {
          prev.set_next(node.next);
          continue;
        }

        let data_offset = offset + SEGMENT_NODE_SIZE as u32;
        let needed = aligned_segment_size_align(self.arena.ptr, data_offset, align, requested);
        if node.size < requested {
          let (req, available) = first_miss.unwrap_or((needed.unwrap_or(requested), node.size));
          return Err(Error::InsufficientSpace {
            requested: req,
            available,
          });
        }
        if let Some(needed) = needed
          && needed <= node.size
        {
          break (prev, node, needed);
        }

        first_miss.get_or_insert((needed.unwrap_or(requested), node.size));
        prev = node;
      }
    } else {
      let (prev, Some(node)) = self.find_v0(|offset, available| {
        aligned_segment_size_align(
          self.arena.ptr,
          offset + SEGMENT_NODE_SIZE as u32,
          align,
          requested,
        )
        .is_some_and(|needed| needed <= available)
      }) else {
        return Err(Error::InsufficientSpace {
          requested,
          available: self.arena.remaining() as u32,
        });
      };
      let data_offset = prev.next + SEGMENT_NODE_SIZE as u32;
      let needed =
        aligned_segment_size_align(self.arena.ptr, data_offset, align, requested).unwrap();
      (prev, node, needed)
    };

    let offset = prev.next;
    let available = node.size;
    let data_offset = offset + SEGMENT_NODE_SIZE as u32;
    prev.set_next(node.next);

    let memory_size = if self.try_insert_v0(data_offset + needed, available - needed) {
      needed
    } else {
      available
    };

    let mut allocated = Meta::new(self.arena.ptr, data_offset, memory_size);
    allocated.ptr_size = needed;
    Ok(allocated)
  }
}

/// The last handle lets go of the memory. An arena that is kept in a file is written to it, but an
/// error of that is lost: `AnySegment::close` reports it.
impl Drop for Segment<'_> {
  fn drop(&mut self) {
    // SAFETY: Arc-style reference-counted teardown of the shared `Memory` allocation.
    unsafe {
      let memory_ptr = self.inner.as_ptr();
      let memory = &*memory_ptr;
      if memory.refs().fetch_sub(1, Ordering::Release) != 1 {
        return;
      }
      // Synchronize all prior releases before destroying the shared backing (TSan-safe load).
      memory.refs().load(Ordering::Acquire);
      let mut memory = Box::from_raw(memory_ptr);
      memory.unmount();
    }
  }
}

#[cfg(test)]
mod tests;
