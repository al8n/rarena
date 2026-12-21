use core::{
  fmt,
  mem::{self, MaybeUninit},
  ptr::{self, NonNull},
  slice,
};

use super::{common::*, sealed::Sealed, *};

#[allow(unused_imports)]
use std::boxed::Box;

#[cfg(feature = "std")]
type Memory =
  super::memory::Memory<AtomicUsize, std::sync::Arc<std::path::PathBuf>, sealed::Header>;

#[cfg(not(feature = "std"))]
type Memory = super::memory::Memory<AtomicUsize, std::sync::Arc<()>, sealed::Header>;

const SEGMENT_NODE_SIZE: usize = mem::size_of::<SegmentNode>();
const REMOVED_SEGMENT_NODE: u32 = 0;

mod sealed {
  use super::*;

  #[derive(Debug)]
  #[repr(C, align(8))]
  pub struct Header {
    /// The sentinel node for the ordered free list.
    pub(super) sentinel: SegmentNode,
    pub(super) allocated: AtomicU32,
    pub(super) min_segment_size: AtomicU32,
    pub(super) discarded: AtomicU32,
    #[cfg(not(all(loom, test)))]
    _pad: [u8; 4],
  }

  #[cfg(not(all(loom, test)))]
  const _: () = {
    assert!(mem::size_of::<SegmentNode>() == 8);
    assert!(mem::align_of::<SegmentNode>() == 8);
    assert!(mem::size_of::<Header>() == 24);
    assert!(mem::align_of::<Header>() == 8);
    assert!(mem::offset_of!(Header, sentinel) == 0);
    assert!(mem::offset_of!(Header, allocated) == 8);
    assert!(mem::offset_of!(Header, min_segment_size) == 12);
    assert!(mem::offset_of!(Header, discarded) == 16);
    assert!(mem::offset_of!(Header, _pad) == 20);
  };

  impl super::super::sealed::Header for Header {
    #[inline]
    fn new(size: u32, min_segment_size: u32) -> Self {
      Self {
        allocated: AtomicU32::new(size),
        sentinel: SegmentNode::sentinel(),
        min_segment_size: AtomicU32::new(min_segment_size),
        discarded: AtomicU32::new(0),
        #[cfg(not(all(loom, test)))]
        _pad: [0; 4],
      }
    }

    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[inline]
    fn load_allocated(&self) -> u32 {
      self.allocated.load(Ordering::Acquire)
    }

    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[inline]
    fn load_sentinel(&self) -> u64 {
      self.sentinel.load(Ordering::Acquire)
    }

    #[inline]
    fn load_min_segment_size(&self) -> u32 {
      self.min_segment_size.load(Ordering::Acquire)
    }
  }
}

#[repr(transparent)]
struct SegmentNode {
  /// The first 32 bits are the size of the memory,
  /// the last 32 bits are the offset of the next segment node.
  size_and_next: AtomicU64,
}

impl core::fmt::Debug for SegmentNode {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    let (offset, next) = decode_segment_node(self.size_and_next.load(Ordering::Acquire));
    f.debug_struct("SegmentNode")
      .field("offset", &offset)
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

struct Segment {
  ptr_offset: u32,
  data_size: u32,
  overhead: u32,
}

// A link borrowed from the guard. Only the sentinel or a live predecessor
// may be used to splice a node into or out of the list.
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

// Nodes live in reusable allocation storage. Unlinking alone cannot protect
// a reader that already followed an offset. Keep all such readers and writers
// under one guard, and never let a node reference escape the guard's lifetime.
struct FreelistGuard<'a> {
  arena: &'a Arena,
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
pub struct Arena {
  ptr: *mut u8,
  data_offset: u32,
  reserved: usize,
  flag: MemoryFlags,
  max_retries: u8,
  inner: NonNull<Memory>,
  unify: bool,
  magic_version: u16,
  version: u16,
  ro: bool,
  cap: u32,
  freelist: Freelist,
  page_size: u32,
  zeroed: bool,
}

impl fmt::Debug for Arena {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let header = self.header();
    let allocated = header.allocated.load(Ordering::Acquire);
    let discarded = self.discarded();

    f.debug_struct("Arena")
      .field("cap", &self.cap)
      .field("data_offset", &self.data_offset)
      .field("allocated", &allocated)
      .field("discarded", &discarded)
      .field("freelist", &self.freelist)
      .field("page_size", &self.page_size)
      .field("reserved", &self.reserved)
      .field("magic_version", &self.magic_version)
      .field("version", &self.version)
      .field("read_only", &self.ro)
      .field("unify", &self.unify)
      .finish()
  }
}

impl Clone for Arena {
  fn clone(&self) -> Self {
    unsafe {
      let memory = self.inner.as_ref();

      let old_size = memory.refs().fetch_add(1, Ordering::Release);
      if old_size > usize::MAX >> 1 {
        super::abort();
      }

      // Safety:
      // The ptr is always non-null, and the data is only deallocated when the
      // last Arena is dropped.
      Self {
        reserved: self.reserved,
        max_retries: self.max_retries,
        flag: self.flag,
        magic_version: self.magic_version,
        version: self.version,
        ptr: self.ptr,
        data_offset: self.data_offset,
        ro: self.ro,
        inner: self.inner,
        unify: self.unify,
        cap: self.cap,
        freelist: self.freelist,
        page_size: self.page_size,
        zeroed: self.zeroed,
      }
    }
  }
}

impl From<Memory> for Arena {
  fn from(memory: Memory) -> Self {
    let ptr = memory.as_mut_ptr();

    Self {
      freelist: memory.freelist(),
      reserved: memory.reserved(),
      cap: memory.cap(),
      flag: memory.flag(),
      unify: memory.unify(),
      magic_version: memory.magic_version(),
      version: memory.version(),
      ptr,
      ro: memory.read_only(),
      max_retries: memory.maximum_retries(),
      zeroed: memory.zeroed(),
      data_offset: memory.data_offset() as u32,
      inner: unsafe { NonNull::new_unchecked(Box::into_raw(Box::new(memory)) as _) },
      page_size: *PAGE_SIZE,
    }
  }
}

impl Sealed for Arena {
  type Header = sealed::Header;
  type RefCounter = AtomicUsize;
  #[cfg(feature = "std")]
  type PathRefCounter = std::sync::Arc<std::path::PathBuf>;

  #[cfg(not(feature = "std"))]
  type PathRefCounter = std::sync::Arc<()>;
}

impl AsRef<Memory> for Arena {
  #[inline]
  fn as_ref(&self) -> &Memory {
    // Safety: the inner is always non-null.
    unsafe { self.inner.as_ref() }
  }
}

impl Allocator for Arena {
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

    // Safety: the ptr is always non-null.
    unsafe { slice::from_raw_parts(self.ptr, self.reserved) }
  }

  #[inline]
  unsafe fn reserved_slice_mut(&self) -> &mut [u8] {
    unsafe {
      if self.reserved == 0 {
        return &mut [];
      }

      if self.ro {
        panic!("ARENA is read-only");
      }

      slice::from_raw_parts_mut(self.ptr, self.reserved)
    }
  }

  #[inline]
  unsafe fn alloc<T>(&self) -> Result<RefMut<'_, T, Self>, Error> {
    if mem::size_of::<T>() == 0 {
      return Ok(RefMut::new_zst(self));
    }

    let allocated = self
      .alloc_in::<T>()?
      .expect("allocated size is not zero, but get None");
    let ptr = unsafe { self.get_aligned_pointer_mut::<T>(allocated.memory_offset as usize) };
    if mem::needs_drop::<T>() {
      unsafe {
        let ptr: *mut MaybeUninit<T> = ptr.as_ptr().cast();
        ptr::write(ptr, MaybeUninit::uninit());

        Ok(RefMut::new(ptr::read(ptr), allocated, self))
      }
    } else {
      Ok(RefMut::new_inline(ptr, allocated, self))
    }
  }

  #[inline]
  fn alloc_aligned_bytes<T>(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error> {
    self.alloc_aligned_bytes_in::<T>(size).map(|a| match a {
      None => BytesRefMut::null(self),
      Some(allocated) => unsafe {
        BytesRefMut::new(self, allocated, self.freelist == Freelist::Discard)
      },
    })
  }

  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // #[cfg_attr(docsrs, doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))))]
  // #[inline]
  // fn alloc_aligned_bytes_within_page<T>(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error> {
  //   self
  //     .alloc_aligned_bytes_within_page_in::<T>(size)
  //     .map(|a| match a {
  //       None => BytesRefMut::null(self),
  //       Some(allocated) => unsafe { BytesRefMut::new(self, allocated, self.freelist == Freelist::Discard) },
  //     })
  // }

  #[inline]
  fn alloc_bytes(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error> {
    self.alloc_bytes_in(size).map(|a| match a {
      None => BytesRefMut::null(self),
      Some(allocated) => unsafe {
        BytesRefMut::new(self, allocated, self.freelist == Freelist::Discard)
      },
    })
  }

  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // #[cfg_attr(docsrs, doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))))]
  // #[inline]
  // fn alloc_bytes_within_page(&self, size: u32) -> Result<BytesRefMut<'_, Self>, Error> {
  //   self.alloc_bytes_within_page_in(size).map(|a| match a {
  //     None => BytesRefMut::null(self),
  //     Some(allocated) => unsafe { BytesRefMut::new(self, allocated, self.freelist == Freelist::Discard) },
  //   })
  // }

  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // #[cfg_attr(docsrs, doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))))]
  // #[inline]
  // unsafe fn alloc_within_page<T>(&self) -> Result<RefMut<'_, T, Self>, Error> {
  //   if mem::size_of::<T>() == 0 {
  //     return Ok(RefMut::new_zst(self));
  //   }

  //   let allocated = self
  //     .alloc_within_page_in::<T>()?
  //     .expect("allocated size is not zero, but get None");
  //   let ptr = unsafe { self.get_aligned_pointer_mut::<T>(allocated.memory_offset as usize) };
  //   if mem::needs_drop::<T>() {
  //     unsafe {
  //       let ptr: *mut MaybeUninit<T> = ptr.as_ptr().cast();
  //       ptr::write(ptr, MaybeUninit::uninit());

  //       Ok(RefMut::new(ptr::read(ptr), allocated, self))
  //     }
  //   } else {
  //     Ok(RefMut::new_inline(ptr, allocated, self))
  //   }
  // }

  #[inline]
  fn allocated(&self) -> usize {
    self.header().allocated.load(Ordering::Acquire) as usize
  }

  #[inline]
  fn raw_mut_ptr(&self) -> *mut u8 {
    self.ptr
  }

  #[inline]
  fn raw_ptr(&self) -> *const u8 {
    self.ptr
  }

  unsafe fn clear(&self) -> Result<(), Error> {
    unsafe {
      if self.ro {
        return Err(Error::ReadOnly);
      }

      // The caller excludes all concurrent access, including free-list
      // traversals. Rebuilding the header resets the sentinel to empty.
      let memory = &mut *self.inner.as_ptr();
      memory.clear();

      Ok(())
    }
  }

  #[inline]
  unsafe fn dealloc(&self, offset: u32, size: u32) -> bool {
    if self.ro {
      return false;
    }
    let Some(end) = offset.checked_add(size) else {
      return false;
    };

    // Publish the previous owner's accesses to the next successful bump allocation.
    let header = self.header();
    if header
      .allocated
      .compare_exchange(end, offset, Ordering::Release, Ordering::Relaxed)
      .is_ok()
    {
      return true;
    }

    match self.freelist {
      Freelist::None | Freelist::Discard => {
        let guard = self.lock_freelist();
        if header
          .allocated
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
        if offset == 0 || size == 0 {
          return false;
        }
        let mut guard = self.lock_freelist();
        // Sample segment eligibility before retrying the tail CAS so observing
        // a raised minimum_segment_size synchronizes with any preceding tail rollback.
        let segment = self.try_new_segment(offset, size);
        if header
          .allocated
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
          return false;
        };
        guard.insert_segment(segment);
        drop(guard);
        #[cfg(feature = "tracing")]
        tracing::debug!("create segment from {size} bytes at {offset}");
        true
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
      _ => self.discard_freelist_in(),
    })
  }

  #[inline]
  fn discarded(&self) -> u32 {
    if !self.ro {
      let _guard = self.lock_freelist();
      self.header().discarded.load(Ordering::Acquire)
    } else {
      self.header().discarded.load(Ordering::Acquire)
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
    self.header().min_segment_size.load(Ordering::Acquire)
  }

  #[inline]
  fn set_minimum_segment_size(&self, size: u32) {
    if self.ro {
      return;
    }

    let _guard = self.lock_freelist();
    self
      .header()
      .min_segment_size
      .store(size, Ordering::Release);
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  fn path(&self) -> Option<&Self::Path> {
    // Safety: the inner is always non-null, we only deallocate it when the memory refs is 1.
    unsafe { self.inner.as_ref().path() }
  }

  #[inline]
  unsafe fn offset(&self, ptr: *const u8) -> usize {
    unsafe {
      let offset = ptr.offset_from(self.ptr);
      offset as usize
    }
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
    unsafe { self.inner.as_ref().refs().load(Ordering::Acquire) }
  }

  #[inline]
  fn remaining(&self) -> usize {
    (self.cap as usize).saturating_sub(self.allocated())
  }

  unsafe fn rewind(&self, pos: ArenaPosition) {
    if self.ro {
      return;
    }

    let header = self.header();
    let allocated = header.allocated.load(Ordering::Acquire);
    let data_offset = self.data_offset;
    let cap = self.cap;
    let final_offset = match pos {
      ArenaPosition::Start(offset) => offset.max(data_offset).min(cap),
      ArenaPosition::Current(offset) => {
        let offset = (allocated as i64).saturating_add(offset);
        if offset <= data_offset as i64 {
          data_offset
        } else if offset >= cap as i64 {
          cap
        } else {
          offset as u32
        }
      }
      ArenaPosition::End(offset) => match cap.checked_sub(offset) {
        Some(val) => val.max(data_offset),
        None => data_offset,
      },
    };

    let discarded = if final_offset < allocated
      && matches!(self.freelist, Freelist::Optimistic | Freelist::Pessimistic)
    {
      self.lock_freelist().prune_above(final_offset)
    } else {
      0
    };

    header.allocated.store(final_offset, Ordering::Release);
    self.add_discarded(discarded);
    #[cfg(feature = "tracing")]
    if discarded > 0 {
      tracing::debug!("discard {discarded} bytes");
    }
  }

  #[inline]
  fn version(&self) -> u16 {
    self.version
  }
}

unsafe impl Send for Arena {}
unsafe impl Sync for Arena {}

#[cfg(feature = "allocator_api2")]
#[cfg_attr(docsrs, doc(cfg(feature = "allocator_api2")))]
unsafe impl allocator_api2::alloc::Allocator for Arena {
  impl_core_allocator!(Arena, allocator_api2::alloc);
}

impl Arena {
  #[inline]
  fn header(&self) -> &sealed::Header {
    // Safety:
    // The inner is always non-null, we only deallocate it when the memory refs is 1.
    unsafe { (*self.inner.as_ptr()).header() }
  }

  #[inline]
  fn add_discarded(&self, size: u32) {
    if size == 0 {
      return;
    }
    let discarded = &self.header().discarded;
    let mut cur = discarded.load(Ordering::Relaxed);
    loop {
      let next = cur.saturating_add(size);
      if next == cur {
        return;
      }
      match discarded.compare_exchange_weak(cur, next, Ordering::Release, Ordering::Relaxed) {
        Ok(_) => return,
        Err(actual) => cur = actual,
      }
    }
  }
}

impl Arena {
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
}

impl FreelistGuard<'_> {
  #[inline]
  fn link(&self, offset: u32) -> Link<'_> {
    let offset = offset as usize;
    assert!(
      offset >= self.arena.data_offset as usize
        && offset.is_multiple_of(mem::align_of::<SegmentNode>())
        && offset
          .checked_add(SEGMENT_NODE_SIZE)
          .is_some_and(|end| end <= self.arena.cap as usize)
    );
    // SAFETY: Only follow a non-sentinel offset published after initializing
    // an aligned node. The guard prevents its storage from being reused.
    let node = unsafe { &*self.arena.ptr.add(offset).cast::<SegmentNode>() };
    Link::load(node)
  }

  // Return the live predecessor and the first matching node, or the tail
  // predecessor and None. Splice out any persisted zero-size removed node
  // without ever advancing the predecessor onto it.
  fn find(&self, matches: impl Fn(u32, u32) -> bool) -> (Link<'_>, Option<Link<'_>>) {
    let mut prev = Link::load(&self.arena.header().sentinel);
    while prev.next != SENTINEL_SEGMENT_NODE_OFFSET {
      let offset = prev.next;
      let node = self.link(offset);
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

  fn insert_segment(&mut self, segment: Segment) {
    let (mut prev, _) = self.find(|_, size| match self.arena.freelist {
      Freelist::Optimistic => segment.data_size >= size,
      Freelist::Pessimistic => segment.data_size <= size,
      Freelist::None | Freelist::Discard => unreachable!(),
    });

    // SAFETY: The range comes from an exclusive deallocation or the unused
    // suffix of a physically unlinked segment. try_new_segment checked the
    // alignment and space. Initialize the atomic itself before publication:
    // the previous contents may be arbitrary payload bytes.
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

  fn try_insert(&mut self, offset: u32, size: u32) -> bool {
    // No list operation can intervene between sampling the minimum size
    // and publishing the segment.
    let Some(segment) = self.arena.try_new_segment(offset, size) else {
      return false;
    };
    self.insert_segment(segment);
    true
  }

  fn prune_above(&mut self, limit: u32) -> u32 {
    let mut prev = Link::load(&self.arena.header().sentinel);
    let mut discarded = 0u32;
    while prev.next != SENTINEL_SEGMENT_NODE_OFFSET {
      let offset = prev.next;
      let node = self.link(offset);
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

  fn allocate<T>(&mut self, requested: u32) -> Result<Meta, Error> {
    let (mut prev, node, needed) = if self.arena.freelist == Freelist::Optimistic {
      // Descending order: stop as soon as a live node is smaller than requested,
      // while scanning past larger or equal nodes whose alignment padding exceeds node.size.
      let mut prev = Link::load(&self.arena.header().sentinel);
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
        let node = self.link(offset);
        if node.size == REMOVED_SEGMENT_NODE {
          prev.set_next(node.next);
          continue;
        }

        let data_offset = offset + SEGMENT_NODE_SIZE as u32;
        let needed = aligned_segment_size::<T>(self.arena.ptr, data_offset, requested);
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
      // Ascending order selects the smallest node that fits requested bytes
      // plus its alignment padding.
      let (prev, Some(node)) = self.find(|offset, available| {
        aligned_segment_size::<T>(self.arena.ptr, offset + SEGMENT_NODE_SIZE as u32, requested)
          .is_some_and(|needed| needed <= available)
      }) else {
        return Err(Error::InsufficientSpace {
          requested,
          available: self.arena.remaining() as u32,
        });
      };
      let data_offset = prev.next + SEGMENT_NODE_SIZE as u32;
      let needed = aligned_segment_size::<T>(self.arena.ptr, data_offset, requested).unwrap();
      (prev, node, needed)
    };

    let offset = prev.next;
    let available = node.size;
    let data_offset = offset + SEGMENT_NODE_SIZE as u32;
    prev.set_next(node.next);

    // No references into the detached segment survive this point. Publish
    // the disjoint remainder under the same guard, without locking again.
    let memory_size = if self.try_insert(data_offset + needed, available - needed) {
      needed
    } else {
      available
    };

    // Insertion already charged the node and its leading padding to discarded.
    let mut allocated = Meta::new(self.arena.ptr, data_offset, memory_size);
    allocated.ptr_size = needed;
    Ok(allocated)
  }
}

impl Arena {
  #[inline]
  fn try_bump_bytes(&self, size: u32) -> Option<Meta> {
    let header = self.header();
    let mut allocated = header.allocated.load(Ordering::Acquire);

    while let Some(want) = allocated.checked_add(size).filter(|&want| want <= self.cap) {
      match header.allocated.compare_exchange_weak(
        allocated,
        want,
        Ordering::AcqRel,
        Ordering::Acquire,
      ) {
        Ok(offset) => return Some(Meta::new(self.ptr as _, offset, size)),
        Err(x) => allocated = x,
      }
    }

    None
  }

  #[inline]
  fn try_bump_aligned<T>(&self, size: u32) -> Option<Meta> {
    let header = self.header();
    let mut allocated = header.allocated.load(Ordering::Acquire);

    while let Some(want) = aligned_bytes_end::<T>(self.ptr, allocated, size, self.cap) {
      // Acquire a rollback even when it restored the cursor after our load.
      match header.allocated.compare_exchange_weak(
        allocated,
        want,
        Ordering::AcqRel,
        Ordering::Acquire,
      ) {
        Ok(offset) => return Some(Meta::new(self.ptr as _, offset, want - offset)),
        Err(x) => allocated = x,
      }
    }

    None
  }

  #[inline]
  fn alloc_bytes_in(&self, size: u32) -> Result<Option<Meta>, Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }

    if size == 0 {
      return Ok(None);
    }

    if let Some(allocated) = self.try_bump_bytes(size) {
      if self.zeroed {
        unsafe { allocated.clear(self) };
      }
      #[cfg(feature = "tracing")]
      tracing::debug!(
        "allocate {} bytes at offset {} from memory",
        size,
        allocated.memory_offset
      );
      return Ok(Some(allocated));
    }

    self.alloc_slow_path::<u8>(size, |_| {}, || self.try_bump_bytes(size))
  }

  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // fn alloc_bytes_within_page_in(&self, size: u32) -> Result<Option<Meta>, Error> {
  //   if self.ro {
  //     return Err(Error::ReadOnly);
  //   }

  //   if size == 0 {
  //     return Ok(None);
  //   }

  //   if size > self.page_size {
  //     return Err(Error::larger_than_page_size(size, self.page_size));
  //   }

  //   let header = self.header();
  //   let mut allocated = header.allocated.load(Ordering::Acquire);
  //   let mut padding_to_next_page = 0;
  //   let want = loop {
  //     let page_boundary = self.nearest_page_boundary(allocated);
  //     let mut want = allocated + size;

  //     // Ensure that the allocation will fit within page
  //     if want > page_boundary {
  //       // Adjust the allocation to start at the next page boundary
  //       padding_to_next_page = page_boundary - allocated;
  //       want += padding_to_next_page;
  //     }

  //     if want > self.cap {
  //       break want;
  //     }

  //     match header.allocated.compare_exchange_weak(
  //       allocated,
  //       want,
  //       Ordering::SeqCst,
  //       Ordering::Acquire,
  //     ) {
  //       Ok(offset) => {
  //         #[cfg(feature = "tracing")]
  //         tracing::debug!(
  //           "allocate {} bytes at offset {} from memory",
  //           size + padding_to_next_page,
  //           offset
  //         );

  //         let mut allocated = Meta::new(self.ptr as _, offset, size + padding_to_next_page);
  //         allocated.ptr_offset = allocated.memory_offset + padding_to_next_page;
  //         allocated.ptr_size = size;
  //         unsafe { allocated.clear(self) };

  //         #[cfg(all(test, feature = "memmap", not(target_family = "wasm")))]
  //         self.check_page_boundary(allocated.ptr_offset, allocated.ptr_size);

  //         return Ok(Some(allocated));
  //       }
  //       Err(x) => allocated = x,
  //     }
  //   };

  //   Err(Error::InsufficientSpace {
  //     requested: want - allocated,
  //     available: self.remaining() as u32,
  //   })
  // }

  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // #[inline]
  // fn nearest_page_boundary(&self, offset: u32) -> u32 {
  //   // Calculate the nearest page boundary after the offset
  //   let remainder = offset % self.page_size;
  //   if remainder == 0 {
  //     offset // Already at a page boundary
  //   } else {
  //     offset + (self.page_size - remainder)
  //   }
  // }

  #[inline]
  fn alloc_aligned_bytes_in<T>(&self, extra: u32) -> Result<Option<Meta>, Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }

    if mem::size_of::<T>() == 0 && extra == 0 {
      return Ok(None);
    }

    let size = aligned_bytes_size::<T>(self, extra)?;
    if self.flag.contains(MemoryFlags::ON_DISK) && mem::align_of::<T>() > self.page_size as usize {
      return Err(Error::InsufficientSpace {
        requested: size,
        available: 0,
      });
    }
    if let Some(mut allocated) = self.try_bump_aligned::<T>(size) {
      allocated.align_bytes_to::<T>();
      if self.zeroed {
        unsafe { allocated.clear(self) };
      }
      #[cfg(feature = "tracing")]
      tracing::debug!(
        "allocate {} bytes at offset {} from memory",
        allocated.memory_size,
        allocated.memory_offset
      );
      return Ok(Some(allocated));
    }

    self.alloc_slow_path::<T>(size, Meta::align_bytes_to::<T>, || {
      self.try_bump_aligned::<T>(size)
    })
  }

  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // fn alloc_aligned_bytes_within_page_in<T>(&self, extra: u32) -> Result<Option<Meta>, Error> {
  //   if self.ro {
  //     return Err(Error::ReadOnly);
  //   }

  //   let t_size = mem::size_of::<T>();

  //   if t_size == 0 {
  //     return self.alloc_bytes_within_page_in(extra);
  //   }

  //   let header = self.header();
  //   let mut allocated = header.allocated.load(Ordering::Acquire);
  //   let want = loop {
  //     let page_boundary = self.nearest_page_boundary(allocated);
  //     let mut aligned_offset = align_offset::<T>(allocated);
  //     let size = t_size as u32;
  //     let mut want = aligned_offset + size + extra;
  //     let mut estimated_size = want - allocated;

  //     // Ensure that the allocation will fit within page
  //     if want > page_boundary {
  //       aligned_offset = align_offset::<T>(page_boundary);
  //       want = aligned_offset + size + extra;
  //       estimated_size = (aligned_offset - page_boundary) + size + extra;
  //     }

  //     if estimated_size > self.page_size {
  //       return Err(Error::larger_than_page_size(estimated_size, self.page_size));
  //     }

  //     if want > self.cap {
  //       break want;
  //     }

  //     match header.allocated.compare_exchange_weak(
  //       allocated,
  //       want,
  //       Ordering::SeqCst,
  //       Ordering::Acquire,
  //     ) {
  //       Ok(offset) => {
  //         let mut allocated = Meta::new(self.ptr as _, offset, want - offset);
  //         allocated.ptr_offset = aligned_offset;
  //         allocated.ptr_size = size + extra;
  //         unsafe { allocated.clear(self) };

  //         #[cfg(all(test, feature = "memmap", not(target_family = "wasm")))]
  //         self.check_page_boundary(allocated.ptr_offset, allocated.ptr_size);

  //         #[cfg(feature = "tracing")]
  //         tracing::debug!(
  //           "allocate {} bytes at offset {} from memory",
  //           want - offset,
  //           offset
  //         );
  //         return Ok(Some(allocated));
  //       }
  //       Err(x) => allocated = x,
  //     }
  //   };

  //   Err(Error::InsufficientSpace {
  //     requested: want,
  //     available: self.remaining() as u32,
  //   })
  // }

  #[inline]
  fn alloc_in<T>(&self) -> Result<Option<Meta>, Error> {
    if self.ro {
      return Err(Error::ReadOnly);
    }

    let size = aligned_bytes_size::<T>(self, 0)?;
    if size == 0 {
      return Ok(None);
    }
    if self.flag.contains(MemoryFlags::ON_DISK) && mem::align_of::<T>() > self.page_size as usize {
      return Err(Error::InsufficientSpace {
        requested: size,
        available: 0,
      });
    }

    if let Some(mut allocated) = self.try_bump_aligned::<T>(size) {
      allocated.align_to::<T>();
      if self.zeroed {
        unsafe { allocated.clear(self) };
      }
      #[cfg(feature = "tracing")]
      tracing::debug!(
        "allocate {} bytes at offset {} from memory",
        allocated.memory_size,
        allocated.memory_offset
      );
      return Ok(Some(allocated));
    }

    self.alloc_slow_path::<T>(size, Meta::align_to::<T>, || {
      self.try_bump_aligned::<T>(size)
    })
  }

  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // fn alloc_within_page_in<T>(&self) -> Result<Option<Meta>, Error> {
  //   if self.ro {
  //     return Err(Error::ReadOnly);
  //   }

  //   let t_size = mem::size_of::<T>();

  //   if t_size == 0 {
  //     return Ok(None);
  //   }

  //   if t_size as u32 > self.page_size {
  //     return Err(Error::larger_than_page_size(t_size as u32, self.page_size));
  //   }

  //   let header = self.header();
  //   let mut allocated = header.allocated.load(Ordering::Acquire);
  //   let want = loop {
  //     let page_boundary = self.nearest_page_boundary(allocated);
  //     let mut aligned_offset = align_offset::<T>(allocated);
  //     let size = mem::size_of::<T>() as u32;
  //     let mut want = aligned_offset + size;
  //     let mut estimated_size = want - allocated;

  //     // Ensure that the allocation will fit within page
  //     if want > page_boundary {
  //       aligned_offset = align_offset::<T>(page_boundary);
  //       want = aligned_offset + size;
  //       estimated_size = (aligned_offset - page_boundary) + size;
  //     }

  //     if estimated_size > self.page_size {
  //       return Err(Error::larger_than_page_size(estimated_size, self.page_size));
  //     }

  //     if want > self.cap {
  //       break want;
  //     }

  //     match header.allocated.compare_exchange_weak(
  //       allocated,
  //       want,
  //       Ordering::SeqCst,
  //       Ordering::Acquire,
  //     ) {
  //       Ok(offset) => {
  //         let mut allocated = Meta::new(self.ptr as _, offset, want - offset);
  //         allocated.ptr_offset = aligned_offset;
  //         allocated.ptr_size = size;
  //         unsafe { allocated.clear(self) };

  //         #[cfg(all(test, feature = "memmap", not(target_family = "wasm")))]
  //         self.check_page_boundary(allocated.ptr_offset, allocated.ptr_size);

  //         #[cfg(feature = "tracing")]
  //         tracing::debug!(
  //           "allocate {} bytes at offset {} from memory",
  //           want - offset,
  //           offset
  //         );

  //         unsafe { allocated.clear(self) };
  //         return Ok(Some(allocated));
  //       }
  //       Err(x) => allocated = x,
  //     }
  //   };

  //   Err(Error::InsufficientSpace {
  //     requested: want,
  //     available: self.remaining() as u32,
  //   })
  // }

  fn alloc_slow_path<T>(
    &self,
    requested: u32,
    align: impl FnOnce(&mut Meta),
    mut try_bump: impl FnMut() -> Option<Meta>,
  ) -> Result<Option<Meta>, Error> {
    if matches!(self.freelist, Freelist::None | Freelist::Discard) {
      return Err(Error::InsufficientSpace {
        requested,
        available: self.remaining() as u32,
      });
    }

    let mut attempts = 1;
    let (mut allocated, from_memory) = loop {
      // Hold the freelist guard across the bump recheck and freelist scan so
      // recovered bump space is preferred over splitting a freelist segment,
      // and concurrent freelist insertions and tail rollbacks cannot alternate
      // past us. Release the guard before alignment, clearing, or tracing.
      let mut guard = self.lock_freelist();
      if let Some(bumped) = try_bump() {
        drop(guard);
        break (bumped, true);
      }
      match guard.allocate::<T>(requested) {
        Ok(allocated) => {
          drop(guard);
          break (allocated, false);
        }
        Err(e) => {
          if let Some(bumped) = try_bump() {
            drop(guard);
            break (bumped, true);
          }
          drop(guard);
          if attempts >= self.max_retries {
            return Err(e);
          }
          attempts += 1;
        }
      }
    };

    // Alignment consumes at most align_of::<T>() - 1 bytes after the node.
    // Clear the final payload, including any unsplittable tail exposed by aligned bytes.
    align(&mut allocated);
    if self.zeroed {
      // SAFETY: The selected range is exclusively ours after physical unlink or bump CAS.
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
    let header = self.header();
    let mut head = Link::load(&header.sentinel);
    let mut offset = head.next;
    let mut discarded = 0u32;
    while offset != SENTINEL_SEGMENT_NODE_OFFSET {
      let node = guard.link(offset);
      discarded = discarded.saturating_add(node.size);
      offset = node.next;
    }
    if head.next != SENTINEL_SEGMENT_NODE_OFFSET {
      head.set_next(SENTINEL_SEGMENT_NODE_OFFSET);
      self.add_discarded(discarded);
    }
    drop(guard);
    #[cfg(feature = "tracing")]
    tracing::debug!("discard {discarded} bytes");
    discarded
  }

  #[inline]
  fn try_new_segment(&self, offset: u32, size: u32) -> Option<Segment> {
    if size <= SEGMENT_NODE_SIZE as u32 {
      return None;
    }

    let ptr_offset = align_offset::<SegmentNode>(offset);
    let overhead = ptr_offset - offset + SEGMENT_NODE_SIZE as u32;
    if size <= overhead {
      return None;
    }

    let data_size = size - overhead;
    (data_size >= self.minimum_segment_size()).then_some(Segment {
      ptr_offset,
      data_size,
      overhead,
    })
  }

  // #[cfg(test)]
  // #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  // #[inline]
  // fn check_page_boundary(&self, offset: u32, len: u32) {
  //   if len == 0 {
  //     return; // A zero-length range is trivially within the same "page"
  //   }

  //   // Calculate the page boundary of the start and end of the range
  //   let start_page = offset / self.page_size;
  //   let end_page = (offset + len - 1) / self.page_size;

  //   assert_eq!(
  //     start_page, end_page,
  //     "start and end of range must be in the same page"
  //   );
  // }

  #[cfg(test)]
  #[cfg(feature = "std")]
  #[allow(dead_code)]
  pub(super) fn print_segment_list(&self) {
    let mut nodes = Vec::new();
    {
      let guard = self.lock_freelist();
      let mut offset = Link::load(&self.header().sentinel).next;
      while offset != SENTINEL_SEGMENT_NODE_OFFSET {
        let node = guard.link(offset);
        nodes.push((node.size, node.next));
        offset = node.next;
      }
    }
    for (node_size, next_node_offset) in nodes {
      std::println!("node_size: {node_size}, next_node_offset: {next_node_offset}");
    }
  }
}

impl Drop for Arena {
  fn drop(&mut self) {
    unsafe {
      let memory_ptr = self.inner.as_ptr();
      let memory = &*memory_ptr;
      // `Memory` storage... follow the drop steps from Arc.
      if memory.refs().fetch_sub(1, Ordering::Release) != 1 {
        return;
      }

      // This fence is needed to prevent reordering of use of the data and
      // deletion of the data.  Because it is marked `Release`, the decreasing
      // of the reference count synchronizes with this `Acquire` fence. This
      // means that use of the data happens before decreasing the reference
      // count, which happens before this fence, which happens before the
      // deletion of the data.
      //
      // As explained in the [Boost documentation][1],
      //
      // > It is important to enforce any possible access to the object in one
      // > thread (through an existing reference) to *happen before* deleting
      // > the object in a different thread. This is achieved by a "release"
      // > operation after dropping a reference (any access to the object
      // > through this reference must obviously happened before), and an
      // > "acquire" operation before deleting the object.
      //
      // [1]: (www.boost.org/doc/libs/1_55_0/doc/html/atomic/usage_examples.html)
      //
      // Thread sanitizer does not support atomic fences. Use an atomic load
      // instead.
      memory.refs().load(Ordering::Acquire);
      // Drop the data
      let mut memory = Box::from_raw(memory_ptr);

      // Relaxed is enough here as we're in a drop, no one else can
      // access this memory anymore.
      memory.unmount();
    }
  }
}

#[cfg(test)]
mod tests;
