//! A spike, not for a release: a local arena that keeps the blocks that were freed last at hand.
//!
//! A free puts its block on a stack of its size class, and the next allocation of that class takes the last
//! one. A stack that is full or empty leaves this one block to the engine, as it is today. A local arena has
//! no lock to save, so nothing moves in batches.

#![allow(
  missing_docs,
  clippy::undocumented_unsafe_blocks,
  clippy::missing_safety_doc,
  clippy::new_without_default,
  reason = "a spike"
)]

use core::{
  alloc::{AllocError, Allocator, Layout},
  cell::UnsafeCell,
  marker::PhantomData,
  mem::MaybeUninit,
  ptr::NonNull,
};
use std::boxed::Box;

use super::{Backend, LocalArena};
use crate::mem::{
  config::{ClassTable, Config, MAX_SLAB_CLASSES, MIN_GUARANTEED_ALIGN, NO_CLASS},
  stats::ArenaStats,
};

/// The largest block that has a stack.
const LARGEST: usize = 8192;
/// The most bytes in a stack.
const BYTES: usize = 65536;

struct Tables<C, K>(PhantomData<(C, K)>);

impl<C: Config, K: Keep> Tables<C, K> {
  /// The class of each size, in steps of 8 bytes.
  const CLASS: [u8; LARGEST / 8 + 1] = {
    let mut table = [NO_CLASS as u8; LARGEST / 8 + 1];
    let mut k = 1;
    while k < table.len() {
      let mut cls = 0;
      while cls < C::SIZE_CLASSES.len() {
        if C::SIZE_CLASSES[cls] >= 8 * k {
          table[k] = cls as u8;
          break;
        }
        cls += 1;
      }
      k += 1;
    }
    table
  };

  const SIZE: [usize; MAX_SLAB_CLASSES] = {
    let mut table = [0; MAX_SLAB_CLASSES];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() {
      table[cls] = C::SIZE_CLASSES[cls];
      cls += 1;
    }
    table
  };

  /// How many blocks a stack takes.
  const CAP: [u32; MAX_SLAB_CLASSES] = {
    let mut table = [0; MAX_SLAB_CLASSES];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() {
      let blocks = BYTES / C::SIZE_CLASSES[cls];
      table[cls] = if blocks > K::BLOCKS {
        K::BLOCKS
      } else {
        blocks
      } as u32;
      cls += 1;
    }
    table
  };
}

#[inline(always)]
fn class_of<C: Config, K: Keep>(layout: Layout) -> Option<usize> {
  if layout.size().wrapping_sub(1) < LARGEST && layout.align() <= MIN_GUARANTEED_ALIGN {
    let table = &Tables::<C, K>::CLASS;
    let cls = table[(layout.size() + 7) >> 3];
    return (cls as usize != NO_CLASS).then_some(cls as usize);
  }
  aligned_class_of::<C>(layout)
}

#[cold]
#[inline(never)]
fn aligned_class_of<C: Config>(layout: Layout) -> Option<usize> {
  ClassTable::<C>::class_for(layout.size(), layout.align())
}

/// A stack for each class.
pub trait Keep: Sized + 'static {
  /// The most blocks in a stack.
  const BLOCKS: usize;

  fn new(caps: [u32; MAX_SLAB_CLASSES]) -> Self;

  /// # Safety
  /// `cls` is below [`MAX_SLAB_CLASSES`].
  unsafe fn take(&mut self, cls: usize) -> Option<NonNull<u8>>;

  /// `false` if there is no room.
  ///
  /// # Safety
  /// `cls` is the class of `block`, and the caller gives the block up.
  unsafe fn put(&mut self, cls: usize, block: NonNull<u8>) -> bool;
}

#[derive(Clone, Copy)]
struct Fill {
  len: u32,
  cap: u32,
}

/// The stacks are arrays of pointers. They take 8 bytes for each block that they can have.
#[repr(C)]
pub struct Arrays<const BLOCKS: usize> {
  fill: [Fill; MAX_SLAB_CLASSES],
  slots: [[MaybeUninit<NonNull<u8>>; BLOCKS]; MAX_SLAB_CLASSES],
}

impl<const BLOCKS: usize> Keep for Arrays<BLOCKS> {
  const BLOCKS: usize = BLOCKS;

  fn new(caps: [u32; MAX_SLAB_CLASSES]) -> Self {
    Self {
      fill: caps.map(|cap| Fill { len: 0, cap }),
      slots: [[MaybeUninit::uninit(); BLOCKS]; MAX_SLAB_CLASSES],
    }
  }

  #[inline(always)]
  unsafe fn take(&mut self, cls: usize) -> Option<NonNull<u8>> {
    unsafe {
      let fill = self.fill.get_unchecked_mut(cls);
      if fill.len == 0 {
        return None;
      }
      let len = fill.len - 1;
      fill.len = len;
      let slots = self.slots.get_unchecked(cls);
      Some(slots.get_unchecked(len as usize).assume_init())
    }
  }

  #[inline(always)]
  unsafe fn put(&mut self, cls: usize, block: NonNull<u8>) -> bool {
    unsafe {
      let fill = self.fill.get_unchecked_mut(cls);
      let Fill { len, cap } = *fill;
      if len == cap {
        return false;
      }
      fill.len = len + 1;
      let slots = self.slots.get_unchecked_mut(cls);
      slots.get_unchecked_mut(len as usize).write(block);
      true
    }
  }
}

#[derive(Clone, Copy)]
#[repr(C)]
struct Head {
  first: Option<NonNull<u8>>,
  len: u32,
  cap: u32,
}

/// The stacks are lists through the blocks themselves, and take 16 bytes for each class.
pub struct Lists<const BLOCKS: usize> {
  heads: [Head; MAX_SLAB_CLASSES],
}

impl<const BLOCKS: usize> Keep for Lists<BLOCKS> {
  const BLOCKS: usize = BLOCKS;

  fn new(caps: [u32; MAX_SLAB_CLASSES]) -> Self {
    Self {
      heads: caps.map(|cap| Head {
        first: None,
        len: 0,
        cap,
      }),
    }
  }

  #[inline(always)]
  unsafe fn take(&mut self, cls: usize) -> Option<NonNull<u8>> {
    unsafe {
      let head = self.heads.get_unchecked_mut(cls);
      let block = head.first?;
      head.first = block.cast::<Option<NonNull<u8>>>().read();
      head.len -= 1;
      Some(block)
    }
  }

  #[inline(always)]
  unsafe fn put(&mut self, cls: usize, block: NonNull<u8>) -> bool {
    unsafe {
      let head = self.heads.get_unchecked_mut(cls);
      if head.len == head.cap {
        return false;
      }
      block.cast::<Option<NonNull<u8>>>().write(head.first);
      head.first = Some(block);
      head.len += 1;
      true
    }
  }
}

/// The stacks have an allocation of their own, as they would in the region of the arena.
pub struct Away<K>(Box<K>);

impl<K: Keep> Keep for Away<K> {
  const BLOCKS: usize = K::BLOCKS;

  fn new(caps: [u32; MAX_SLAB_CLASSES]) -> Self {
    Self(Box::new(K::new(caps)))
  }

  #[inline(always)]
  unsafe fn take(&mut self, cls: usize) -> Option<NonNull<u8>> {
    unsafe { self.0.take(cls) }
  }

  #[inline(always)]
  unsafe fn put(&mut self, cls: usize, block: NonNull<u8>) -> bool {
    unsafe { self.0.put(cls, block) }
  }
}

/// A local arena with a stack for each class before its slab engine.
#[repr(C)]
pub struct Keeping<'a, C: Config, K: Keep> {
  first_granule: usize,
  granules: usize,
  classes: *const u8,
  keep: UnsafeCell<K>,
  arena: LocalArena<'a, C>,
}

impl<'a, C: Config, K: Keep> Keeping<'a, C, K> {
  pub fn new(arena: LocalArena<'a, C>) -> Self {
    let (first_granule, granules, classes) = arena.access().backend().class_map();
    Self {
      first_granule,
      granules,
      classes,
      keep: UnsafeCell::new(K::new(Tables::<C, K>::CAP)),
      arena,
    }
  }

  pub fn stats(&self) -> ArenaStats {
    self.flush();
    self.arena.stats()
  }

  /// Gives all blocks back to the engine.
  pub fn flush(&self) -> bool {
    let mut any = false;
    for cls in 0..C::SIZE_CLASSES.len() {
      let layout = Layout::from_size_align(C::SIZE_CLASSES[cls], MIN_GUARANTEED_ALIGN).unwrap();
      // SAFETY: This thread alone has the stacks, and they have only free blocks.
      while let Some(block) = unsafe { (*self.keep.get()).take(cls) } {
        unsafe { self.arena.deallocate(block, layout) };
        any = true;
      }
    }
    any
  }

  #[cold]
  #[inline(never)]
  fn after_miss(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    if self.flush() {
      return self.arena.allocate(layout);
    }
    Err(AllocError)
  }
}

impl<C: Config, K: Keep> Drop for Keeping<'_, C, K> {
  fn drop(&mut self) {
    self.flush();
  }
}

// SAFETY: A block in a stack is free, and nobody else has the stacks. Everything else is the arena's.
unsafe impl<C: Config, K: Keep> Allocator for Keeping<'_, C, K> {
  #[inline(always)]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    if let Some(cls) = class_of::<C, K>(layout)
      && let Some(block) = unsafe { (*self.keep.get()).take(cls) }
    {
      let sizes = &Tables::<C, K>::SIZE;
      let size = unsafe { *sizes.get_unchecked(cls) };
      return Ok(NonNull::slice_from_raw_parts(block, size));
    }
    match self.arena.allocate(layout) {
      Ok(block) => Ok(block),
      Err(AllocError) => self.after_miss(layout),
    }
  }

  #[inline(always)]
  unsafe fn deallocate(&self, block: NonNull<u8>, layout: Layout) {
    let granule = block.addr().get().wrapping_sub(self.first_granule) >> C::GRANULE_SHIFT;
    if granule < self.granules {
      // SAFETY: The map has a byte for each granule.
      let cls = unsafe { *self.classes.add(granule) };
      if cls as usize != NO_CLASS && unsafe { (*self.keep.get()).put(cls as usize, block) } {
        return;
      }
    }
    unsafe { self.arena.deallocate(block, layout) };
  }
}
