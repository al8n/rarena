//! A spike, not for a release: the blocks that were freed last lie at hand, in front of the slab engine.
//!
//! A free puts its block on the stack of its size class, and the next allocation of that class takes the
//! last one. A stack that is full or empty leaves this one block to the engine.

use core::{marker::PhantomData, ptr::NonNull};

#[cfg(rarena_asan_poison)]
use crate::mem::slab::{poison_slot, unpoison_slot};
use crate::mem::{
  config::{ClassTable, Config, MAX_SLAB_CLASSES, NO_CLASS},
  scrub::scrub,
};

/// The largest block that has a stack.
pub(super) const LARGEST: usize = 8192;

#[derive(Clone, Copy)]
struct Stack {
  len: u16,
  cap: u16,
  /// Where the next block goes, if the stack is a ring. Otherwise how many frees went by since it was empty.
  top: u32,
}

pub(super) struct Front<C> {
  /// The first granule with data.
  pub(super) data: NonNull<u8>,
  pub(super) granules: usize,
  /// The class of the page in each granule.
  pub(super) classes: *const u8,
  blocks: *mut NonNull<u8>,
  zero_on_free: bool,
  #[cfg(rarena_asan_poison)]
  poison: bool,
  /// The last one stands for everything that has no class. It has no room and is never filled.
  stacks: [Stack; MAX_SLAB_CLASSES + 1],
  _memory: std::vec::Vec<NonNull<u8>>,
  _config: PhantomData<C>,
}

impl<C: Config> Front<C> {
  /// Whether a stack closes.
  pub(super) const CLOSES: bool = C::SPIKE_RULE >= 4;

  /// How many blocks a stack takes when it is open.
  const CAP: [u16; MAX_SLAB_CLASSES + 1] = {
    let mut table = [0; MAX_SLAB_CLASSES + 1];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() {
      let half = ClassTable::<C>::CLASS_GEOM[cls].slot_cap as usize / 2;
      table[cls] = if half < C::SPIKE_FRONT {
        half
      } else {
        C::SPIKE_FRONT
      } as u16;
      cls += 1;
    }
    table
  };

  /// Whether a full stack gives its oldest block away.
  pub(super) const RING: bool = C::SPIKE_RULE == 3;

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

  const SIZE: [usize; MAX_SLAB_CLASSES + 1] = {
    let mut table = [0; MAX_SLAB_CLASSES + 1];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() {
      table[cls] = C::SIZE_CLASSES[cls];
      cls += 1;
    }
    table
  };

  pub(super) fn new(
    data: NonNull<u8>,
    granules: usize,
    classes: *const u8,
    zero_on_free: bool,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Self {
    let mut stacks = [Stack {
      len: 0,
      cap: 0,
      top: 0,
    }; MAX_SLAB_CLASSES + 1];
    if C::SPIKE_FRONT != 0 {
      for (cls, stack) in stacks.iter_mut().enumerate().take(C::SIZE_CLASSES.len()) {
        // At most half of a page. So a page has more slots than the stack, and one that has only blocks of
        // the stack left has come down to the length of the stack.
        let slots = ClassTable::<C>::CLASS_GEOM[cls].slot_cap as usize;
        let cap = C::SPIKE_FRONT.min(if C::SPIKE_PAGE { slots } else { slots / 2 });
        // A ring has a power of two.
        stack.cap = if Self::RING { 1 << cap.ilog2() } else { cap } as u16;
      }
    }
    let mut memory = std::vec![NonNull::dangling(); C::SPIKE_FRONT * C::SIZE_CLASSES.len()];
    Self {
      data,
      granules,
      classes,
      blocks: memory.as_mut_ptr(),
      zero_on_free,
      #[cfg(rarena_asan_poison)]
      poison,
      stacks,
      _memory: memory,
      _config: PhantomData,
    }
  }

  /// The class of a size from 1 to [`LARGEST`].
  #[inline(always)]
  pub(super) fn class_of(size: usize) -> usize {
    let table = &Self::CLASS;
    table[(size + 7) >> 3] as usize
  }

  #[inline(always)]
  pub(super) fn size_of(cls: usize) -> usize {
    let table = &Self::SIZE;
    table[cls]
  }

  /// # Safety
  /// `cls` is at most [`NO_CLASS`].
  #[inline(always)]
  pub(super) unsafe fn take(&mut self, cls: usize, zeroed: bool) -> Option<NonNull<[u8]>> {
    // SAFETY: As the caller promises.
    let stack = unsafe { self.stacks.get_unchecked_mut(cls) };
    if stack.len == 0 {
      return None;
    }
    let len = stack.len - 1;
    stack.len = len;
    let at = if Self::RING {
      stack.top = stack.top.wrapping_sub(1);
      stack.top & (stack.cap as u32 - 1)
    } else {
      len as u32
    };
    // SAFETY: `len` says how many blocks are in the stack, so this class is one of the slab engine.
    let (block, size) = unsafe {
      (
        self.blocks.add(cls * C::SPIKE_FRONT + at as usize).read(),
        *(&Self::SIZE).get_unchecked(cls),
      )
    };
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: The block belongs to the caller from here on.
      unsafe { unpoison_slot(block, size) };
    }
    if zeroed {
      // SAFETY: The block is a free slot of this size.
      unsafe { block.as_ptr().write_bytes(0, size) };
    }
    Some(NonNull::slice_from_raw_parts(block, size))
  }

  /// `false` if the stack has no room.
  ///
  /// # Safety
  /// `cls` is the class of the page of the live slot at `data + off`, or [`NO_CLASS`]. The caller gives
  /// the slot up if there is room.
  #[inline(always)]
  pub(super) unsafe fn put(&mut self, cls: usize, off: usize) -> bool {
    // SAFETY: As the caller promises.
    let stack = unsafe { self.stacks.get_unchecked_mut(cls) };
    let Stack { len, cap, top } = *stack;
    if len == cap {
      return false;
    }
    let at = if Self::RING {
      top & (cap as u32 - 1)
    } else {
      len as u32
    };
    // SAFETY: The slot lies in the region.
    let block = unsafe { self.data.byte_add(off) };
    if self.zero_on_free {
      // SAFETY: The caller has given up the slot.
      unsafe { scrub(block, Self::size_of(cls)) };
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: As above.
      unsafe { poison_slot(block, Self::size_of(cls)) };
    }
    // SAFETY: There is room for one more.
    unsafe {
      self
        .blocks
        .add(cls * C::SPIKE_FRONT + at as usize)
        .write(block);
    }
    stack.len = len + 1;
    if Self::RING {
      stack.top = top.wrapping_add(1);
    }
    true
  }

  /// Puts a block in the place of the oldest one, and returns that.
  ///
  /// # Safety
  /// As for [`Self::put`], and the stack of the class is full.
  #[inline(always)]
  pub(super) unsafe fn swap(&mut self, cls: usize, off: usize) -> NonNull<u8> {
    // SAFETY: As the caller promises.
    let stack = unsafe { self.stacks.get_unchecked_mut(cls) };
    let at = stack.top & (stack.cap as u32 - 1);
    stack.top = stack.top.wrapping_add(1);
    // SAFETY: The slot lies in the region.
    let block = unsafe { self.data.byte_add(off) };
    if self.zero_on_free {
      // SAFETY: The caller has given up the slot.
      unsafe { scrub(block, Self::size_of(cls)) };
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: As above.
      unsafe { poison_slot(block, Self::size_of(cls)) };
    }
    // SAFETY: A full stack has a block here.
    unsafe {
      self
        .blocks
        .add(cls * C::SPIKE_FRONT + at as usize)
        .replace(block)
    }
  }

  /// The blocks in the stack of a class.
  #[inline(always)]
  pub(super) fn stack(&mut self, cls: usize) -> &mut [NonNull<u8>] {
    let len = self.stacks[cls].len as usize;
    // SAFETY: The stack has so many blocks.
    unsafe { core::slice::from_raw_parts_mut(self.blocks.add(cls * C::SPIKE_FRONT), len) }
  }

  /// # Safety
  /// `cls` is at most [`NO_CLASS`].
  #[inline(always)]
  pub(super) unsafe fn open(&mut self, cls: usize) {
    // SAFETY: As the caller promises.
    let stack = unsafe { self.stacks.get_unchecked_mut(cls) };
    // SAFETY: As the caller promises.
    stack.cap = unsafe { *(&Self::CAP).get_unchecked(cls) };
    if C::SPIKE_LATE != 0 {
      stack.top = 0;
    }
  }

  /// Counts a free that goes by a full stack, and says whether it can close by now.
  #[inline(always)]
  pub(super) fn went_by(&mut self, cls: usize) -> bool {
    if C::SPIKE_LATE == 0 {
      return true;
    }
    let stack = &mut self.stacks[cls];
    stack.top += 1;
    stack.top > C::SPIKE_LATE * stack.len as u32
  }

  /// Puts the blocks of an empty stack nowhere until it is opened.
  pub(super) fn close(&mut self, cls: usize) {
    self.stacks[cls].cap = 0;
  }

  /// Forgets the blocks of a class.
  pub(super) fn forget(&mut self, cls: usize) {
    self.stacks[cls].len = 0;
  }

  /// Takes a block out for the engine.
  pub(super) fn pop(&mut self, cls: usize) -> Option<NonNull<u8>> {
    if Self::RING {
      let stack = &mut self.stacks[cls];
      if stack.len == 0 {
        return None;
      }
      stack.len -= 1;
      stack.top = stack.top.wrapping_sub(1);
      let at = stack.top & (stack.cap as u32 - 1);
      // SAFETY: The stack had a block here.
      return Some(unsafe { self.blocks.add(cls * C::SPIKE_FRONT + at as usize).read() });
    }
    let last = self.stack(cls).last().copied()?;
    self.stacks[cls].len -= 1;
    Some(last)
  }

  /// How many blocks lie here, and their bytes.
  pub(super) fn kept(&self) -> (usize, usize) {
    let mut kept = (0, 0);
    for (stack, &size) in self.stacks.iter().zip(C::SIZE_CLASSES) {
      kept.0 += stack.len as usize;
      kept.1 += stack.len as usize * size;
    }
    kept
  }
}
