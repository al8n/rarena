//! A spike, not for a release: the blocks that were freed last lie at hand, in front of the slab engine.
//!
//! A free puts its block on the stack of its size class, and the next allocation of that class takes the
//! last one. A stack that is full or empty leaves this one block to the engine. A stack that keeps a page
//! from getting empty is given back, and stays closed until the next allocation of its class.

use core::{marker::PhantomData, ptr::NonNull};

#[cfg(rarena_asan_poison)]
use crate::mem::slab::{poison_slot, unpoison_slot};
use crate::mem::{
  config::{ClassTable, Config, MAX_SLAB_CLASSES, NO_CLASS},
  scrub::scrub,
};

/// The largest block that has a stack.
pub(super) const LARGEST: usize = 8192;

/// The classes, and one more for everything that has none. That one has no room and is never filled.
const CLASSES: usize = MAX_SLAB_CLASSES + 1;

#[derive(Clone, Copy)]
struct Pair {
  len: u16,
  cap: u16,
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
  /// For rule 4: how many blocks lie in a stack and how many it takes, side by side.
  pairs: [Pair; CLASSES],
  /// For rule 6: how many blocks lie in a stack. Apart from the rest, because a processor cannot forward a
  /// store to a load that is wider.
  lens: [u32; CLASSES],
  /// How many blocks a stack takes. 0 if it is closed.
  caps: [u32; CLASSES],
  /// How many frees went by a full stack since it was empty.
  by: [u32; CLASSES],
  _memory: std::vec::Vec<NonNull<u8>>,
  _config: PhantomData<C>,
}

impl<C: Config> Front<C> {
  const APART: bool = C::SPIKE_RULE >= 6;
  const COUNTS: bool = C::SPIKE_RULE == 6;

  /// How many blocks a stack takes when it is open: at most half of a page.
  const CAP: [u32; CLASSES] = {
    let mut table = [0; CLASSES];
    let mut cls = 0;
    while cls < C::SIZE_CLASSES.len() {
      let half = ClassTable::<C>::CLASS_GEOM[cls].slot_cap / 2;
      let most = C::SPIKE_FRONT as u32;
      table[cls] = if half < most { half } else { most };
      cls += 1;
    }
    table
  };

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

  const SIZE: [usize; CLASSES] = {
    let mut table = [0; CLASSES];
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
    let mut memory = std::vec![NonNull::dangling(); C::SPIKE_FRONT * C::SIZE_CLASSES.len()];
    Self {
      data,
      granules,
      classes,
      blocks: memory.as_mut_ptr(),
      zero_on_free,
      #[cfg(rarena_asan_poison)]
      poison,
      pairs: Self::CAP.map(|cap| Pair {
        len: 0,
        cap: cap as u16,
      }),
      lens: [0; CLASSES],
      caps: Self::CAP,
      by: [0; CLASSES],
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
  /// `cls` is at most [`NO_CLASS`]. The same holds for all methods with a class below.
  #[inline(always)]
  pub(super) unsafe fn len(&self, cls: usize) -> u32 {
    // SAFETY: As the caller promises.
    unsafe {
      if Self::APART {
        *self.lens.get_unchecked(cls)
      } else {
        self.pairs.get_unchecked(cls).len as u32
      }
    }
  }

  #[inline(always)]
  unsafe fn set_len(&mut self, cls: usize, len: u32) {
    // SAFETY: As the caller promises.
    unsafe {
      if Self::APART {
        *self.lens.get_unchecked_mut(cls) = len;
      } else {
        self.pairs.get_unchecked_mut(cls).len = len as u16;
      }
    }
  }

  #[inline(always)]
  unsafe fn place(&self, cls: usize, at: u32) -> *mut NonNull<u8> {
    // SAFETY: Each class has room for this many blocks.
    unsafe { self.blocks.add(cls * C::SPIKE_FRONT + at as usize) }
  }

  #[inline(always)]
  pub(super) unsafe fn take(&mut self, cls: usize, zeroed: bool) -> Option<NonNull<[u8]>> {
    // SAFETY: As the caller promises.
    let len = unsafe { self.len(cls) };
    if len == 0 {
      return None;
    }
    // SAFETY: `len` says how many blocks are in the stack, so this class is one of the slab engine.
    let (block, size) = unsafe {
      self.set_len(cls, len - 1);
      (
        self.place(cls, len - 1).read(),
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
    let (len, cap) = unsafe {
      if Self::APART {
        (self.len(cls), *self.caps.get_unchecked(cls))
      } else {
        let Pair { len, cap } = *self.pairs.get_unchecked(cls);
        (len as u32, cap as u32)
      }
    };
    if len == cap {
      return false;
    }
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
      self.place(cls, len).write(block);
      self.set_len(cls, len + 1);
    }
    true
  }

  /// Opens the stack of a class that has nothing.
  #[inline(always)]
  pub(super) unsafe fn open(&mut self, cls: usize) {
    // SAFETY: As the caller promises.
    unsafe {
      let cap = *(&Self::CAP).get_unchecked(cls);
      if Self::APART {
        *self.caps.get_unchecked_mut(cls) = cap;
        if Self::COUNTS {
          *self.by.get_unchecked_mut(cls) = 0;
        }
      } else {
        self.pairs.get_unchecked_mut(cls).cap = cap as u16;
      }
    }
  }

  /// Counts a free that goes by a stack.
  #[inline(always)]
  pub(super) unsafe fn went_by(&mut self, cls: usize) {
    if Self::COUNTS {
      // SAFETY: As the caller promises.
      unsafe { *self.by.get_unchecked_mut(cls) += 1 };
    }
  }

  /// Whether a stack that stands in the way may close.
  pub(super) fn may_close(&self, cls: usize, back: u32) -> bool {
    match C::SPIKE_RULE {
      6 => self.by[cls] > 2 * self.lens[cls],
      7 => back >= self.lens[cls],
      _ => true,
    }
  }

  /// Closes an empty stack.
  pub(super) fn close(&mut self, cls: usize) {
    self.pairs[cls].cap = 0;
    self.caps[cls] = 0;
  }

  /// Takes a block out for the engine.
  pub(super) fn pop(&mut self, cls: usize) -> Option<NonNull<u8>> {
    // SAFETY: The loop of the caller goes over the classes of the configuration.
    unsafe {
      let len = self.len(cls);
      if len == 0 {
        return None;
      }
      self.set_len(cls, len - 1);
      Some(self.place(cls, len - 1).read())
    }
  }

  /// How many blocks lie here, and their bytes.
  pub(super) fn kept(&self) -> (usize, usize) {
    let mut kept = (0, 0);
    for (cls, &size) in C::SIZE_CLASSES.iter().enumerate() {
      // SAFETY: A class of the configuration.
      let len = unsafe { self.len(cls) } as usize;
      kept.0 += len;
      kept.1 += len * size;
    }
    kept
  }
}
