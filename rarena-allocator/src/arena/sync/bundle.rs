//! A block that names others, on its way back to the shard that they all belong to.
//!
//! A full drawer sends up to 256 blocks away at once, and all of them can belong to another thread. If each one led to
//! the next, their owner would read every block out of the other processor's cache, and each read would wait for the
//! one before. So the first block carries a list of the others, and that is all that the owner reads. The blocks that
//! it names stay as they are.
//!
//! A bundle begins with the link that every block in a stack has. Then comes the number of blocks that it names, and
//! then a `u32` for each: how far it lies from the start of the region, in units of 8 bytes, or of more if the region
//! is longer than 32 GiB. That a block is a bundle says the link that leads to it ([`REMOTE_BUNDLE_FLAG`]), and
//! nothing in the block.
//!
//! [`REMOTE_BUNDLE_FLAG`]: super::REMOTE_BUNDLE_FLAG

use core::ptr::NonNull;

use super::RemoteLink;

/// The shortest slot that names others. A list in 40 bytes has room for six.
const LEAST: usize = 48;

/// The most blocks that a bundle names. With its own, that is half a drawer.
const MOST: usize = 31;

/// The most names that a bundle had, for models that have to see such a one.
#[cfg(all(loom, test))]
pub(super) static LONGEST: core::sync::atomic::AtomicUsize =
  core::sync::atomic::AtomicUsize::new(0);

/// What a bundle begins with.
#[repr(C)]
struct Head {
  link: RemoteLink,
  /// The model checks that a list is read only after it was written.
  #[cfg(all(loom, test))]
  written: loom::cell::UnsafeCell<()>,
  count: usize,
}

/// The unit of the names in a region of this length, as a shift.
pub(super) const fn unit_shift(region_len: usize) -> u32 {
  let bits = usize::BITS - region_len.saturating_sub(1).leading_zeros();
  let shift = bits.saturating_sub(u32::BITS);
  // The marks of the address sanitizer stand for 8 bytes, so no list ends in the middle of them.
  if shift < 3 { 3 } else { shift }
}

/// How many others a slot of `size` bytes can name. 0 if it is too short, or if the slots of this size do not begin
/// at a multiple of the unit.
#[inline]
pub(super) const fn room(size: usize, unit_shift: u32) -> usize {
  if size < LEAST || size & ((1 << unit_shift) - 1) != 0 {
    return 0;
  }
  let names = (size - size_of::<Head>()) / size_of::<u32>();
  if names < MOST { names } else { MOST }
}

/// How many bytes of a block its list takes, with everything in front of it.
#[inline]
pub(super) const fn len(count: usize) -> usize {
  (size_of::<Head>() + count * size_of::<u32>()).next_multiple_of(8)
}

/// Writes a list into a block. Its link is written later, as that of any other block.
///
/// # Safety
/// The block at `at` belongs to the caller, has a slot with [`room`] for so many names, and is not poisoned.
pub(super) unsafe fn write(at: NonNull<u8>, names: impl ExactSizeIterator<Item = u32>) {
  let head = at.cast::<Head>().as_ptr();
  // SAFETY: The slot has room for the head and for all names, and begins at a multiple of 8.
  unsafe {
    (&raw mut (*head).count).write(names.len());
    let mut place = head.add(1).cast::<u32>();
    for name in names {
      place.write(name);
      place = place.add(1);
    }
    #[cfg(all(loom, test))]
    {
      // The model advances the clock of a thread at its own operations alone. Without one, a list that was written
      // right behind the push would look as old as the push.
      loom::sync::atomic::AtomicBool::new(false).load(loom::sync::atomic::Ordering::Relaxed);
      LONGEST.fetch_max((*head).count, core::sync::atomic::Ordering::Relaxed);
      (&raw mut (*head).written).write(loom::cell::UnsafeCell::new(()));
    }
  }
}

/// The names in a bundle.
#[derive(Clone, Copy)]
pub(super) struct Names {
  first: *const u32,
  count: usize,
}

impl Names {
  /// # Safety
  /// The caller has taken the bundle at `at` out of the stack of its shard, and gives it back only when it needs the
  /// names no more.
  pub(super) unsafe fn of(at: NonNull<u8>) -> Self {
    let head = at.cast::<Head>().as_ptr();
    #[cfg(all(loom, test))]
    // SAFETY: Whoever has pushed the bundle has written its list before.
    unsafe {
      (*head).written.with(|_| ());
    }
    // SAFETY: As above. The names lie behind the head.
    unsafe {
      Self {
        first: head.add(1).cast(),
        count: (&raw const (*head).count).read(),
      }
    }
  }

  #[inline]
  pub(super) fn count(self) -> usize {
    self.count
  }

  /// # Safety
  /// `at` is below the count, and the bundle has not gone back yet.
  #[inline(always)]
  pub(super) unsafe fn get(self, at: usize) -> u32 {
    // SAFETY: As the caller guarantees.
    unsafe { self.first.add(at).read() }
  }
}

#[cfg(test)]
mod tests;
