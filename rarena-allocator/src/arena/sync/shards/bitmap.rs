//! How a page of a shard knows its free slots: new ones come from a cursor, and those that have come back are bits.
//!
//! So a batch of slots is a few words, and no slot is read for it. A list through the free slots would be a chain of
//! reads that wait for each other.
//!
//! - **Tier A:** at most 64 slots, whose bits lie in the descriptor (`inline_bits`).
//! - **Tier B:** at most 4,096. Their words lie in front of the slots, and `inline_bits` says which ones have a bit.
//! - **Tier C:** more. Between the two there is a level of summaries, `l1_words` words at the start of the page.
//!
//! A word in the page is written when a slot first comes back into it. `free_head_off` says how many are written,
//! from the start of the page on. So a page that is new, or that has become empty, is not touched before the program
//! does it.

use super::{MaybeUninit, NonNull, SlabAccess, SlabMeta};
use crate::arena::config::BitmapTier;
#[cfg(rarena_asan_poison)]
use crate::arena::slab::{invalidate, restore};

impl SlabAccess {
  /// # Safety
  /// `page_base + off` is an 8-byte aligned offset inside an initialized bitmap word.
  #[inline(always)]
  pub(super) unsafe fn read_bitmap_u64(self, page_base: NonNull<u8>, off: usize) -> u64 {
    // SAFETY: `off` lies inside the 8-byte aligned page-start bitmap region.
    let ptr = unsafe { page_base.byte_add(off) };
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: This 8-byte aligned granule belongs exclusively to slab bitmap metadata.
      unsafe { restore(ptr, 8) };
    }
    // SAFETY: The caller has initialized this aligned word.
    let val = unsafe { ptr.cast::<u64>().as_ptr().read() };
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: Re-poison the metadata word so user accesses cannot touch bitmap storage.
      unsafe { invalidate(ptr, 8) };
    }
    val
  }

  /// # Safety
  /// `page_base + off` is an 8-byte aligned offset inside an owned bitmap word.
  #[inline(always)]
  unsafe fn write_bitmap_u64(self, page_base: NonNull<u8>, off: usize, val: u64) {
    // SAFETY: `off` lies inside the 8-byte aligned page-start bitmap region.
    let ptr = unsafe { page_base.byte_add(off) };
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: This 8-byte aligned granule belongs exclusively to slab bitmap metadata.
      unsafe { restore(ptr, 8) };
    }
    // SAFETY: All page-resident bitmap words are 8-byte aligned and exclusively owned.
    unsafe { ptr.cast::<u64>().as_ptr().write(val) };
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: Re-poison the metadata word so user accesses cannot touch bitmap storage.
      unsafe { invalidate(ptr, 8) };
    }
  }

  /// Takes one slot: the first one that has come back, or a new one. `None` if the page is full.
  ///
  /// The caller counts it as used. If it has come back, it is still poisoned.
  ///
  /// # Safety
  /// `meta` describes a live page of a shard whose lock the caller holds.
  #[inline(always)]
  pub(super) unsafe fn take_slot(self, meta: &mut SlabMeta) -> Option<NonNull<u8>> {
    let bits = meta.inline_bits;
    let slot = if bits == 0 {
      if meta.bump_cursor == meta.slot_cap {
        return None;
      }
      meta.bump_cursor += 1;
      meta.bump_cursor as usize - 1
    } else {
      let first = bits.trailing_zeros() as usize;
      match meta.tier {
        BitmapTier::TierA => {
          meta.inline_bits = bits & (bits - 1);
          first
        }
        BitmapTier::TierB => {
          // SAFETY: The bit says that this word is written, and that it has a bit.
          let word = unsafe { self.read_bitmap_u64(meta.page_base, first * 8) };
          let rest = word & word.wrapping_sub(1);
          // SAFETY: As above.
          unsafe { self.write_bitmap_u64(meta.page_base, first * 8, rest) };
          if rest == 0 {
            meta.inline_bits = bits & (bits - 1);
          }
          first * 64 + word.trailing_zeros() as usize
        }
        // SAFETY: As the caller guarantees.
        BitmapTier::TierC => return unsafe { self.take_slot_below_summaries(meta) },
      }
    };
    let offset = meta.data_origin as usize + slot * meta.slot_size as usize;
    // SAFETY: The slot lies in the page.
    Some(unsafe { meta.page_base.byte_add(offset) })
  }

  /// `take_slot` for a page with summaries. Only blocks of 8 bytes have one.
  ///
  /// # Safety
  /// As for `take_slot`.
  #[inline(never)]
  unsafe fn take_slot_below_summaries(self, meta: &mut SlabMeta) -> Option<NonNull<u8>> {
    let mut place = MaybeUninit::uninit();
    // SAFETY: As the caller guarantees.
    let count = unsafe { self.take_slots(meta, core::slice::from_mut(&mut place)) };
    // SAFETY: If the count is not zero, the place is written.
    (count != 0).then(|| unsafe { place.assume_init() })
  }

  /// Takes slots that have come back, a word at a time, and then new ones, until `out` is full or the page is.
  /// Returns how many places it has written.
  ///
  /// The caller counts them as used. A slot that has come back is still poisoned.
  ///
  /// # Safety
  /// As for [`take_slot`](Self::take_slot).
  #[inline(always)]
  pub(super) unsafe fn take_slots(
    self,
    meta: &mut SlabMeta,
    out: &mut [MaybeUninit<NonNull<u8>>],
  ) -> usize {
    let size = meta.slot_size as usize;
    let origin = meta.data_origin as usize;
    let mut n = 0;
    while n < out.len() && meta.inline_bits != 0 {
      let top = meta.inline_bits.trailing_zeros() as usize;
      let mut summary = 0;
      let word = match meta.tier {
        BitmapTier::TierA => 0,
        BitmapTier::TierB => top,
        BitmapTier::TierC => {
          // SAFETY: The bit says that this summary is written, and that it has a bit.
          summary = unsafe { self.read_bitmap_u64(meta.page_base, top * 8) };
          top * 64 + summary.trailing_zeros() as usize
        }
      };
      let offset = (meta.l1_words as usize + word) * 8;
      let mut bits = if meta.tier == BitmapTier::TierA {
        meta.inline_bits
      } else {
        // SAFETY: The bit above says that this word is written.
        unsafe { self.read_bitmap_u64(meta.page_base, offset) }
      };
      while bits != 0 && n < out.len() {
        let slot = word * 64 + bits.trailing_zeros() as usize;
        bits &= bits - 1;
        // SAFETY: Only a slot of the page that has come back has a bit.
        out[n].write(unsafe { meta.page_base.byte_add(origin + slot * size) });
        n += 1;
      }
      if meta.tier == BitmapTier::TierA {
        meta.inline_bits = bits;
      } else {
        // SAFETY: This word was read above.
        unsafe { self.write_bitmap_u64(meta.page_base, offset, bits) };
        if bits == 0 {
          if meta.tier == BitmapTier::TierC {
            summary &= summary - 1;
            // SAFETY: So was this one.
            unsafe { self.write_bitmap_u64(meta.page_base, top * 8, summary) };
          }
          if summary == 0 {
            meta.inline_bits &= meta.inline_bits - 1;
          }
        }
      }
    }
    let fresh = (meta.slot_cap - meta.bump_cursor) as usize;
    let take = fresh.min(out.len() - n);
    let start = origin + meta.bump_cursor as usize * size;
    for i in 0..take {
      // SAFETY: The page has `take` slots behind the cursor, and `out` has as many places left.
      unsafe {
        out
          .get_unchecked_mut(n + i)
          .write(meta.page_base.byte_add(start + i * size));
      }
    }
    meta.bump_cursor += take as u32;
    n + take
  }

  /// Sets the bits of slots that come back, all in the word with this number.
  ///
  /// # Safety
  /// As for [`return_slots`](Self::return_slots). `word` has a slot of the page.
  #[inline(always)]
  unsafe fn return_bits(self, meta: &mut SlabMeta, word: usize, bits: u64) {
    if meta.tier == BitmapTier::TierA {
      meta.inline_bits |= bits;
      return;
    }
    let leaf = meta.l1_words as usize + word;
    // SAFETY: The words of all slots lie in front of the first slot, behind the summaries. So when `leaf` is written,
    // all summaries are.
    unsafe {
      if meta.free_head_off as usize <= leaf {
        self.write_words_up_to(meta, leaf);
      }
      let old = self.read_bitmap_u64(meta.page_base, leaf * 8);
      self.write_bitmap_u64(meta.page_base, leaf * 8, old | bits);
      if old == 0 {
        if meta.tier == BitmapTier::TierC {
          let group = word / 64;
          let summary = self.read_bitmap_u64(meta.page_base, group * 8);
          self.write_bitmap_u64(meta.page_base, group * 8, summary | (1 << (word % 64)));
          meta.inline_bits |= 1 << (group % 64);
        } else {
          meta.inline_bits |= 1 << (word % 64);
        }
      }
    }
  }

  /// Writes the words of a page up to this one.
  ///
  /// # Safety
  /// `meta` describes a live page of a shard whose lock the caller holds, and the word lies in front of the first
  /// slot.
  #[cold]
  #[inline(never)]
  unsafe fn write_words_up_to(self, meta: &mut SlabMeta, last: usize) {
    for word in meta.free_head_off as usize..=last {
      // SAFETY: As the caller guarantees.
      unsafe { self.write_bitmap_u64(meta.page_base, word * 8, 0) };
    }
    meta.free_head_off = last as u32 + 1;
  }

  /// Notes one slot as free. The caller takes it off the count of the used ones.
  ///
  /// # Safety
  /// As for [`return_slots`](Self::return_slots).
  #[inline(always)]
  pub(super) unsafe fn return_slot(self, meta: &mut SlabMeta, addr: usize) {
    let slot = Self::slot_at(meta, addr);
    // SAFETY: As the caller guarantees.
    unsafe { self.return_bits(meta, slot / 64, 1 << (slot % 64)) };
  }

  /// The number of the slot at this address. The product stands for a division by the length of a slot.
  #[inline(always)]
  fn slot_at(meta: &SlabMeta, addr: usize) -> usize {
    let first = meta.page_base.addr().get() + meta.data_origin as usize;
    (((addr - first) as u64 * meta.magic_mul) >> 40) as usize
  }

  /// Notes slots as free. The caller takes them off the count of the used ones.
  ///
  /// # Safety
  /// `meta` describes a live page of a shard whose lock the caller holds. Each address is that of another used slot
  /// of this page, which its owner gives up.
  #[inline(always)]
  pub(super) unsafe fn return_slots(
    self,
    meta: &mut SlabMeta,
    addresses: impl Iterator<Item = usize>,
  ) {
    let (mut word, mut bits) = (0, 0u64);
    for addr in addresses {
      let index = Self::slot_at(meta, addr);
      if index / 64 != word {
        if bits != 0 {
          // SAFETY: Each bit stands for one of the slots.
          unsafe { self.return_bits(meta, word, bits) };
        }
        word = index / 64;
        bits = 0;
      }
      bits |= 1 << (index % 64);
    }
    if bits != 0 {
      // SAFETY: As above.
      unsafe { self.return_bits(meta, word, bits) };
    }
  }
}
