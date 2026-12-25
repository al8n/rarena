//! Single-threaded small-object slab engine backed by `GranulePool`.
//!
//! Each slab page owns one granule, a 64-byte `SlabMeta` descriptor stored in `DescriptorPool`, and
//! a uniform array of `slot_size`-byte slots tracked either by a list through the free slots or by
//! a hierarchical 1/2/3-level bitmap, as [`Config::SLOT_TRACKER`] says. Every slot read, freelist
//! link access, bitmap access, zeroing scrub, and returned pointer derives strictly from
//! `Region::usable_base`.

use core::{
  alloc::{AllocError, Layout},
  marker::PhantomData,
  mem::{align_of, size_of},
  ptr::NonNull,
};

#[cfg(test)]
use super::granule::MetadataLayout;
use super::{
  config::{
    BitmapTier, ClassGeom, ClassTable, Config, MAX_SLAB_CLASSES, MIN_GUARANTEED_ALIGN,
    assert_config, bitmap_words,
  },
  error::InitError,
  granule::{DESC_NONE, DescriptorPool, GranulePool, Span, TagMode},
  math::{granule_size, granules_to_bytes},
  options::SlabOptions,
  scrub::scrub,
  stats::SlabStats,
};

/// Sentinel page-relative offset indicating an empty intrusive freelist.
pub(crate) const FREE_NONE: u32 = u32::MAX;

#[cfg(rarena_asan_poison)]
unsafe extern "C" {
  fn __asan_poison_memory_region(addr: *const u8, size: usize);
  fn __asan_unpoison_memory_region(addr: *const u8, size: usize);
}

/// # Safety
/// The caller transfers exclusive ownership of `[start, start + len)` to the allocator.
#[cfg(rarena_asan_poison)]
#[inline]
unsafe fn invalidate(start: NonNull<u8>, len: usize) {
  // SAFETY: The range belongs exclusively to this allocator.
  unsafe { __asan_poison_memory_region(start.as_ptr(), len) };
}

/// # Safety
/// The range remains backed throughout the change in shadow accessibility.
#[cfg(rarena_asan_poison)]
#[inline]
pub(crate) unsafe fn restore(start: NonNull<u8>, len: usize) {
  // SAFETY: The range remains backed throughout the change in accessibility.
  unsafe { __asan_unpoison_memory_region(start.as_ptr(), len) };
}

/// Returns `true` if a slot at `ptr` of length `len` spans complete 8-byte ASan shadow granules.
#[cfg(rarena_asan_poison)]
#[inline]
fn slot_granule_aligned(ptr: NonNull<u8>, len: usize) -> bool {
  (ptr.addr().get() & 7) == 0 && (len & 7) == 0 && len >= 8
}

/// # Safety
/// The caller relinquishes `[ptr, ptr + len)` exclusively.
#[cfg(rarena_asan_poison)]
#[inline]
pub(crate) unsafe fn poison_slot(ptr: NonNull<u8>, len: usize) {
  if slot_granule_aligned(ptr, len) {
    // SAFETY: The slot occupies complete, disjoint 8-byte shadow granules.
    unsafe { invalidate(ptr, len) };
  }
}

/// # Safety
/// The caller owns `[ptr, ptr + len)` and grants access to the next holder.
#[cfg(rarena_asan_poison)]
#[inline]
pub(crate) unsafe fn unpoison_slot(ptr: NonNull<u8>, len: usize) {
  if slot_granule_aligned(ptr, len) {
    // SAFETY: The slot occupies complete, disjoint 8-byte shadow granules.
    unsafe { restore(ptr, len) };
  }
}

/// Poisons a freshly acquired slab page without poisoning shared-granule slot ranges on 32-bit
/// targets whose slot size is not an 8-byte multiple.
///
/// # Safety
/// The caller owns the entire unpoisoned `[page_base, page_base + page_size)` granule exclusively.
#[cfg(rarena_asan_poison)]
#[inline]
pub(crate) unsafe fn poison_fresh_page(page_base: NonNull<u8>, geom: ClassGeom, page_size: usize) {
  let slot_size = geom.slot_size as usize;
  if (slot_size & 7) == 0 {
    // SAFETY: `page_base` and `geom.data_origin` are 8-byte aligned and `slot_size` is an 8-byte
    // multiple, so every slot spans complete 8-byte shadow granules.
    unsafe { invalidate(page_base, page_size) };
    return;
  }
  let data_origin = geom.data_origin as usize;
  if data_origin > 0 {
    // SAFETY: `data_origin` is an 8-byte multiple covering only the page-start bitmap header.
    unsafe { invalidate(page_base, data_origin) };
  }
  let slots_end = data_origin + (geom.slot_cap as usize) * slot_size;
  let tail = slots_end.next_multiple_of(8);
  if tail < page_size {
    // SAFETY: `[tail, page_size)` lies strictly past all slots on complete 8-byte shadow granules.
    unsafe { invalidate(page_base.byte_add(tail), page_size - tail) };
  }
}

/// Returns a bitmask with the lowest `n` bits set (`0..=64`).
#[inline]
pub(crate) const fn mask_low_bits(n: usize) -> u64 {
  if n == 0 {
    0
  } else if n >= 64 {
    u64::MAX
  } else {
    (1u64 << n) - 1
  }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum PageListState {
  Partial = 0,
  Full = 1,
  EmptyCached = 2,
  Retired = 3,
}

/// 64-byte cache-line-aligned descriptor for a single slab page.
///
/// `page_base` is derived from `Region::usable_base` at page commit and remains stable across
/// moves of the owning arena. Freelist and bitmap offsets are page-relative.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub(crate) struct SlabMeta {
  pub(crate) inline_bits: u64,
  pub(crate) magic_mul: u64,
  pub(crate) page_base: NonNull<u8>,
  pub(crate) granule_start: u32,
  pub(crate) slot_size: u32,
  pub(crate) slot_cap: u32,
  pub(crate) used: u32,
  pub(crate) data_origin: u32,
  pub(crate) free_head_off: u32,
  pub(crate) bump_cursor: u32,
  pub(crate) prev: u32,
  pub(crate) next: u32,
  pub(crate) class_idx: u8,
  pub(crate) list_state: PageListState,
  pub(crate) tier: BitmapTier,
  pub(crate) l1_words: u8,
}

const _: () = assert!(size_of::<SlabMeta>() == 64 && align_of::<SlabMeta>() == 64);

impl SlabMeta {
  #[inline]
  pub(crate) fn new<C: Config>(
    span: Span,
    page_base: NonNull<u8>,
    class_idx: u8,
    geom: ClassGeom,
  ) -> Self {
    let inline_bits = if ClassTable::<C>::BITMAP {
      let cap = geom.slot_cap as usize;
      match geom.tier {
        BitmapTier::TierA => mask_low_bits(cap),
        BitmapTier::TierB => mask_low_bits(bitmap_words(cap)),
        BitmapTier::TierC => mask_low_bits(geom.l1_words as usize),
      }
    } else {
      0
    };
    Self {
      inline_bits,
      magic_mul: geom.magic_mul,
      page_base,
      granule_start: span.start,
      slot_size: geom.slot_size,
      slot_cap: geom.slot_cap,
      used: 0,
      data_origin: geom.data_origin,
      free_head_off: FREE_NONE,
      bump_cursor: 0,
      prev: DESC_NONE,
      next: DESC_NONE,
      class_idx,
      list_state: PageListState::Partial,
      tier: geom.tier,
      l1_words: geom.l1_words,
    }
  }
}

/// Disjoint page-memory accessor allowing in-place `SlabMeta` updates while reading or writing
/// page-resident freelist links and bitmap words.
#[derive(Clone, Copy)]
pub(crate) struct SlabAccess {
  #[cfg(rarena_asan_poison)]
  pub(crate) poison: bool,
}

impl SlabAccess {
  /// # Safety
  /// `page_base + off` is a valid aligned `u32` offset inside a free slot of length `slot_size`.
  #[inline(always)]
  unsafe fn read_free_link(self, page_base: NonNull<u8>, off: usize, slot_size: usize) -> u32 {
    // SAFETY: `off` lies inside this live slab page derived from `Region::usable_base`.
    let ptr = unsafe { page_base.byte_add(off) };
    #[cfg(rarena_asan_poison)]
    let repoison = self.poison && slot_granule_aligned(ptr, slot_size);
    #[cfg(not(rarena_asan_poison))]
    let _ = slot_size;
    #[cfg(rarena_asan_poison)]
    if repoison {
      // SAFETY: The 8-byte granule belongs exclusively to this free slot.
      unsafe { restore(ptr, 8) };
    }
    // SAFETY: Every free slot starts with an initialized 4-byte aligned `u32` link.
    let next = unsafe { ptr.cast::<u32>().as_ptr().read() };
    #[cfg(rarena_asan_poison)]
    if repoison {
      // SAFETY: The entire 8-byte granule belongs exclusively to this free slot.
      unsafe { invalidate(ptr, 8) };
    }
    next
  }

  /// # Safety
  /// `page_base + off` is a valid aligned `u32` offset inside a relinquished free slot.
  #[inline(always)]
  unsafe fn write_free_link(self, page_base: NonNull<u8>, off: usize, slot_size: usize, next: u32) {
    // SAFETY: `off` lies inside this live slab page derived from `Region::usable_base`.
    let ptr = unsafe { page_base.byte_add(off) };
    #[cfg(rarena_asan_poison)]
    let repoison = self.poison && slot_granule_aligned(ptr, slot_size);
    #[cfg(not(rarena_asan_poison))]
    let _ = slot_size;
    #[cfg(rarena_asan_poison)]
    if repoison {
      // SAFETY: The 8-byte granule belongs exclusively to this free slot.
      unsafe { restore(ptr, 8) };
    }
    // SAFETY: Every slot is at least `size_of::<usize>() >= 4` bytes and 4-byte aligned.
    unsafe { ptr.cast::<u32>().as_ptr().write(next) };
    #[cfg(rarena_asan_poison)]
    if repoison {
      // SAFETY: The entire 8-byte granule belongs exclusively to this free slot.
      unsafe { invalidate(ptr, 8) };
    }
  }

  /// # Safety
  /// `page_base + off` is an 8-byte aligned offset inside an initialized bitmap word.
  #[inline(always)]
  unsafe fn read_bitmap_u64(self, page_base: NonNull<u8>, off: usize) -> u64 {
    // SAFETY: `off` lies inside the 8-byte aligned page-start bitmap region.
    let ptr = unsafe { page_base.byte_add(off) };
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: This 8-byte aligned granule belongs exclusively to slab bitmap metadata.
      unsafe { restore(ptr, 8) };
    }
    // SAFETY: All page-resident bitmap words are 8-byte aligned and initialized at page creation.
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

  /// Out-of-line 3-level Tier C bitmap slot allocation (`4,097..=262,144` slots/page).
  ///
  /// # Safety
  /// `meta` is a Live `TierC` bitmap descriptor with initialized `l1`/`l2` arrays at `page_base`.
  #[inline(never)]
  unsafe fn alloc_bitmap_tier_c(self, meta: &mut SlabMeta) -> Option<usize> {
    let l0 = meta.inline_bits;
    if l0 == 0 {
      return None;
    }
    let s = l0.trailing_zeros() as usize;
    let l1_off = s * 8;
    // SAFETY: `s` is an occupied summary word index `< S`.
    let l1 = unsafe { self.read_bitmap_u64(meta.page_base, l1_off) };
    if l1 == 0 {
      return None;
    }
    let b1 = l1.trailing_zeros() as usize;
    let w = (s << 6) | b1;
    let l2_off = ((meta.l1_words as usize) + w) * 8;
    // SAFETY: `w` is an occupied leaf word index `< W`.
    let l2 = unsafe { self.read_bitmap_u64(meta.page_base, l2_off) };
    if l2 == 0 {
      return None;
    }
    let b2 = l2.trailing_zeros() as usize;
    let new_l2 = l2 & (l2 - 1);
    // SAFETY: `l2_off` is the exact leaf word read above.
    unsafe { self.write_bitmap_u64(meta.page_base, l2_off, new_l2) };
    if new_l2 == 0 {
      let new_l1 = l1 & (l1 - 1);
      // SAFETY: `l1_off` is the exact summary word read above.
      unsafe { self.write_bitmap_u64(meta.page_base, l1_off, new_l1) };
      if new_l1 == 0 {
        meta.inline_bits = l0 & (l0 - 1);
      }
    }
    let slot_idx = (w << 6) | b2;
    Some((meta.data_origin as usize) + slot_idx * (meta.slot_size as usize))
  }

  /// Out-of-line 3-level Tier C bitmap slot release (`4,097..=262,144` slots/page).
  ///
  /// # Safety
  /// `meta` is a Live `TierC` bitmap descriptor and `slot_idx < meta.slot_cap`.
  #[inline(never)]
  unsafe fn free_bitmap_tier_c(self, meta: &mut SlabMeta, slot_idx: usize) {
    let w = slot_idx >> 6;
    let b2 = slot_idx & 63;
    let s = w >> 6;
    let b1 = w & 63;
    let l2_off = ((meta.l1_words as usize) + w) * 8;
    // SAFETY: `slot_idx < slot_cap <= 262_144` implies `w < W` and `s < S`.
    let l2 = unsafe { self.read_bitmap_u64(meta.page_base, l2_off) };
    // SAFETY: `l2_off` is the exact leaf word read above.
    unsafe { self.write_bitmap_u64(meta.page_base, l2_off, l2 | (1u64 << b2)) };
    if l2 == 0 {
      let l1_off = s * 8;
      // SAFETY: `s < S` is within `[0..S)`.
      let l1 = unsafe { self.read_bitmap_u64(meta.page_base, l1_off) };
      // SAFETY: `l1_off` is the exact summary word read above.
      unsafe { self.write_bitmap_u64(meta.page_base, l1_off, l1 | (1u64 << b1)) };
      if s < 64 {
        meta.inline_bits |= 1u64 << s;
      }
    }
  }

  /// Allocates one free slot from `meta`'s tracker and returns its page-relative byte offset.
  ///
  /// # Safety
  /// `meta` is a Live descriptor for a page with at least one free slot (`used < slot_cap`).
  #[inline(always)]
  pub(crate) unsafe fn tracker_alloc_slot<C: Config>(self, meta: &mut SlabMeta) -> Option<usize> {
    if !ClassTable::<C>::BITMAP {
      let off = meta.free_head_off;
      if off != FREE_NONE {
        // SAFETY: `off` is a valid free-slot offset inside `meta`'s page.
        let next =
          unsafe { self.read_free_link(meta.page_base, off as usize, meta.slot_size as usize) };
        meta.free_head_off = next;
        return Some(off as usize);
      }
      let cursor = meta.bump_cursor;
      let next_cursor = cursor.checked_add(meta.slot_size)?;
      if (next_cursor as usize) > granule_size(C::GRANULE_SHIFT) {
        return None;
      }
      meta.bump_cursor = next_cursor;
      return Some(cursor as usize);
    }

    match meta.tier {
      BitmapTier::TierA => {
        let l2 = meta.inline_bits;
        if l2 == 0 {
          return None;
        }
        let bit = l2.trailing_zeros() as usize;
        meta.inline_bits = l2 & (l2 - 1);
        Some(bit * (meta.slot_size as usize))
      }
      BitmapTier::TierB => {
        let l1 = meta.inline_bits;
        if l1 == 0 {
          return None;
        }
        let w = l1.trailing_zeros() as usize;
        let l2_off = w * 8;
        // SAFETY: `w` is an occupied leaf word index `< W`.
        let l2 = unsafe { self.read_bitmap_u64(meta.page_base, l2_off) };
        if l2 == 0 {
          return None;
        }
        let b = l2.trailing_zeros() as usize;
        let new_l2 = l2 & (l2 - 1);
        // SAFETY: `l2_off` is the exact leaf word read above.
        unsafe { self.write_bitmap_u64(meta.page_base, l2_off, new_l2) };
        if new_l2 == 0 {
          meta.inline_bits = l1 & (l1 - 1);
        }
        let slot_idx = (w << 6) | b;
        Some((meta.data_origin as usize) + slot_idx * (meta.slot_size as usize))
      }
      BitmapTier::TierC => {
        // SAFETY: `meta` is a Live `TierC` descriptor with initialized page-start arrays.
        unsafe { self.alloc_bitmap_tier_c(meta) }
      }
    }
  }

  /// Marks `ptr_off_in_page` free inside `meta`'s tracker.
  ///
  /// # Safety
  /// `ptr_off_in_page` identifies a live allocated slot inside `meta`'s page.
  #[inline(always)]
  pub(crate) unsafe fn tracker_free_slot<C: Config>(
    self,
    meta: &mut SlabMeta,
    ptr_off_in_page: usize,
  ) {
    if !ClassTable::<C>::BITMAP {
      let prev_head = meta.free_head_off;
      // SAFETY: The relinquished slot starts at `page_base + ptr_off_in_page`.
      unsafe {
        self.write_free_link(
          meta.page_base,
          ptr_off_in_page,
          meta.slot_size as usize,
          prev_head,
        )
      };
      meta.free_head_off = ptr_off_in_page as u32;
      return;
    }

    let Some(rel) = ptr_off_in_page.checked_sub(meta.data_origin as usize) else {
      return;
    };
    let slot_idx = (((rel as u64) * meta.magic_mul) >> 40) as usize;
    match meta.tier {
      BitmapTier::TierA => {
        if slot_idx < 64 {
          meta.inline_bits |= 1u64 << slot_idx;
        }
      }
      BitmapTier::TierB => {
        let w = slot_idx >> 6;
        let b = slot_idx & 63;
        let l2_off = w * 8;
        // SAFETY: `slot_idx < slot_cap <= 4096` implies `w < W`.
        let l2 = unsafe { self.read_bitmap_u64(meta.page_base, l2_off) };
        // SAFETY: `l2_off` is the exact leaf word read above.
        unsafe { self.write_bitmap_u64(meta.page_base, l2_off, l2 | (1u64 << b)) };
        if l2 == 0 && w < 64 {
          meta.inline_bits |= 1u64 << w;
        }
      }
      BitmapTier::TierC => {
        // SAFETY: `slot_idx < meta.slot_cap` for this live `TierC` allocation.
        unsafe { self.free_bitmap_tier_c(meta, slot_idx) };
      }
    }
  }
}

/// The blocks of a class that were freed last.
#[derive(Clone, Copy)]
#[repr(C)]
struct Stack {
  base: *mut NonNull<u8>,
  len: u32,
  cap: u32,
}

/// The largest block that has a stack.
const STACK_LARGEST: usize = 8192;

struct StackTables<C>(PhantomData<C>);

impl<C: Config> StackTables<C> {
  /// The class of each size, in steps of 8 bytes.
  const CLASS: [u8; STACK_LARGEST / 8 + 1] = {
    let mut table = [super::config::LUT_NONE; STACK_LARGEST / 8 + 1];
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

  /// The stacks, and their memory.
  fn stacks() -> ([Stack; MAX_SLAB_CLASSES], std::vec::Vec<NonNull<u8>>) {
    let mut stacks = [Stack {
      base: core::ptr::null_mut(),
      len: 0,
      cap: 0,
    }; MAX_SLAB_CLASSES];
    if C::SPIKE_STACK == 0 {
      return (stacks, std::vec::Vec::new());
    }
    let mut slots = std::vec![NonNull::dangling(); C::SPIKE_STACK * C::SIZE_CLASSES.len()];
    let base = slots.as_mut_ptr();
    for (cls, stack) in stacks.iter_mut().enumerate().take(C::SIZE_CLASSES.len()) {
      // A stack takes at most half of the slots of a page. So a page that has only blocks in the stack
      // left always comes down to the length of the stack first.
      let half = ClassTable::<C>::CLASS_GEOM[cls].slot_cap as usize / 2;
      // SAFETY: The memory has room for this many blocks of each class.
      stack.base = unsafe { base.add(cls * C::SPIKE_STACK) };
      stack.cap = C::SPIKE_STACK.min(half) as u32;
    }
    (stacks, slots)
  }
}

/// Small-object slab engine maintaining exact `Partial` / `Full` / `EmptyCached` page-list
/// membership bijection per size class.
#[repr(C)]
pub struct SlabEngine<C> {
  direct_meta: [Option<NonNull<u8>>; 257],
  partial_meta: [Option<NonNull<u8>>; MAX_SLAB_CLASSES],
  /// The first granule of descriptors.
  first_meta_granule: NonNull<u8>,
  partial_head: [u32; MAX_SLAB_CLASSES],
  descriptors: DescriptorPool<SlabMeta>,
  empty_page_cache_limit: usize,
  zero_on_free: bool,
  #[cfg(rarena_asan_poison)]
  poison: bool,
  full_head: [u32; MAX_SLAB_CLASSES],
  empty_head: [u32; MAX_SLAB_CLASSES],
  empty_count: [u32; MAX_SLAB_CLASSES],
  /// The sum of `empty_count`.
  empty_pages: u32,
  /// The class of the page in each granule.
  classes: std::vec::Vec<u8>,
  stacks: [Stack; MAX_SLAB_CLASSES],
  /// The memory of the stacks.
  _slots: std::vec::Vec<NonNull<u8>>,
  _config: PhantomData<C>,
}

impl<C: Config> SlabEngine<C> {
  /// Creates a slab engine without a page, bound to descriptor directory `directory` of `pool`.
  ///
  /// # Safety
  /// `pool` is fresh, `directory` belongs exclusively to this engine, and `pool`'s backing
  /// outlives the returned engine. Every subsequent method call must pair this engine with the
  /// same `pool`. Manual ASan poisoning requires an owned backing.
  pub(crate) unsafe fn new_with_directory(
    pool: &mut GranulePool<C>,
    directory: usize,
    opts: SlabOptions,
    zero_on_free: bool,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Result<Self, InitError> {
    const {
      assert_config::<C>();
    }
    // SAFETY: The caller exclusively claims `directory` in `pool`.
    let descriptors = unsafe { DescriptorPool::new(pool, directory, 1 << 30)? };
    let (stacks, slots) = StackTables::<C>::stacks();
    Ok(Self {
      direct_meta: [None; 257],
      partial_meta: [None; MAX_SLAB_CLASSES],
      // SAFETY: The pool has at least one granule of descriptors.
      first_meta_granule: unsafe { descriptors.slot_ptr_const::<C>(0) },
      partial_head: [DESC_NONE; MAX_SLAB_CLASSES],
      descriptors,
      empty_page_cache_limit: opts.empty_page_cache_limit(),
      zero_on_free,
      #[cfg(rarena_asan_poison)]
      poison,
      full_head: [DESC_NONE; MAX_SLAB_CLASSES],
      empty_head: [DESC_NONE; MAX_SLAB_CLASSES],
      empty_count: [0; MAX_SLAB_CLASSES],
      empty_pages: 0,
      classes: std::vec![super::config::LUT_NONE; pool.num_data_granules() as usize],
      stacks,
      _slots: slots,
      _config: PhantomData,
    })
  }

  pub(crate) fn classes(&self) -> *const u8 {
    self.classes.as_ptr()
  }

  #[inline(always)]
  fn access(&self) -> SlabAccess {
    SlabAccess {
      #[cfg(rarena_asan_poison)]
      poison: self.poison,
    }
  }

  /// Counts total live slab allocations across all active `Partial` and `Full` pages.
  pub(crate) fn slab_region_live_allocs(&self) -> usize {
    let mut live = 0usize;
    let class_count = C::SIZE_CLASSES.len();
    for cls in 0..class_count {
      let mut cur = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
      while cur != DESC_NONE {
        // SAFETY: Every node on `partial_head[cls]` is a Live descriptor.
        let meta = unsafe { self.descriptors.get(cur) };
        live = live.saturating_add(meta.used as usize);
        cur = meta.next;
      }
      let mut cur = self.full_head.get(cls).copied().unwrap_or(DESC_NONE);
      while cur != DESC_NONE {
        // SAFETY: Every node on `full_head[cls]` is a Live descriptor.
        let meta = unsafe { self.descriptors.get(cur) };
        live = live.saturating_add(meta.used as usize);
        cur = meta.next;
      }
    }
    live - self.kept().0
  }

  /// How many blocks are in the stacks, and their bytes.
  fn kept(&self) -> (usize, usize) {
    let mut kept = (0, 0);
    for (stack, &size) in self.stacks.iter().zip(C::SIZE_CLASSES) {
      kept.0 += stack.len as usize;
      kept.1 += stack.len as usize * size;
    }
    kept
  }

  /// Gives every block in a stack back to its page.
  #[cold]
  #[inline(never)]
  fn flush_stacks(&mut self, pool: &mut GranulePool<C>) {
    for cls in 0..C::SIZE_CLASSES.len() {
      self.flush_stack(pool, cls);
    }
  }

  fn flush_stack(&mut self, pool: &mut GranulePool<C>, cls: usize) {
    while self.stacks[cls].len != 0 {
      self.stacks[cls].len -= 1;
      let stack = self.stacks[cls];
      // SAFETY: `len` says how many blocks are in the stack.
      let addr = unsafe { stack.base.add(stack.len as usize).read() }
        .addr()
        .get();
      let id = pool
        .page_entry_for_addr(addr)
        .and_then(|(_, entry)| entry.slab_id());
      // SAFETY: The block is a used slot of the page that the page map names.
      unsafe { self.free_slot(pool, id.unwrap(), addr, |_| ()) };
    }
  }

  /// Makes the page `pid` empty, if its used slots are the blocks in the stack of its class.
  #[cold]
  #[inline(never)]
  fn drop_stack(&mut self, pool: &mut GranulePool<C>, cls: usize, pid: u32) {
    // SAFETY: `pid` is the Live descriptor of a page with used slots.
    let meta_ptr = unsafe { self.meta_ptr_fast(pid) }.cast::<SlabMeta>();
    // SAFETY: As above.
    let page = unsafe { meta_ptr.as_ref() }.page_base.addr().get();
    let stack = &mut self.stacks[cls];
    for at in 0..stack.len as usize {
      // SAFETY: `len` says how many blocks are in the stack.
      let block = unsafe { stack.base.add(at).read() }.addr().get();
      if block & !(granule_size(C::GRANULE_SHIFT) - 1) != page {
        return;
      }
    }
    if ClassTable::<C>::BITMAP {
      self.flush_stack(pool, cls);
      return;
    }
    stack.len = 0;
    // SAFETY: As above.
    unsafe { (*meta_ptr.as_ptr()).used = 0 };
    self.transition_on_dealloc(pool, cls, pid, 0);
  }

  #[cfg(any(feature = "std", feature = "alloc"))]
  #[inline]
  pub(crate) fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }

  #[inline]
  pub(crate) fn descriptor_bytes(&self) -> usize {
    granules_to_bytes(self.descriptors.meta_granules(), C::GRANULE_SHIFT).unwrap_or(0)
  }

  /// Resolves the root-derived `SlabMeta` pointer for Live descriptor `pid`.
  ///
  /// # Safety
  /// `pid` is a Live descriptor owned by `self.descriptors`.
  #[inline(always)]
  unsafe fn meta_ptr_fast(&self, pid: u32) -> NonNull<u8> {
    if (pid as usize) < (1usize << (C::GRANULE_SHIFT - 6)) {
      // SAFETY: `pid` lies in the first granule of descriptors, which have 64 bytes each.
      unsafe {
        self
          .first_meta_granule
          .byte_add((pid as usize) * size_of::<SlabMeta>())
      }
    } else {
      // SAFETY: `pid` is a Live descriptor owned by `self.descriptors`.
      unsafe { self.descriptors.slot_ptr_const::<C>(pid) }
    }
  }

  /// Writes `ptr` into `partial_meta[cls]` and its contiguous `direct_meta` slice.
  #[inline(always)]
  fn set_partial_cache_ptr(&mut self, cls: usize, ptr: Option<NonNull<u8>>) {
    if let Some(slot) = self.partial_meta.get_mut(cls) {
      *slot = ptr;
    }
    if let Some(geom) = ClassTable::<C>::CLASS_GEOM.get(cls) {
      let start = geom.lut_start as usize;
      let end = geom.lut_end as usize;
      if start < end
        && let Some(slice) = self.direct_meta.get_mut(start..end)
      {
        slice.fill(ptr);
      }
    }
  }

  /// Synchronizes `partial_meta[cls]` and its contiguous `direct_meta` slice with `partial_head[cls]`.
  #[inline]
  fn sync_partial_cache(&mut self, cls: usize) {
    let head = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
    let ptr = if head != DESC_NONE {
      // SAFETY: `head` is a Live descriptor owned by `self.descriptors`.
      Some(unsafe { self.meta_ptr_fast(head) })
    } else {
      None
    };
    self.set_partial_cache_ptr(cls, ptr);
  }

  /// Initializes page-resident `l1`/`l2` bitmap words on a fresh unpoisoned granule.
  ///
  /// # Safety
  /// `meta` describes a freshly acquired, unpoisoned page with a bitmap.
  pub(crate) unsafe fn init_fresh_bitmap_words(meta: &SlabMeta) {
    let cap = meta.slot_cap as usize;
    match meta.tier {
      BitmapTier::TierA => {}
      BitmapTier::TierB => {
        let w = bitmap_words(cap);
        let last = w.saturating_sub(1);
        let tail_bits = cap.saturating_sub(last * 64);
        // SAFETY: `[0 .. 8 * w)` at `page_base` is an unpoisoned aligned `u64` array.
        unsafe {
          let base = meta.page_base.cast::<u64>().as_ptr();
          for i in 0..last {
            base.add(i).write(u64::MAX);
          }
          base.add(last).write(mask_low_bits(tail_bits));
        }
      }
      BitmapTier::TierC => {
        let w = bitmap_words(cap);
        let s = meta.l1_words as usize;
        let last_s = s.saturating_sub(1);
        let last_w = w.saturating_sub(1);
        let l1_tail = w.saturating_sub(last_s * 64);
        let l2_tail = cap.saturating_sub(last_w * 64);
        // SAFETY: `[0 .. 8 * (s + w))` at `page_base` is an unpoisoned aligned `u64` array.
        unsafe {
          let base = meta.page_base.cast::<u64>().as_ptr();
          for i in 0..last_s {
            base.add(i).write(u64::MAX);
          }
          base.add(last_s).write(mask_low_bits(l1_tail));
          let l2 = base.add(s);
          for i in 0..last_w {
            l2.add(i).write(u64::MAX);
          }
          l2.add(last_w).write(mask_low_bits(l2_tail));
        }
      }
    }
  }

  #[inline]
  fn push_front(
    heads: &mut [u32; MAX_SLAB_CLASSES],
    descriptors: &mut DescriptorPool<SlabMeta>,
    cls: usize,
    id: u32,
    state: PageListState,
  ) {
    let Some(head_slot) = heads.get_mut(cls) else {
      return;
    };
    let old_head = *head_slot;
    *head_slot = id;
    {
      // SAFETY: `id` is a Live descriptor owned by this engine.
      let meta = unsafe { descriptors.get_mut(id) };
      meta.prev = DESC_NONE;
      meta.next = old_head;
      meta.list_state = state;
    }
    if old_head != DESC_NONE {
      // SAFETY: `old_head` is a Live descriptor previously at the head of this list.
      unsafe { descriptors.get_mut(old_head) }.prev = id;
    }
  }

  fn unlink(
    heads: &mut [u32; MAX_SLAB_CLASSES],
    descriptors: &mut DescriptorPool<SlabMeta>,
    cls: usize,
    id: u32,
  ) {
    let (prev, next) = {
      // SAFETY: `id` is a Live descriptor currently linked in `heads[cls]`.
      let meta = unsafe { descriptors.get_mut(id) };
      let p = meta.prev;
      let n = meta.next;
      meta.prev = DESC_NONE;
      meta.next = DESC_NONE;
      (p, n)
    };
    if prev != DESC_NONE {
      // SAFETY: `prev` is a Live descriptor in the same doubly-linked list.
      unsafe { descriptors.get_mut(prev) }.next = next;
    } else if let Some(head_slot) = heads.get_mut(cls) {
      *head_slot = next;
    }
    if next != DESC_NONE {
      // SAFETY: `next` is a Live descriptor in the same doubly-linked list.
      unsafe { descriptors.get_mut(next) }.prev = prev;
    }
  }

  #[cold]
  #[inline(never)]
  fn move_partial_head_to_full(&mut self, cls: usize) {
    let pid = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
    if pid != DESC_NONE {
      Self::unlink(&mut self.partial_head, &mut self.descriptors, cls, pid);
      self.sync_partial_cache(cls);
      Self::push_front(
        &mut self.full_head,
        &mut self.descriptors,
        cls,
        pid,
        PageListState::Full,
      );
    }
  }

  #[cold]
  #[inline(never)]
  fn retire_page(&mut self, pool: &mut GranulePool<C>, pid: u32) {
    let (granule_start, page_base) = {
      // SAFETY: `pid` is a detached Live descriptor with `used == 0`.
      let meta = unsafe { self.descriptors.get_mut(pid) };
      meta.list_state = PageListState::Retired;
      (meta.granule_start, meta.page_base)
    };
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: The entire retired granule returns to the pool and must be accessible for reuse.
      unsafe { restore(page_base, granule_size(C::GRANULE_SHIFT)) };
    }
    #[cfg(not(rarena_asan_poison))]
    let _ = page_base;
    self.classes[granule_start as usize] = super::config::LUT_NONE;
    pool.release_span(granule_start, 1);
    // SAFETY: `pid` is unlinked from all lists and its PageMap entry has been cleared.
    unsafe { self.descriptors.retire_id(pid) };
  }

  /// Reactivates the cached empty head `pid` for `cls` into `partial_head[cls]`.
  #[inline(always)]
  fn reactivate_empty_page(&mut self, cls: usize, pid: u32) -> NonNull<u8> {
    // SAFETY: `pid` is the Live head of `empty_head[cls]`.
    let meta_ptr = unsafe { self.meta_ptr_fast(pid) };
    let old_partial = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
    // SAFETY: `meta_ptr` uniquely refers to the Live descriptor `pid`.
    let next_empty = unsafe {
      let meta = meta_ptr.cast::<SlabMeta>().as_mut();
      let next_empty = meta.next;
      meta.prev = DESC_NONE;
      meta.next = old_partial;
      meta.list_state = PageListState::Partial;
      next_empty
    };
    if let Some(slot) = self.empty_head.get_mut(cls) {
      *slot = next_empty;
    }
    if next_empty != DESC_NONE {
      // SAFETY: `next_empty` is a distinct Live descriptor previously following `pid`.
      unsafe { self.meta_ptr_fast(next_empty).cast::<SlabMeta>().as_mut() }.prev = DESC_NONE;
    }
    if let Some(cnt) = self.empty_count.get_mut(cls) {
      *cnt -= 1;
      self.empty_pages -= 1;
    }
    if let Some(slot) = self.partial_head.get_mut(cls) {
      *slot = pid;
    }
    if old_partial != DESC_NONE {
      // SAFETY: `old_partial` is a distinct Live descriptor previously at `partial_head[cls]`.
      unsafe { self.meta_ptr_fast(old_partial).cast::<SlabMeta>().as_mut() }.prev = pid;
    }
    self.set_partial_cache_ptr(cls, Some(meta_ptr));
    meta_ptr
  }

  /// Acquires a fresh slab page from `pool` when both `partial_head[cls]` and `empty_head[cls]`
  /// are empty, links it at `partial_head[cls]`, and returns its root-derived `SlabMeta` pointer.
  #[cold]
  #[inline(never)]
  fn acquire_fresh_page(
    &mut self,
    pool: &mut GranulePool<C>,
    cls: usize,
  ) -> Result<NonNull<u8>, AllocError> {
    let geom = ClassTable::<C>::CLASS_GEOM
      .get(cls)
      .copied()
      .ok_or(AllocError)?;
    // SAFETY: Offset 0 is `Region::usable_base`.
    let root = unsafe { pool.ptr_at(0) };
    let (pid, _) = self.descriptors.acquire(
      pool,
      1,
      granule_size(C::GRANULE_SHIFT),
      TagMode::SmallSlab,
      |span| Ok(span.offset),
      |span, _| {
        // SAFETY: `span.offset` lies within `pool`'s operational window from `root`.
        let page_base = unsafe { root.byte_add(span.offset) };
        SlabMeta::new::<C>(span, page_base, cls as u8, geom)
      },
    )?;
    if ClassTable::<C>::BITMAP {
      // SAFETY: `pid` was just committed and its granule is currently unpoisoned.
      let meta = unsafe { self.descriptors.get(pid) };
      // SAFETY: `meta` names the freshly acquired bitmap page.
      unsafe { Self::init_fresh_bitmap_words(meta) };
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: `pid` owns the entire fresh granule exclusively.
      let page_base = unsafe { self.descriptors.get(pid) }.page_base;
      // SAFETY: The freshly acquired granule is exclusively owned and unpoisoned.
      unsafe { poison_fresh_page(page_base, geom, granule_size(C::GRANULE_SHIFT)) };
    }
    Self::push_front(
      &mut self.partial_head,
      &mut self.descriptors,
      cls,
      pid,
      PageListState::Partial,
    );
    // SAFETY: `pid` is a Live descriptor just linked at `partial_head[cls]`.
    let granule_start = unsafe { self.descriptors.get(pid) }.granule_start;
    self.classes[granule_start as usize] = cls as u8;
    // SAFETY: `pid` is a Live descriptor just linked at `partial_head[cls]`.
    let meta_ptr = unsafe { self.meta_ptr_fast(pid) };
    self.set_partial_cache_ptr(cls, Some(meta_ptr));
    Ok(meta_ptr)
  }

  /// The index of a layout in `direct_meta`, if it is small enough for that table.
  #[inline(always)]
  fn direct_index(layout: Layout) -> Option<usize> {
    let small = layout.size() <= 256 * MIN_GUARANTEED_ALIGN;
    (small && layout.align() <= MIN_GUARANTEED_ALIGN).then(|| {
      (layout.size() + (MIN_GUARANTEED_ALIGN - 1)) >> MIN_GUARANTEED_ALIGN.trailing_zeros()
    })
  }

  /// Allocates a slot fitting `layout` using direct-mapped peek-not-pop `Partial` lookup, and nothing
  /// else.
  #[inline(always)]
  pub(crate) fn allocate_at_hand(&mut self, layout: Layout, zeroed: bool) -> Option<NonNull<[u8]>> {
    if C::SPIKE_STACK != 0 {
      if layout.size().wrapping_sub(1) >= STACK_LARGEST || layout.align() > MIN_GUARANTEED_ALIGN {
        return None;
      }
      let classes = &StackTables::<C>::CLASS;
      let cls = classes[(layout.size() + 7) >> 3] as usize;
      if cls >= MAX_SLAB_CLASSES {
        return None;
      }
      let stack = &mut self.stacks[cls];
      if stack.len != 0 {
        let len = stack.len - 1;
        stack.len = len;
        // SAFETY: `len` says how many blocks are in the stack.
        let block = unsafe { stack.base.add(len as usize).read() };
        let sizes = &StackTables::<C>::SIZE;
        let size = sizes[cls];
        #[cfg(rarena_asan_poison)]
        if self.poison {
          // SAFETY: The block belongs to the caller from here on.
          unsafe { unpoison_slot(block, size) };
        }
        if zeroed {
          // SAFETY: The block is a free slot of this size.
          unsafe { block.as_ptr().write_bytes(0, size) };
        }
        return Some(NonNull::slice_from_raw_parts(block, size));
      }
      let meta = self.partial_meta[cls]?;
      return self.allocate_in_page(meta, zeroed).ok();
    }
    let meta = self
      .direct_meta
      .get(Self::direct_index(layout)?)
      .copied()??;
    self.allocate_in_page(meta, zeroed).ok()
  }

  /// Whether a slot of some class can fit `layout`.
  #[inline(always)]
  pub(crate) fn may_fit(layout: Layout) -> bool {
    layout.size().max(layout.align()) <= ClassTable::<C>::LARGEST
  }

  /// Allocates a slot fitting `layout` in a page that the engine has: a `Partial` one, or an empty one
  /// that it has kept.
  #[inline(always)]
  pub(crate) fn allocate_cached(&mut self, layout: Layout, zeroed: bool) -> Option<NonNull<[u8]>> {
    let cls = ClassTable::<C>::class_for(layout.size(), layout.align())?;
    let meta = match self.partial_meta.get(cls).copied()? {
      Some(meta) => meta,
      None => {
        let empty_id = self.empty_head.get(cls).copied()?;
        if empty_id == DESC_NONE {
          return None;
        }
        self.reactivate_empty_page(cls, empty_id)
      }
    };
    self.allocate_in_page(meta, zeroed).ok()
  }

  /// Allocates a slot fitting `layout` in a fresh page.
  #[inline]
  pub(crate) fn allocate_fresh(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    let cls = ClassTable::<C>::class_for(layout.size(), layout.align()).ok_or(AllocError)?;
    let meta = self.acquire_fresh_page(pool, cls)?;
    self.allocate_in_page(meta, zeroed)
  }

  /// Allocates a slot fitting `layout`, wherever there is one.
  #[cfg(test)]
  pub(crate) fn allocate(
    &mut self,
    pool: &mut GranulePool<C>,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    match self.allocate_cached(layout, zeroed) {
      Some(block) => Ok(block),
      None => self.allocate_fresh(pool, layout, zeroed),
    }
  }

  /// Allocates a slot of the `Partial` page with the descriptor `meta_raw`.
  #[inline(always)]
  fn allocate_in_page(
    &mut self,
    meta_raw: NonNull<u8>,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    // Keep `partial_head[cls]` linked across the allocation unless this slot fills the page.
    let access = self.access();
    let (slot_ptr, slot_size, became_full, cls) = {
      // SAFETY: `meta_raw` is a Live `Partial` descriptor (`used < slot_cap`).
      let meta = unsafe { meta_raw.cast::<SlabMeta>().as_mut() };
      // SAFETY: `meta` describes a page with at least one free slot (`slot_cap >= 2`).
      let slot_off = unsafe { access.tracker_alloc_slot::<C>(meta) }.ok_or(AllocError)?;
      let next_used = meta.used.wrapping_add(1);
      meta.used = next_used;
      let became_full = next_used == meta.slot_cap;
      // SAFETY: `slot_off` lies within `[0 .. granule_size(C::GRANULE_SHIFT))` of this live page.
      let ptr = unsafe { meta.page_base.byte_add(slot_off) };
      (
        ptr,
        meta.slot_size as usize,
        became_full,
        meta.class_idx as usize,
      )
    };
    if became_full {
      self.move_partial_head_to_full(cls);
    }
    #[cfg(rarena_asan_poison)]
    if self.poison {
      // SAFETY: The allocated slot belongs exclusively to the caller.
      unsafe { unpoison_slot(slot_ptr, slot_size) };
    }
    if zeroed {
      // SAFETY: The caller exclusively owns `0..slot_size`.
      unsafe { slot_ptr.as_ptr().write_bytes(0, slot_size) };
    }
    Ok(NonNull::slice_from_raw_parts(slot_ptr, slot_size))
  }

  /// Returns the physical slot size for a live slab page descriptor `pid`.
  ///
  /// # Safety
  /// `pid` came from `PageMapEntry::SmallSlab(pid)` for a currently live slab allocation.
  #[inline(always)]
  pub(crate) unsafe fn live_slot_size_by_id(&self, pid: u32) -> usize {
    // SAFETY: `pid` came from `PageMapEntry::SmallSlab(pid)` for this live slot.
    unsafe { self.meta_ptr_fast(pid).cast::<SlabMeta>().as_ref() }.slot_size as usize
  }

  #[inline(never)]
  fn transition_on_dealloc(&mut self, pool: &mut GranulePool<C>, cls: usize, pid: u32, used: u32) {
    // SAFETY: `pid` is the Live descriptor undergoing occupancy transition.
    let meta_ptr = unsafe { self.meta_ptr_fast(pid) };
    if C::SPIKE_LAZY && used == 0 {
      // SAFETY: `meta_ptr` uniquely refers to the Live `Partial` descriptor `pid`.
      let meta = unsafe { meta_ptr.cast::<SlabMeta>().as_mut() };
      if meta.prev == DESC_NONE && meta.next == DESC_NONE {
        if !ClassTable::<C>::BITMAP {
          meta.free_head_off = FREE_NONE;
          meta.bump_cursor = 0;
        }
        return;
      }
    }
    if used == 0 {
      // SAFETY: `meta_ptr` uniquely refers to the Live `Partial` descriptor `pid`.
      let (prev, next) = unsafe {
        let meta = meta_ptr.cast::<SlabMeta>().as_mut();
        let p = meta.prev;
        let n = meta.next;
        meta.prev = DESC_NONE;
        meta.next = DESC_NONE;
        (p, n)
      };
      if prev != DESC_NONE {
        // SAFETY: `prev` is a distinct Live descriptor preceding `pid` in `partial_head[cls]`.
        unsafe { self.meta_ptr_fast(prev).cast::<SlabMeta>().as_mut() }.next = next;
      } else {
        if let Some(slot) = self.partial_head.get_mut(cls) {
          *slot = next;
        }
        // SAFETY: When present, `next` is a Live descriptor in `partial_head[cls]`.
        let next_ptr = (next != DESC_NONE).then(|| unsafe { self.meta_ptr_fast(next) });
        self.set_partial_cache_ptr(cls, next_ptr);
      }
      if next != DESC_NONE {
        // SAFETY: `next` is a distinct Live descriptor following `pid` in `partial_head[cls]`.
        unsafe { self.meta_ptr_fast(next).cast::<SlabMeta>().as_mut() }.prev = prev;
      }
      let cached = self.empty_count.get(cls).copied().unwrap_or(0) as usize;
      if cached < self.empty_page_cache_limit {
        let old_empty = self.empty_head.get(cls).copied().unwrap_or(DESC_NONE);
        // SAFETY: `meta_ptr` uniquely refers to the detached Live empty descriptor `pid`.
        unsafe {
          let meta = meta_ptr.cast::<SlabMeta>().as_mut();
          if !ClassTable::<C>::BITMAP {
            meta.free_head_off = FREE_NONE;
            meta.bump_cursor = 0;
          }
          meta.prev = DESC_NONE;
          meta.next = old_empty;
          meta.list_state = PageListState::EmptyCached;
        }
        if let Some(slot) = self.empty_head.get_mut(cls) {
          *slot = pid;
        }
        if old_empty != DESC_NONE {
          // SAFETY: `old_empty` is a distinct Live descriptor previously at `empty_head[cls]`.
          unsafe { self.meta_ptr_fast(old_empty).cast::<SlabMeta>().as_mut() }.prev = pid;
        }
        if let Some(cnt) = self.empty_count.get_mut(cls) {
          *cnt += 1;
          self.empty_pages += 1;
        }
      } else {
        self.retire_page(pool, pid);
      }
    } else {
      // SAFETY: `meta_ptr` uniquely refers to the Live `Full` descriptor `pid`.
      let (prev, next) = unsafe {
        let meta = meta_ptr.cast::<SlabMeta>().as_mut();
        let p = meta.prev;
        let n = meta.next;
        (p, n)
      };
      if prev != DESC_NONE {
        // SAFETY: `prev` is a distinct Live descriptor preceding `pid` in `full_head[cls]`.
        unsafe { self.meta_ptr_fast(prev).cast::<SlabMeta>().as_mut() }.next = next;
      } else if let Some(slot) = self.full_head.get_mut(cls) {
        *slot = next;
      }
      if next != DESC_NONE {
        // SAFETY: `next` is a distinct Live descriptor following `pid` in `full_head[cls]`.
        unsafe { self.meta_ptr_fast(next).cast::<SlabMeta>().as_mut() }.prev = prev;
      }
      let old_partial = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
      // SAFETY: `meta_ptr` uniquely refers to the detached Live descriptor `pid`.
      unsafe {
        let meta = meta_ptr.cast::<SlabMeta>().as_mut();
        meta.prev = DESC_NONE;
        meta.next = old_partial;
        meta.list_state = PageListState::Partial;
      }
      if let Some(slot) = self.partial_head.get_mut(cls) {
        *slot = pid;
      }
      if old_partial != DESC_NONE {
        // SAFETY: `old_partial` is a distinct Live descriptor previously at `partial_head[cls]`.
        unsafe { self.meta_ptr_fast(old_partial).cast::<SlabMeta>().as_mut() }.prev = pid;
      }
      self.set_partial_cache_ptr(cls, Some(meta_ptr));
    }
  }

  /// Deallocates the live slab slot at `addr` given its already-resolved descriptor ID `pid`.
  ///
  /// `freed` gets the size of the slot before the rare work begins. So nothing has to survive that
  /// work, and a free that has none saves no registers.
  ///
  /// # Safety
  /// `pid` came from `PageMapEntry::SmallSlab(pid)` for the live, exclusively owned slab slot at
  /// `addr` in `pool`.
  #[inline(always)]
  pub(crate) unsafe fn deallocate_with_id(
    &mut self,
    pool: &mut GranulePool<C>,
    pid: u32,
    addr: usize,
    freed: impl FnOnce(usize),
  ) {
    if C::SPIKE_STACK == 0 {
      // SAFETY: Forwarded unchanged.
      unsafe { self.free_slot(pool, pid, addr, freed) };
      return;
    }
    // SAFETY: `pid` came from `PageMapEntry::SmallSlab(pid)` for this live slot.
    let meta = unsafe { self.meta_ptr_fast(pid).cast::<SlabMeta>().as_ref() };
    let cls = meta.class_idx as usize & (MAX_SLAB_CLASSES - 1);
    let stack = &mut self.stacks[cls];
    if stack.len != stack.cap {
      let off = addr & (granule_size(C::GRANULE_SHIFT) - 1);
      let size = meta.slot_size as usize;
      // SAFETY: The slot lies in this page.
      let block = unsafe { meta.page_base.byte_add(off) };
      if self.zero_on_free {
        // SAFETY: The caller has given up the slot.
        unsafe { scrub(block, size) };
      }
      #[cfg(rarena_asan_poison)]
      if self.poison {
        // SAFETY: As above.
        unsafe { poison_slot(block, size) };
      }
      // SAFETY: The stack has room.
      unsafe { stack.base.add(stack.len as usize).write(block) };
      stack.len += 1;
      freed(size);
      return;
    }
    let full = stack.cap;
    // SAFETY: Forwarded unchanged.
    let used = unsafe { self.free_slot(pool, pid, addr, freed) };
    if C::SPIKE_DROP && used == full && used != 0 {
      self.drop_stack(pool, cls, pid);
    }
  }

  /// Gives a slot back to its page, and returns how many are still used there.
  ///
  /// # Safety
  /// As for [`Self::deallocate_with_id`].
  #[inline(always)]
  unsafe fn free_slot(
    &mut self,
    pool: &mut GranulePool<C>,
    pid: u32,
    addr: usize,
    freed: impl FnOnce(usize),
  ) -> u32 {
    let ptr_off_in_page = addr & (granule_size(C::GRANULE_SHIFT) - 1);
    let access = self.access();
    let zero_on_free = self.zero_on_free;
    let (used, cap, cls) = {
      // SAFETY: `pid` came from `PageMapEntry::SmallSlab(pid)` for this live slot.
      let meta = unsafe { self.meta_ptr_fast(pid).cast::<SlabMeta>().as_mut() };
      let slot_size = meta.slot_size as usize;
      // SAFETY: `ptr_off_in_page` lies inside `meta`'s live page.
      let slot_ptr = unsafe { meta.page_base.byte_add(ptr_off_in_page) };
      if zero_on_free {
        // SAFETY: Scrub `0..slot_size` BEFORE writing freelist link or updating bitmap bits.
        unsafe { scrub(slot_ptr, slot_size) };
      }
      #[cfg(rarena_asan_poison)]
      if access.poison {
        // SAFETY: Poison relinquished slot before returning it to the tracker.
        unsafe { poison_slot(slot_ptr, slot_size) };
      }
      // SAFETY: `ptr_off_in_page` is a live allocated slot offset in `meta`'s page.
      unsafe { access.tracker_free_slot::<C>(meta, ptr_off_in_page) };
      let used = meta.used.wrapping_sub(1);
      meta.used = used;
      freed(meta.slot_size as usize);
      (used, meta.slot_cap, meta.class_idx as usize)
    };
    // Since `cap >= 2`, `used == 0 || used == cap - 1` iff `used.wrapping_sub(1) >= cap - 2`.
    if used.wrapping_sub(1) >= cap.wrapping_sub(2) {
      self.transition_on_dealloc(pool, cls, pid, used);
    }
    used
  }

  /// Attempts an in-place resize given an already-resolved descriptor ID `pid`.
  ///
  /// Succeeds iff `new.size() <= meta.slot_size && (addr & (new.align() - 1)) == 0`.
  ///
  /// # Safety
  /// `pid` came from `PageMapEntry::SmallSlab(pid)` for the live, exclusively owned slot at `addr`
  /// fitting `old`, and `new` satisfies `Allocator`'s resize direction precondition.
  #[inline(always)]
  pub(crate) unsafe fn resize_in_place_by_id(
    &self,
    pid: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    grow_zeroed: bool,
  ) -> Option<NonNull<[u8]>> {
    // SAFETY: `pid` is a Live descriptor for this live allocation.
    let meta = unsafe { self.meta_ptr_fast(pid).cast::<SlabMeta>().as_ref() };
    let slot_size = meta.slot_size as usize;
    if new.size() <= slot_size && (addr & (new.align() - 1)) == 0 {
      let ptr_off_in_page = addr & (granule_size(C::GRANULE_SHIFT) - 1);
      // SAFETY: `ptr_off_in_page` is the verified in-page offset of this live slot.
      let ptr = unsafe { meta.page_base.byte_add(ptr_off_in_page) };
      if grow_zeroed {
        // SAFETY: `old` fits inside `0..slot_size` and the caller owns the entire slot.
        unsafe {
          ptr
            .byte_add(old.size())
            .as_ptr()
            .write_bytes(0, slot_size - old.size());
        }
      }
      return Some(NonNull::slice_from_raw_parts(ptr, slot_size));
    }
    None
  }

  /// Trims each class's `EmptyCached` list down to `target_limit`, returning flushed bytes.
  pub(crate) fn trim_empty_cache(
    &mut self,
    pool: &mut GranulePool<C>,
    target_limit: usize,
  ) -> usize {
    let mut returned_pages = 0usize;
    let class_count = C::SIZE_CLASSES.len();
    for cls in 0..class_count {
      while (self.empty_count.get(cls).copied().unwrap_or(0) as usize) > target_limit {
        let Some(pid) = self.empty_head.get(cls).copied() else {
          break;
        };
        if pid == DESC_NONE {
          break;
        }
        Self::unlink(&mut self.empty_head, &mut self.descriptors, cls, pid);
        if let Some(cnt) = self.empty_count.get_mut(cls) {
          *cnt -= 1;
          self.empty_pages -= 1;
        }
        self.retire_page(pool, pid);
        returned_pages += 1;
      }
    }
    returned_pages.saturating_mul(granule_size(C::GRANULE_SHIFT))
  }

  /// Whether a purge would give a page back.
  #[inline]
  pub(crate) fn has_empty_pages(&self) -> bool {
    self.empty_pages != 0 || (C::SPIKE_STACK != 0 && self.kept().0 != 0)
  }

  /// Flushes all `EmptyCached` slab pages back to `GranulePool`, returning flushed bytes.
  pub(crate) fn purge_to_pool(&mut self, pool: &mut GranulePool<C>) -> usize {
    if C::SPIKE_STACK != 0 {
      self.flush_stacks(pool);
    }
    self.trim_empty_cache(pool, 0)
  }

  /// Updates the per-class cached empty-page limit and immediately retires any excess cached pages.
  pub(crate) fn set_empty_page_cache_limit(
    &mut self,
    pool: &mut GranulePool<C>,
    limit: usize,
  ) -> usize {
    let old = core::mem::replace(&mut self.empty_page_cache_limit, limit);
    self.trim_empty_cache(pool, limit);
    old
  }

  /// Collects slow-path occupancy statistics across all slab page lists.
  pub(crate) fn stats(&self) -> SlabStats {
    let mut partial_pages = 0usize;
    let mut full_pages = 0usize;
    let mut empty_cached_pages = 0usize;
    let mut live_slots = 0usize;
    let mut live_slot_bytes = 0usize;
    let mut free_slots_in_partial_pages = 0usize;

    let class_count = C::SIZE_CLASSES.len();
    for cls in 0..class_count {
      let mut cur = self.partial_head.get(cls).copied().unwrap_or(DESC_NONE);
      while cur != DESC_NONE {
        // SAFETY: Every node on `partial_head[cls]` is a Live descriptor.
        let meta = unsafe { self.descriptors.get(cur) };
        partial_pages += 1;
        let used = meta.used as usize;
        live_slots += used;
        live_slot_bytes =
          live_slot_bytes.saturating_add(used.saturating_mul(meta.slot_size as usize));
        free_slots_in_partial_pages =
          free_slots_in_partial_pages.saturating_add((meta.slot_cap as usize).saturating_sub(used));
        cur = meta.next;
      }

      let mut cur = self.full_head.get(cls).copied().unwrap_or(DESC_NONE);
      while cur != DESC_NONE {
        // SAFETY: Every node on `full_head[cls]` is a Live descriptor.
        let meta = unsafe { self.descriptors.get(cur) };
        full_pages += 1;
        let used = meta.used as usize;
        live_slots += used;
        live_slot_bytes =
          live_slot_bytes.saturating_add(used.saturating_mul(meta.slot_size as usize));
        cur = meta.next;
      }

      empty_cached_pages += self.empty_count.get(cls).copied().unwrap_or(0) as usize;
    }
    let kept = self.kept();
    live_slots -= kept.0;
    live_slot_bytes -= kept.1;

    SlabStats {
      class_count,
      partial_pages,
      full_pages,
      empty_cached_pages,
      empty_page_cache_limit: self.empty_page_cache_limit,
      live_slots,
      live_slot_bytes,
      free_slots_in_partial_pages,
    }
  }
}

#[cfg(test)]
impl<C: Config> SlabEngine<C> {
  /// Validates bootstrap capacity for a standalone slab arena.
  pub(crate) fn layout(usable_len: usize) -> Result<MetadataLayout, InitError> {
    let layout = MetadataLayout::for_granules(C::GRANULE_SHIFT, usable_len, 1)?;
    if layout.num_span_granules() == 0 {
      return Err(InitError::CapacityTooSmall);
    }
    Ok(layout)
  }

  /// Creates a standalone slab engine using descriptor directory `0`.
  ///
  /// # Safety
  /// Same requirements as [`Self::new_with_directory`] for directory `0`.
  pub(crate) unsafe fn new(
    pool: &mut GranulePool<C>,
    opts: SlabOptions,
    zero_on_free: bool,
    #[cfg(rarena_asan_poison)] poison: bool,
  ) -> Result<Self, InitError> {
    // SAFETY: Standalone slab arenas exclusively own descriptor directory 0.
    unsafe {
      Self::new_with_directory(
        pool,
        0,
        opts,
        zero_on_free,
        #[cfg(rarena_asan_poison)]
        poison,
      )
    }
  }

  /// Deallocates the live slab slot at absolute address `addr`.
  ///
  /// # Safety
  /// `addr` identifies a live, exclusively owned slab slot in `pool`.
  pub(crate) unsafe fn deallocate_addr(&mut self, pool: &mut GranulePool<C>, addr: usize) {
    let Some(pid) = pool.slab_id_for_addr(addr) else {
      return;
    };
    // SAFETY: `pid` came from `PageMapEntry::SmallSlab(pid)` for this live slot.
    unsafe { self.deallocate_with_id(pool, pid, addr, |_| {}) };
  }

  pub(crate) fn verify_invariants(&self, pool: &GranulePool<C>) {
    use super::config::LUT_NONE;
    use std::collections::BTreeSet;

    pool.verify_invariants();
    let access = self.access();
    let mut visited = BTreeSet::new();
    let mut total_live = 0usize;
    let class_count = C::SIZE_CLASSES.len();
    let page_size = granule_size(C::GRANULE_SHIFT);

    // SAFETY: The pool has at least one granule of descriptors.
    assert_eq!(self.first_meta_granule, unsafe {
      self.descriptors.slot_ptr_const::<C>(0)
    });

    for cls in 0..MAX_SLAB_CLASSES {
      let expected_partial = if self.partial_head[cls] != DESC_NONE {
        // SAFETY: `partial_head[cls]` is a Live descriptor.
        Some(unsafe { self.descriptors.slot_ptr_const::<C>(self.partial_head[cls]) })
      } else {
        None
      };
      assert_eq!(self.partial_meta[cls], expected_partial);

      if cls >= class_count {
        assert_eq!(self.partial_head[cls], DESC_NONE);
        assert_eq!(self.full_head[cls], DESC_NONE);
        assert_eq!(self.empty_head[cls], DESC_NONE);
        assert_eq!(self.empty_count[cls], 0);
        continue;
      }
      let geom = ClassTable::<C>::CLASS_GEOM[cls];

      let verify_page_tracker = |meta: &SlabMeta| {
        assert_eq!(meta.class_idx as usize, cls);
        assert_eq!(meta.slot_size, geom.slot_size);
        assert_eq!(meta.slot_cap, geom.slot_cap);
        assert_eq!(meta.data_origin, geom.data_origin);
        assert_eq!(meta.tier, geom.tier);
        assert_eq!(meta.l1_words, geom.l1_words);

        let cap = meta.slot_cap as usize;
        let expected_free = cap - meta.used as usize;
        if !ClassTable::<C>::BITMAP {
          let mut seen_free = BTreeSet::new();
          let mut cur = meta.free_head_off;
          while cur != FREE_NONE {
            assert!((cur as usize) < meta.bump_cursor as usize);
            assert_eq!(cur % meta.slot_size, 0);
            assert!(seen_free.insert(cur), "cycle in slab intrusive freelist");
            // SAFETY: `cur` is a valid free-slot offset inside this live page.
            cur = unsafe {
              access.read_free_link(meta.page_base, cur as usize, meta.slot_size as usize)
            };
          }
          assert_eq!(meta.bump_cursor % meta.slot_size, 0);
          let bumped = (meta.bump_cursor / meta.slot_size) as usize;
          assert!(bumped <= cap);
          assert_eq!(bumped, meta.used as usize + seen_free.len());
          assert_eq!((cap - bumped) + seen_free.len(), expected_free);
        } else {
          let mut free_bits = 0usize;
          match meta.tier {
            BitmapTier::TierA => {
              let valid_mask = mask_low_bits(cap);
              assert_eq!(
                meta.inline_bits & !valid_mask,
                0,
                "TierA unused tail bit set"
              );
              free_bits = meta.inline_bits.count_ones() as usize;
            }
            BitmapTier::TierB => {
              let w = bitmap_words(cap);
              assert_eq!(
                meta.inline_bits & !mask_low_bits(w),
                0,
                "TierB unused l1 bit set"
              );
              for i in 0..w {
                // SAFETY: `i < w` is within the initialized leaf array.
                let word = unsafe { access.read_bitmap_u64(meta.page_base, i * 8) };
                if i == w - 1 {
                  let tail = cap - (w - 1) * 64;
                  assert_eq!(
                    word & !mask_low_bits(tail),
                    0,
                    "TierB unused l2 tail bit set"
                  );
                }
                assert_eq!(((meta.inline_bits >> i) & 1) != 0, word != 0);
                free_bits += word.count_ones() as usize;
              }
            }
            BitmapTier::TierC => {
              let w = bitmap_words(cap);
              let s = meta.l1_words as usize;
              assert_eq!(
                meta.inline_bits & !mask_low_bits(s),
                0,
                "TierC unused l0 bit set"
              );
              for si in 0..s {
                // SAFETY: `si < s` is within the initialized l1 array.
                let l1 = unsafe { access.read_bitmap_u64(meta.page_base, si * 8) };
                if si == s - 1 {
                  let l1_tail = w - (s - 1) * 64;
                  assert_eq!(
                    l1 & !mask_low_bits(l1_tail),
                    0,
                    "TierC unused l1 tail bit set"
                  );
                }
                assert_eq!(((meta.inline_bits >> si) & 1) != 0, l1 != 0);
                let w_start = si * 64;
                let w_end = (w_start + 64).min(w);
                for wi in w_start..w_end {
                  let b1 = wi - w_start;
                  // SAFETY: `wi < w` is within the initialized l2 array.
                  let l2 = unsafe { access.read_bitmap_u64(meta.page_base, (s + wi) * 8) };
                  if wi == w - 1 {
                    let l2_tail = cap - (w - 1) * 64;
                    assert_eq!(
                      l2 & !mask_low_bits(l2_tail),
                      0,
                      "TierC unused l2 tail bit set"
                    );
                  }
                  assert_eq!(((l1 >> b1) & 1) != 0, l2 != 0);
                  free_bits += l2.count_ones() as usize;
                }
              }
            }
          }
          assert_eq!(free_bits, expected_free);
        }
      };

      let mut prev = DESC_NONE;
      let mut cur = self.partial_head[cls];
      while cur != DESC_NONE {
        assert!(visited.insert(cur), "duplicate slab page id {cur}");
        // SAFETY: `cur` is a Live descriptor on `partial_head[cls]`.
        let meta = unsafe { self.descriptors.get(cur) };
        assert_eq!(meta.prev, prev);
        assert_eq!(meta.list_state, PageListState::Partial);
        assert!(meta.used > 0 && meta.used < meta.slot_cap);
        assert_eq!(
          pool.slab_id_for_addr(meta.page_base.addr().get()),
          Some(cur)
        );
        verify_page_tracker(meta);
        total_live += meta.used as usize;
        prev = cur;
        cur = meta.next;
      }

      let mut prev = DESC_NONE;
      let mut cur = self.full_head[cls];
      while cur != DESC_NONE {
        assert!(visited.insert(cur), "duplicate slab page id {cur}");
        // SAFETY: `cur` is a Live descriptor on `full_head[cls]`.
        let meta = unsafe { self.descriptors.get(cur) };
        assert_eq!(meta.prev, prev);
        assert_eq!(meta.list_state, PageListState::Full);
        assert_eq!(meta.used, meta.slot_cap);
        assert_eq!(
          pool.slab_id_for_addr(meta.page_base.addr().get()),
          Some(cur)
        );
        verify_page_tracker(meta);
        total_live += meta.used as usize;
        prev = cur;
        cur = meta.next;
      }

      let mut prev = DESC_NONE;
      let mut cur = self.empty_head[cls];
      let mut empty_seen = 0u32;
      while cur != DESC_NONE {
        assert!(visited.insert(cur), "duplicate slab page id {cur}");
        // SAFETY: `cur` is a Live descriptor on `empty_head[cls]`.
        let meta = unsafe { self.descriptors.get(cur) };
        assert_eq!(meta.prev, prev);
        assert_eq!(meta.list_state, PageListState::EmptyCached);
        assert_eq!(meta.used, 0);
        assert_eq!(
          pool.slab_id_for_addr(meta.page_base.addr().get()),
          Some(cur)
        );
        verify_page_tracker(meta);
        empty_seen += 1;
        prev = cur;
        cur = meta.next;
      }
      assert_eq!(empty_seen, self.empty_count[cls]);
      assert!(empty_seen as usize <= self.empty_page_cache_limit);
    }

    assert_eq!(self.empty_pages, self.empty_count.iter().sum::<u32>());
    assert!(self.direct_meta[0].is_none());
    let lut = &ClassTable::<C>::LUT_SMALL;
    for (k, &cached) in self.direct_meta.iter().enumerate().skip(1) {
      let cls = lut[k];
      let expected = if cls == LUT_NONE {
        None
      } else {
        self.partial_meta[cls as usize]
      };
      assert_eq!(cached, expected, "direct_meta[{k}] drifted");
    }

    assert_eq!(total_live, self.slab_region_live_allocs());

    let mut map_slabs = BTreeSet::new();
    let meta_bytes = pool.metadata_bytes();
    for g in 0..pool.num_data_granules() {
      let off = meta_bytes + (g as usize) * page_size;
      if let Some(pid) = pool.slab_id(off) {
        assert!(map_slabs.insert(pid), "duplicate SmallSlab tag in PageMap");
      }
    }
    assert_eq!(
      visited, map_slabs,
      "PageMap SmallSlab vs page-list mismatch"
    );
  }
}

#[cfg(test)]
mod tests;
