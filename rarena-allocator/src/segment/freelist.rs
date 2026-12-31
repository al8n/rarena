use core::{mem, ptr};

use super::{Error, Freelist, Meta, aligned_segment_size_align, checked_align_up_8};

pub(crate) const FL_SHIFT: u32 = 4;
pub(crate) const FL_MAX: u32 = 31;
pub(crate) const FL_COUNT: usize = (FL_MAX - FL_SHIFT + 1) as usize;
pub(crate) const SL_BITS: u32 = 3;
pub(crate) const SL_LEN: usize = 1 << SL_BITS;
pub(crate) const TOTAL_BINS: usize = FL_COUNT * SL_LEN;
pub(crate) const SENTINEL_OFFSET: u32 = u32::MAX;
pub(crate) const SCAN_BUDGET: usize = 16;
pub(crate) const NODE_V1_SIZE: u32 = 16;
const LEAD_MASK: u32 = 7;

/// Intrusive 16-byte freelist node stored at an 8-byte-aligned offset inside a freed v1 span.
///
/// A span can begin at any byte, so up to seven bytes of it lie in front of its node: the lead.
/// They stay part of the span. Were they given up, a span would lose bytes each time it is freed
/// and could never be joined with the one in front of it.
///
/// Accessed exclusively while holding `FreelistGuard` (`sync`) or single-threaded `&self`
/// (`unsync`) via raw pointer reads and writes, never forming long-lived `&mut NodeV1` aliases.
#[repr(C, align(8))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct NodeV1 {
  /// Reusable bytes `[node_off .. node_off + total_size)`, including this header.
  pub(crate) total_size: u32,
  /// Predecessor in the on-disk doubly-linked `all_free` list, and the lead in the low three bits,
  /// which are zero in the offset of a node. See [`split_prev_and_lead`].
  prev_and_lead: u32,
  /// Successor in the on-disk doubly-linked `all_free` list (`SENTINEL_OFFSET` if tail).
  pub(crate) next_all: u32,
  /// Successor in the in-process `(fl, sl)` segregated bin (`SENTINEL_OFFSET` if tail).
  pub(crate) next_bin: u32,
}

const _: () = {
  assert!(arena::size_of::<NodeV1>() == 16);
  assert!(arena::align_of::<NodeV1>() == 8);
  assert!(arena::offset_of!(NodeV1, total_size) == 0);
  assert!(arena::offset_of!(NodeV1, prev_and_lead) == 4);
  assert!(arena::offset_of!(NodeV1, next_all) == 8);
  assert!(arena::offset_of!(NodeV1, next_bin) == 12);
};

impl NodeV1 {
  /// Predecessor in `all_free` (`SENTINEL_OFFSET` if head).
  #[inline]
  pub(crate) const fn prev_all(&self) -> u32 {
    split_prev_and_lead(self.prev_and_lead).0
  }

  /// Bytes of the span in front of the node.
  #[inline]
  pub(crate) const fn lead(&self) -> u32 {
    split_prev_and_lead(self.prev_and_lead).1
  }

  /// Bytes of the whole span.
  #[inline]
  pub(crate) const fn span_size(&self) -> u32 {
    self.lead() + self.total_size
  }

  #[inline]
  const fn set_prev_all(&mut self, prev_all: u32) {
    self.prev_and_lead = join_prev_and_lead(prev_all, self.lead());
  }
}

/// Splits the second word of a [`NodeV1`] into the offset of its predecessor in `all_free`
/// (`SENTINEL_OFFSET` if it has none) and its lead.
#[inline]
pub(crate) const fn split_prev_and_lead(word: u32) -> (u32, u32) {
  let prev_all = word & !LEAD_MASK;
  let lead = word & LEAD_MASK;
  if prev_all == SENTINEL_OFFSET & !LEAD_MASK {
    (SENTINEL_OFFSET, lead)
  } else {
    (prev_all, lead)
  }
}

#[inline]
const fn join_prev_and_lead(prev_all: u32, lead: u32) -> u32 {
  debug_assert!(lead <= LEAD_MASK);
  (prev_all & !LEAD_MASK) | lead
}

/// Process-local two-level segregated index (`28 × 8 = 224` bins) over `[16 ..= u32::MAX]`.
#[derive(Debug)]
pub(crate) struct SegregatedIndex {
  pub(crate) fl_bitmap: u32,
  pub(crate) sl_bitmap: [u8; FL_COUNT],
  pub(crate) heads: [u32; TOTAL_BINS],
  /// Whether a span was freed since the last merge pass, so that another one may find neighbours.
  pub(crate) merge_pending: bool,
  /// Where the highest free span ended after the last merge pass. Once the arena ends there too,
  /// another pass can give that span back to the bump region.
  pub(crate) highest_end: u32,
}

impl SegregatedIndex {
  #[inline]
  pub(crate) const fn new() -> Self {
    Self {
      fl_bitmap: 0,
      sl_bitmap: [0; FL_COUNT],
      heads: [SENTINEL_OFFSET; TOTAL_BINS],
      merge_pending: false,
      highest_end: 0,
    }
  }

  #[inline]
  pub(crate) fn reset(&mut self) {
    self.fl_bitmap = 0;
    self.sl_bitmap = [0; FL_COUNT];
    self.heads = [SENTINEL_OFFSET; TOTAL_BINS];
    self.merge_pending = false;
    self.highest_end = 0;
  }
}

/// Maps any reusable span size `size >= 16` to its exact `(fl, sl)` bin.
#[inline]
pub(crate) const fn mapping_insert(size: u32) -> (usize, usize) {
  debug_assert!(size >= NODE_V1_SIZE);
  let fl_raw = 31 - size.leading_zeros();
  let fl = (fl_raw - FL_SHIFT) as usize;
  let sl = ((size >> (fl_raw - SL_BITS)) as usize) & (SL_LEN - 1);
  (fl, sl)
}

/// Returns the inclusive size bounds `[lo ..= hi]` covered by bin `(fl, sl)`.
#[inline]
pub(crate) const fn bin_bounds(fl: usize, sl: usize) -> (u32, u32) {
  debug_assert!(fl < FL_COUNT && sl < SL_LEN);
  let fl_raw = fl as u32 + FL_SHIFT;
  let step = 1u32 << (fl_raw - SL_BITS);
  let lo = (1u32 << fl_raw) + (sl as u32) * step;
  let hi = lo + (step - 1);
  (lo, hi)
}

/// Returns the lowest `(fl, sl)` bin whose lower bound `lo >= needed.max(16)`,
/// or `None` if `needed > 0xF000_0000` (above the top bin's lower bound).
#[inline]
pub(crate) const fn mapping_search(needed: u32) -> Option<(usize, usize)> {
  let s = if needed < NODE_V1_SIZE {
    NODE_V1_SIZE
  } else {
    needed
  };
  let fl_raw = 31 - s.leading_zeros();
  let mask = (1u32 << (fl_raw - SL_BITS)) - 1;
  if (s & mask) == 0 {
    Some(mapping_insert(s))
  } else {
    match s.checked_add(mask) {
      Some(rounded) => Some(mapping_insert(rounded)),
      None => None,
    }
  }
}

/// Header operations needed by the shared v1 segregated freelist engine.
pub(crate) trait V1HeaderOps {
  fn load_min_segment_size(&self) -> u32;
  fn add_discarded(&self, size: u32);
  fn load_all_free_head(&self) -> u32;
  fn store_all_free_head(&self, head: u32);
  fn load_freelist_count(&self) -> u32;
  fn store_freelist_count(&self, count: u32);
  fn load_freelist_bytes(&self) -> u32;
  fn store_freelist_bytes(&self, bytes: u32);
  fn set_dirty_freelist(&self);
  fn clear_dirty_freelist(&self);
  /// Gives the free span `[start .. end)` back to the bump region, if the arena is allocated
  /// exactly up to `end`. The span must not be in the freelist any more.
  fn try_release_tail(&self, start: u32, end: u32) -> bool;
}

#[inline]
fn node_ptr_v1(base: *mut u8, data_offset: u32, cap: u32, offset: u32) -> *mut NodeV1 {
  assert!(
    offset >= data_offset
      && offset.is_multiple_of(8)
      && offset
        .checked_add(NODE_V1_SIZE)
        .is_some_and(|end| end <= cap),
    "v1 freelist node offset {offset} out of bounds [{data_offset}..{cap}]"
  );
  // SAFETY: Bounds and 8-byte alignment were verified above; `base` covers `[0..cap)`.
  unsafe { base.add(offset as usize).cast::<NodeV1>() }
}

#[inline]
fn read_node_v1(base: *mut u8, data_offset: u32, cap: u32, offset: u32) -> NodeV1 {
  let ptr = node_ptr_v1(base, data_offset, cap, offset);
  // SAFETY: Caller holds exclusive freelist access and `offset` points to an initialized `NodeV1`.
  unsafe { ptr::read(ptr) }
}

#[inline]
fn write_node_v1(base: *mut u8, data_offset: u32, cap: u32, offset: u32, node: NodeV1) {
  let ptr = node_ptr_v1(base, data_offset, cap, offset);
  // SAFETY: Caller holds exclusive access over the freed span `[offset .. offset + node.total_size)`.
  unsafe { ptr::write(ptr, node) }
}

/// Links the span `[node_off - lead .. node_off + total_size)` into both its `(fl, sl)` bin and
/// `all_free`.
///
/// Caller is responsible for bracketing with `set_dirty_freelist` / `clear_dirty_freelist`
/// when `is_ondisk`.
#[allow(clippy::too_many_arguments)]
fn insert_node_raw<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  header: &H,
  idx: &mut SegregatedIndex,
  node_off: u32,
  lead: u32,
  total_size: u32,
) {
  debug_assert!(total_size >= NODE_V1_SIZE);
  let (fl, sl) = mapping_insert(total_size);
  let bin = fl * SL_LEN + sl;
  let old_bin_head = idx.heads[bin];
  let old_all_head = header.load_all_free_head();

  write_node_v1(
    base,
    data_offset,
    cap,
    node_off,
    NodeV1 {
      total_size,
      prev_and_lead: join_prev_and_lead(SENTINEL_OFFSET, lead),
      next_all: old_all_head,
      next_bin: old_bin_head,
    },
  );

  if old_all_head != SENTINEL_OFFSET {
    let old_ptr = node_ptr_v1(base, data_offset, cap, old_all_head);
    // SAFETY: `old_all_head` is a live node in `all_free` and caller holds exclusive freelist access.
    unsafe {
      let mut old_node = ptr::read(old_ptr);
      old_node.set_prev_all(node_off);
      ptr::write(old_ptr, old_node);
    }
  }

  header.store_all_free_head(node_off);
  header.store_freelist_count(header.load_freelist_count().saturating_add(1));
  header.store_freelist_bytes(
    header
      .load_freelist_bytes()
      .saturating_add(lead + total_size),
  );

  idx.heads[bin] = node_off;
  idx.sl_bitmap[fl] |= 1u8 << sl;
  idx.fl_bitmap |= 1u32 << fl;
}

/// Unlinks `node_off` from both its `(fl, sl)` bin and `all_free`.
///
/// Caller is responsible for bracketing with `set_dirty_freelist` / `clear_dirty_freelist`
/// when `is_ondisk`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn unlink_node_raw<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  header: &H,
  idx: &mut SegregatedIndex,
  fl: usize,
  sl: usize,
  prev_bin_off: u32,
  node_off: u32,
  node: NodeV1,
) {
  let bin = fl * SL_LEN + sl;
  if prev_bin_off == SENTINEL_OFFSET {
    idx.heads[bin] = node.next_bin;
  } else {
    let prev_ptr = node_ptr_v1(base, data_offset, cap, prev_bin_off);
    // SAFETY: `prev_bin_off` is a live predecessor in bin `(fl, sl)`.
    unsafe {
      let mut prev_node = ptr::read(prev_ptr);
      prev_node.next_bin = node.next_bin;
      ptr::write(prev_ptr, prev_node);
    }
  }

  if idx.heads[bin] == SENTINEL_OFFSET {
    idx.sl_bitmap[fl] &= !(1u8 << sl);
    if idx.sl_bitmap[fl] == 0 {
      idx.fl_bitmap &= !(1u32 << fl);
    }
  }

  if node.prev_all() == SENTINEL_OFFSET {
    header.store_all_free_head(node.next_all);
  } else {
    let prev_all_ptr = node_ptr_v1(base, data_offset, cap, node.prev_all());
    // SAFETY: `node.prev_all()` is a live predecessor in `all_free`.
    unsafe {
      let mut prev_all_node = ptr::read(prev_all_ptr);
      prev_all_node.next_all = node.next_all;
      ptr::write(prev_all_ptr, prev_all_node);
    }
  }

  if node.next_all != SENTINEL_OFFSET {
    let next_all_ptr = node_ptr_v1(base, data_offset, cap, node.next_all);
    // SAFETY: `node.next_all` is a live successor in `all_free`.
    unsafe {
      let mut next_all_node = ptr::read(next_all_ptr);
      next_all_node.set_prev_all(node.prev_all());
      ptr::write(next_all_ptr, next_all_node);
    }
  }

  let _ = node_off;
  header.store_freelist_count(header.load_freelist_count().saturating_sub(1));
  header.store_freelist_bytes(
    header
      .load_freelist_bytes()
      .saturating_sub(node.span_size()),
  );
}

/// Checks whether `[offset .. offset + size)` can form a v1 freelist node under `min_keep`.
///
/// Returns `Some((node_off, lead, total_size))` when eligible, or `None` otherwise.
#[inline]
pub(crate) fn check_v1_segment(offset: u32, size: u32, min_keep: u32) -> Option<(u32, u32, u32)> {
  let min_keep = min_keep.max(NODE_V1_SIZE);
  let node_off = checked_align_up_8(offset)?;
  let lead = node_off - offset;
  let total_size = size.checked_sub(lead)?;
  (total_size >= min_keep).then_some((node_off, lead, total_size))
}

/// Inserts a previously validated v1 segment `(node_off, lead, total_size)` into the freelist.
#[allow(clippy::too_many_arguments)]
pub(crate) fn commit_v1_segment<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  is_ondisk: bool,
  header: &H,
  idx: &mut SegregatedIndex,
  node_off: u32,
  lead: u32,
  total_size: u32,
) {
  if is_ondisk {
    header.set_dirty_freelist();
  }
  insert_node_raw(
    base,
    data_offset,
    cap,
    header,
    idx,
    node_off,
    lead,
    total_size,
  );
  idx.merge_pending = true;
  if is_ondisk {
    header.clear_dirty_freelist();
  }
}

/// Attempts to insert trailing trim slack into the v1 freelist without charging `discarded`
/// if the slack is too small to index.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_reclaim_insert_v1<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  is_ondisk: bool,
  header: &H,
  idx: &mut SegregatedIndex,
  used_end: u32,
  tail_rem: u32,
) -> bool {
  let min_keep = header.load_min_segment_size().max(NODE_V1_SIZE);
  let Some((node_off, lead, total_size)) = check_v1_segment(used_end, tail_rem, min_keep) else {
    return false;
  };
  commit_v1_segment(
    base,
    data_offset,
    cap,
    is_ondisk,
    header,
    idx,
    node_off,
    lead,
    total_size,
  );
  true
}

struct SelectedNode {
  fl: usize,
  sl: usize,
  prev_bin_off: u32,
  node_off: u32,
  node: NodeV1,
  needed: u32,
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn scan_bin_v1(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  idx: &SegregatedIndex,
  fl: usize,
  sl: usize,
  requested: u32,
  align: u32,
  skip_head: bool,
  steps: &mut usize,
) -> Option<SelectedNode> {
  let bin = fl * SL_LEN + sl;
  let mut cur = idx.heads[bin];
  let mut prev = SENTINEL_OFFSET;
  let mut scanned = 0usize;

  if skip_head && cur != SENTINEL_OFFSET {
    let head = read_node_v1(base, data_offset, cap, cur);
    prev = cur;
    cur = head.next_bin;
    scanned = 1;
  }

  while cur != SENTINEL_OFFSET && scanned < SCAN_BUDGET {
    *steps += 1;
    scanned += 1;
    let node = read_node_v1(base, data_offset, cap, cur);
    let needed = if align <= 8 {
      Some(requested)
    } else {
      aligned_segment_size_align(base, cur, align, requested)
    };
    if let Some(needed) = needed
      && needed <= node.total_size
    {
      return Some(SelectedNode {
        fl,
        sl,
        prev_bin_off: prev,
        node_off: cur,
        node,
        needed,
      });
    }
    prev = cur;
    cur = node.next_bin;
  }
  None
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn pop_head_v1(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  idx: &SegregatedIndex,
  fl: usize,
  sl: usize,
  requested: u32,
  align: u32,
  steps: &mut usize,
) -> SelectedNode {
  *steps += 1;
  let bin = fl * SL_LEN + sl;
  let node_off = idx.heads[bin];
  debug_assert_ne!(node_off, SENTINEL_OFFSET);
  let node = read_node_v1(base, data_offset, cap, node_off);
  let needed = if align <= 8 {
    requested
  } else {
    aligned_segment_size_align(base, node_off, align, requested)
      .expect("guaranteed-fit bin must satisfy aligned request")
  };
  debug_assert!(needed <= node.total_size);
  SelectedNode {
    fl,
    sl,
    prev_bin_off: SENTINEL_OFFSET,
    node_off,
    node,
    needed,
  }
}

/// Pops a fitting span from the v1 segregated freelist, returning `(Meta, step_count)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn pop_v1<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  is_ondisk: bool,
  freelist: Freelist,
  remaining: u32,
  header: &H,
  idx: &mut SegregatedIndex,
  requested: u32,
  align: u32,
  absorb_into_ptr_size: bool,
) -> Result<(Meta, usize), Error> {
  debug_assert!(requested > 0 && align.is_power_of_two());

  if idx.fl_bitmap == 0 {
    return Err(Error::InsufficientSpace {
      requested,
      available: remaining,
    });
  }

  let mut steps = 0usize;
  let selected = match freelist {
    Freelist::Optimistic => {
      if align <= 8 {
        let fl = (31 - idx.fl_bitmap.leading_zeros()) as usize;
        let sl = (7 - idx.sl_bitmap[fl].leading_zeros()) as usize;
        let (_, hi) = bin_bounds(fl, sl);
        if hi < requested {
          return Err(Error::InsufficientSpace {
            requested,
            available: remaining,
          });
        }
        let head_off = idx.heads[fl * SL_LEN + sl];
        steps += 1;
        let head = read_node_v1(base, data_offset, cap, head_off);
        if head.total_size >= requested {
          Some(SelectedNode {
            fl,
            sl,
            prev_bin_off: SENTINEL_OFFSET,
            node_off: head_off,
            node: head,
            needed: requested,
          })
        } else {
          scan_bin_v1(
            base,
            data_offset,
            cap,
            idx,
            fl,
            sl,
            requested,
            align,
            true,
            &mut steps,
          )
        }
      } else {
        // Base and node offsets are 8-byte aligned, so max alignment padding is `align - 8`.
        let max_req = requested.checked_add(align - 8);
        let mut fl_rem = idx.fl_bitmap;
        let mut found = None;
        'opt_bins: while fl_rem != 0 {
          let fl = (31 - fl_rem.leading_zeros()) as usize;
          fl_rem &= !(1u32 << fl);
          let mut sl_rem = idx.sl_bitmap[fl];
          while sl_rem != 0 {
            let sl = (7 - sl_rem.leading_zeros()) as usize;
            sl_rem &= !(1u8 << sl);
            let (lo, hi) = bin_bounds(fl, sl);
            if hi < requested {
              break 'opt_bins;
            }
            if max_req.is_some_and(|mr| lo >= mr) {
              found = Some(pop_head_v1(
                base,
                data_offset,
                cap,
                idx,
                fl,
                sl,
                requested,
                align,
                &mut steps,
              ));
              break 'opt_bins;
            }
            if let Some(hit) = scan_bin_v1(
              base,
              data_offset,
              cap,
              idx,
              fl,
              sl,
              requested,
              align,
              false,
              &mut steps,
            ) {
              found = Some(hit);
              break 'opt_bins;
            }
          }
        }
        found
      }
    }
    Freelist::Pessimistic => {
      let req_clamped = requested.max(NODE_V1_SIZE);
      if align <= 8 {
        let (efl, esl) = mapping_insert(req_clamped);
        let exact_non_empty = (idx.sl_bitmap[efl] & (1u8 << esl)) != 0;
        let mut found = None;

        // 1. Exact-bin head check in O(1).
        if exact_non_empty {
          let head_off = idx.heads[efl * SL_LEN + esl];
          steps += 1;
          let head = read_node_v1(base, data_offset, cap, head_off);
          if head.total_size >= requested {
            found = Some(SelectedNode {
              fl: efl,
              sl: esl,
              prev_bin_off: SENTINEL_OFFSET,
              node_off: head_off,
              node: head,
              needed: requested,
            });
          }
        }

        // 2. Guaranteed-fit upward bitmap lookup in O(1).
        if found.is_none()
          && let Some((sfl, ssl)) = mapping_search(req_clamped)
        {
          let sl_mask = idx.sl_bitmap[sfl] & (!0u8 << ssl);
          if sl_mask != 0 {
            let sl = sl_mask.trailing_zeros() as usize;
            found = Some(pop_head_v1(
              base,
              data_offset,
              cap,
              idx,
              sfl,
              sl,
              requested,
              align,
              &mut steps,
            ));
          } else if sfl + 1 < FL_COUNT {
            let fl_mask = idx.fl_bitmap & (!0u32 << (sfl + 1));
            if fl_mask != 0 {
              let fl = fl_mask.trailing_zeros() as usize;
              let sl = idx.sl_bitmap[fl].trailing_zeros() as usize;
              found = Some(pop_head_v1(
                base,
                data_offset,
                cap,
                idx,
                fl,
                sl,
                requested,
                align,
                &mut steps,
              ));
            }
          }
        }

        // 3. Bounded exact-bin fallback scan.
        if found.is_none() && exact_non_empty {
          found = scan_bin_v1(
            base,
            data_offset,
            cap,
            idx,
            efl,
            esl,
            requested,
            align,
            true,
            &mut steps,
          );
        }

        found
      } else {
        // Base and node offsets are 8-byte aligned, so max alignment padding is `align - 8`.
        let (start_fl, start_sl) = mapping_insert(req_clamped);
        let guaranteed_bin = requested
          .checked_add(align - 8)
          .and_then(|s| mapping_search(s.max(NODE_V1_SIZE)));

        let mut fl_mask = idx.fl_bitmap & (!0u32 << start_fl);
        let mut found = None;
        'pess_bins: while fl_mask != 0 {
          let fl = fl_mask.trailing_zeros() as usize;
          fl_mask &= fl_mask - 1;
          let mut sl_mask = idx.sl_bitmap[fl];
          if fl == start_fl {
            sl_mask &= !0u8 << start_sl;
          }
          while sl_mask != 0 {
            let sl = sl_mask.trailing_zeros() as usize;
            sl_mask &= sl_mask - 1;
            if guaranteed_bin.is_some_and(|gb| (fl, sl) >= gb) {
              found = Some(pop_head_v1(
                base,
                data_offset,
                cap,
                idx,
                fl,
                sl,
                requested,
                align,
                &mut steps,
              ));
              break 'pess_bins;
            }
            if let Some(hit) = scan_bin_v1(
              base,
              data_offset,
              cap,
              idx,
              fl,
              sl,
              requested,
              align,
              false,
              &mut steps,
            ) {
              found = Some(hit);
              break 'pess_bins;
            }
          }
        }
        found
      }
    }
    Freelist::None | Freelist::Discard => unreachable!(),
  };

  let Some(sel) = selected else {
    return Err(Error::InsufficientSpace {
      requested,
      available: remaining,
    });
  };

  let align_pad = sel.needed - requested;
  let ptr_offset = sel.node_off + align_pad;
  let rem_off = sel.node_off + sel.needed;
  let rem_size = sel.node.total_size - sel.needed;
  let min_keep = header.load_min_segment_size().max(NODE_V1_SIZE);
  let split = check_v1_segment(rem_off, rem_size, min_keep);

  if is_ondisk {
    header.set_dirty_freelist();
  }
  unlink_node_raw(
    base,
    data_offset,
    cap,
    header,
    idx,
    sel.fl,
    sel.sl,
    sel.prev_bin_off,
    sel.node_off,
    sel.node,
  );
  let (taken, ptr_size) = if let Some((rem_node_off, rem_lead, rem_total_size)) = split {
    insert_node_raw(
      base,
      data_offset,
      cap,
      header,
      idx,
      rem_node_off,
      rem_lead,
      rem_total_size,
    );
    (sel.needed, requested)
  } else {
    let ptr_size = if absorb_into_ptr_size {
      sel.node.total_size - align_pad
    } else {
      requested
    };
    (sel.node.total_size, ptr_size)
  };
  if is_ondisk {
    header.clear_dirty_freelist();
  }

  let lead = sel.node.lead();
  let mut meta = Meta::new(base, sel.node_off - lead, lead + taken);
  meta.ptr_offset = ptr_offset;
  meta.ptr_size = ptr_size;
  Ok((meta, steps))
}

/// [`pop_v1`], and once more after free neighbours were joined, if nothing fits at first.
///
/// An error can still mean that there is room: the pass may have moved the end of the arena, so
/// the caller tries the bump region again.
#[allow(clippy::too_many_arguments)]
pub(crate) fn pop_or_merge_v1<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  is_ondisk: bool,
  freelist: Freelist,
  remaining: u32,
  header: &H,
  idx: &mut SegregatedIndex,
  requested: u32,
  align: u32,
  absorb_into_ptr_size: bool,
) -> Result<(Meta, usize), Error> {
  let pop = |idx: &mut SegregatedIndex| {
    pop_v1(
      base,
      data_offset,
      cap,
      is_ondisk,
      freelist,
      remaining,
      header,
      idx,
      requested,
      align,
      absorb_into_ptr_size,
    )
  };
  let popped = pop(idx);
  let may_merge = idx.merge_pending || idx.highest_end == cap - remaining;
  let free = u64::from(header.load_freelist_bytes()) + u64::from(remaining);
  if popped.is_ok() || !may_merge || free < u64::from(requested) {
    return popped;
  }
  merge_neighbours_v1(base, data_offset, cap, is_ondisk, header, idx);
  pop(idx)
}

/// Joins free spans that touch each other. One that ends where the arena ends goes back to the
/// bump region.
///
/// A freed span does not know its neighbours, so nothing is joined when it is freed, and under
/// steady replacement the list decays into spans too small for any request. This pass repairs
/// that before an allocation fails. It uses no memory of its own, and its time is proportional to
/// the number of free spans, times the logarithm of those freed since the last pass.
fn merge_neighbours_v1<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  is_ondisk: bool,
  header: &H,
  idx: &mut SegregatedIndex,
) {
  if is_ondisk {
    header.set_dirty_freelist();
  }
  let mut cur = sort_ascending_v1(base, data_offset, cap, header.load_all_free_head());
  idx.reset();
  header.store_all_free_head(SENTINEL_OFFSET);
  header.store_freelist_count(0);
  header.store_freelist_bytes(0);

  // Neighbours become one node, that of the lowest. The results are stacked, the highest on top.
  let mut stack = SENTINEL_OFFSET;
  while cur != SENTINEL_OFFSET {
    let mut node = read_node_v1(base, data_offset, cap, cur);
    let mut end = cur + node.total_size;
    let mut above_off = node.next_all;
    while above_off != SENTINEL_OFFSET {
      let above = read_node_v1(base, data_offset, cap, above_off);
      if above_off - above.lead() != end {
        break;
      }
      end = above_off + above.total_size;
      above_off = above.next_all;
    }
    node.total_size = end - cur;
    node.next_all = stack;
    write_node_v1(base, data_offset, cap, cur, node);
    stack = cur;
    cur = above_off;
  }

  // Listed from the highest to the lowest. So every bin hands out its lowest span first, which
  // keeps the end of the arena free for longer, and `all_free` is sorted for the next pass.
  let mut is_highest = true;
  while stack != SENTINEL_OFFSET {
    let node_off = stack;
    let node = read_node_v1(base, data_offset, cap, node_off);
    stack = node.next_all;
    let end = node_off + node.total_size;
    // A released span may belong to another thread at once, so nothing here touches it again.
    if arena::replace(&mut is_highest, false)
      && header.try_release_tail(node_off - node.lead(), end)
    {
      continue;
    }
    idx.highest_end = idx.highest_end.max(end);
    insert_node_raw(
      base,
      data_offset,
      cap,
      header,
      idx,
      node_off,
      node.lead(),
      node.total_size,
    );
  }

  if is_ondisk {
    header.clear_dirty_freelist();
  }
}

/// Sorts the list that begins at `head` by ascending offset, through `next_all` alone, and returns
/// its new head. Predecessors and `next_bin` are stale afterwards.
///
/// A merge sort of the ascending runs that the list already has. It neither recurses nor
/// allocates.
fn sort_ascending_v1(base: *mut u8, data_offset: u32, cap: u32, head: u32) -> u32 {
  let next = |offset: u32| read_node_v1(base, data_offset, cap, offset).next_all;
  let link = |offset: u32, to: u32| {
    let node = node_ptr_v1(base, data_offset, cap, offset);
    // SAFETY: `offset` is a node of the list, and the caller holds exclusive freelist access.
    unsafe { (&raw mut (*node).next_all).write(to) };
  };
  // The first node behind the ascending run that starts at `offset`.
  let run_end = |mut offset: u32| {
    while offset != SENTINEL_OFFSET {
      let after = next(offset);
      if after < offset {
        return after;
      }
      offset = after;
    }
    SENTINEL_OFFSET
  };

  let mut head = head;
  loop {
    let mut rest = head;
    let mut tail = SENTINEL_OFFSET;
    let mut merged = 0u32;
    while rest != SENTINEL_OFFSET {
      let mut left = rest;
      let left_end = run_end(left);
      let mut right = left_end;
      let right_end = run_end(right);
      loop {
        let node = if left != left_end && (right == right_end || left < right) {
          let node = left;
          left = next(left);
          node
        } else if right != right_end {
          let node = right;
          right = next(right);
          node
        } else {
          break;
        };
        if tail == SENTINEL_OFFSET {
          head = node;
        } else {
          link(tail, node);
        }
        tail = node;
      }
      rest = right_end;
      merged += 1;
    }
    if tail != SENTINEL_OFFSET {
      link(tail, SENTINEL_OFFSET);
    }
    if merged <= 1 {
      return head;
    }
  }
}

/// Prunes every v1 freelist node extending past `limit`, returning straddling prefix bytes
/// to charge to `discarded`.
pub(crate) fn prune_above_v1<H: V1HeaderOps>(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  is_ondisk: bool,
  header: &H,
  idx: &mut SegregatedIndex,
  limit: u32,
) -> u32 {
  let mut discarded = 0u32;
  let mut marked_dirty = false;
  let mut fl_mask = idx.fl_bitmap;

  while fl_mask != 0 {
    let fl = fl_mask.trailing_zeros() as usize;
    fl_mask &= fl_mask - 1;
    let mut sl_mask = idx.sl_bitmap[fl];
    while sl_mask != 0 {
      let sl = sl_mask.trailing_zeros() as usize;
      sl_mask &= sl_mask - 1;
      let bin = fl * SL_LEN + sl;
      let mut prev_bin = SENTINEL_OFFSET;
      let mut cur = idx.heads[bin];
      while cur != SENTINEL_OFFSET {
        let node = read_node_v1(base, data_offset, cap, cur);
        let next_bin = node.next_bin;
        let exceeds = cur
          .checked_add(node.total_size)
          .is_none_or(|end| end > limit);
        if exceeds {
          if is_ondisk && !marked_dirty {
            header.set_dirty_freelist();
            marked_dirty = true;
          }
          unlink_node_raw(
            base,
            data_offset,
            cap,
            header,
            idx,
            fl,
            sl,
            prev_bin,
            cur,
            node,
          );
          let start = cur - node.lead();
          if limit > start {
            discarded = discarded.saturating_add(limit - start);
          }
        } else {
          prev_bin = cur;
        }
        cur = next_bin;
      }
    }
  }

  if marked_dirty {
    header.clear_dirty_freelist();
  }
  // The arena ends somewhere else now, perhaps where a free span ends.
  idx.merge_pending = idx.fl_bitmap != 0;
  discarded
}

/// Discards all nodes in the v1 freelist and adds their combined size to `discarded`.
pub(crate) fn discard_freelist_v1<H: V1HeaderOps>(
  is_ondisk: bool,
  header: &H,
  idx: &mut SegregatedIndex,
) -> u32 {
  let bytes = header.load_freelist_bytes();
  if bytes == 0 && header.load_all_free_head() == SENTINEL_OFFSET && idx.fl_bitmap == 0 {
    return 0;
  }

  if is_ondisk {
    header.set_dirty_freelist();
  }
  idx.reset();
  header.store_all_free_head(SENTINEL_OFFSET);
  header.store_freelist_count(0);
  header.store_freelist_bytes(0);
  header.add_discarded(bytes);
  if is_ondisk {
    header.clear_dirty_freelist();
  }
  bytes
}

/// Rebuilds the in-process `SegregatedIndex` and each node's `next_bin` pointer in a single
/// linear pass over a previously validated on-disk `all_free` list.
#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
pub(crate) fn rebuild_index_from_all_free_v1(
  base: *mut u8,
  data_offset: u32,
  cap: u32,
  all_free_head: u32,
  idx: &mut SegregatedIndex,
) {
  idx.reset();
  let mut cur = all_free_head;
  while cur != SENTINEL_OFFSET {
    let ptr = node_ptr_v1(base, data_offset, cap, cur);
    // SAFETY: `validate_freelist_v1` proved every node in `all_free` is acyclic, aligned,
    // in-bounds, disjoint, and has `total_size >= 16`.
    let mut node = unsafe { ptr::read(ptr) };
    let (fl, sl) = mapping_insert(node.total_size);
    let bin = fl * SL_LEN + sl;
    node.next_bin = idx.heads[bin];
    // SAFETY: Writable mapping with exclusive reopen ownership.
    unsafe { ptr::write(ptr, node) };
    idx.heads[bin] = cur;
    idx.sl_bitmap[fl] |= 1u8 << sl;
    idx.fl_bitmap |= 1u32 << fl;
    cur = node.next_all;
  }
  idx.merge_pending = all_free_head != SENTINEL_OFFSET;
}

/// Measures worst-case and total segregated-freelist pop steps plus discarded bytes across
/// `count` pre-populated free blocks (`count >= 64`) and 4,096 churn cycles.
#[doc(hidden)]
pub fn measure_v1_freelist_steps(count: usize, freelist: Freelist) -> (usize, usize, u32) {
  use core::cell::Cell;

  struct LocalHeader {
    min_seg: Cell<u32>,
    discarded: Cell<u32>,
    all_free_head: Cell<u32>,
    freelist_count: Cell<u32>,
    freelist_bytes: Cell<u32>,
  }

  impl V1HeaderOps for LocalHeader {
    fn load_min_segment_size(&self) -> u32 {
      self.min_seg.get()
    }
    fn add_discarded(&self, size: u32) {
      self
        .discarded
        .set(self.discarded.get().saturating_add(size));
    }
    fn load_all_free_head(&self) -> u32 {
      self.all_free_head.get()
    }
    fn store_all_free_head(&self, head: u32) {
      self.all_free_head.set(head);
    }
    fn load_freelist_count(&self) -> u32 {
      self.freelist_count.get()
    }
    fn store_freelist_count(&self, count: u32) {
      self.freelist_count.set(count);
    }
    fn load_freelist_bytes(&self) -> u32 {
      self.freelist_bytes.get()
    }
    fn store_freelist_bytes(&self, bytes: u32) {
      self.freelist_bytes.set(bytes);
    }
    fn set_dirty_freelist(&self) {}
    fn clear_dirty_freelist(&self) {}
    fn try_release_tail(&self, _start: u32, _end: u32) -> bool {
      false
    }
  }

  fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
  }

  fn log_uniform(u: u64, min_exp: u32, max_exp: u32) -> u32 {
    let span = (max_exp - min_exp + 1) as u64;
    let exp = min_exp + ((u >> 56) % span) as u32;
    if exp == max_exp {
      1u32 << max_exp
    } else {
      let base = 1u32 << exp;
      let frac = ((base as u64 * (u & 0xFFFF)) >> 16) as u32;
      (base + frac + 7) & !7
    }
  }

  assert!(
    matches!(freelist, Freelist::Optimistic | Freelist::Pessimistic),
    "measure_v1_freelist_steps requires Optimistic or Pessimistic freelist"
  );
  let count = count.max(64);
  let mut rng = 0x5241_5245_4E41_0104u64;
  let half = count / 2;

  let mut pre_sizes = std::vec::Vec::with_capacity(count);
  let mut total_need: usize = 64;
  for i in 0..count {
    let r = splitmix64(&mut rng);
    let sz = if i < half {
      log_uniform(r, 5, 8)
    } else {
      log_uniform(r, 9, 13)
    };
    pre_sizes.push(sz);
    total_need = total_need
      .checked_add(sz as usize + 8)
      .expect("capacity overflow");
  }

  let cap = u32::try_from(total_need.checked_add(64).expect("capacity overflow"))
    .expect("capacity exceeds u32::MAX");
  let data_offset = 64u32;
  let mut buf = super::common::AlignedVec::try_new(cap as usize, 8, false, 0)
    .expect("memory for the measurement");
  let base = buf.as_mut_ptr();
  let header = LocalHeader {
    min_seg: Cell::new(16),
    discarded: Cell::new(0),
    all_free_head: Cell::new(SENTINEL_OFFSET),
    freelist_count: Cell::new(0),
    freelist_bytes: Cell::new(0),
  };
  let mut idx = SegregatedIndex::new();

  let mut cur = data_offset;
  for sz in pre_sizes {
    insert_node_raw(base, data_offset, cap, &header, &mut idx, cur, 0, sz);
    cur += sz + 8;
  }

  let ring_len = (count / 4).clamp(16, 64);
  let churn_steps = count.saturating_mul(4).min(4096);
  let mut ring = std::vec::Vec::with_capacity(ring_len);
  let mut max_steps = 0usize;
  let mut total_steps = 0usize;

  for _ in 0..ring_len {
    let sz = log_uniform(splitmix64(&mut rng), 5, 8);
    let _tag = splitmix64(&mut rng);
    let (meta, steps) = pop_v1(
      base,
      data_offset,
      cap,
      false,
      freelist,
      0,
      &header,
      &mut idx,
      sz,
      8,
      false,
    )
    .expect("pre-populated freelist must satisfy ring init");
    max_steps = max_steps.max(steps);
    total_steps += steps;
    ring.push((meta.memory_offset, meta.memory_size));
  }

  for step in 0..churn_steps {
    let slot = step % ring_len;
    let (old_off, old_sz) = ring[slot];
    let (node_off, lead, total_size) =
      check_v1_segment(old_off, old_sz, 16).expect("ring entry must be >= 16 bytes");
    commit_v1_segment(
      base,
      data_offset,
      cap,
      false,
      &header,
      &mut idx,
      node_off,
      lead,
      total_size,
    );

    let new_sz = log_uniform(splitmix64(&mut rng), 5, 8);
    let _tag = splitmix64(&mut rng);
    let (meta, steps) = pop_v1(
      base,
      data_offset,
      cap,
      false,
      freelist,
      0,
      &header,
      &mut idx,
      new_sz,
      8,
      false,
    )
    .expect("freelist must satisfy churn request");
    max_steps = max_steps.max(steps);
    total_steps += steps;
    ring[slot] = (meta.memory_offset, meta.memory_size);
  }

  for (off, sz) in ring {
    let (node_off, lead, total_size) = check_v1_segment(off, sz, 16).unwrap();
    commit_v1_segment(
      base,
      data_offset,
      cap,
      false,
      &header,
      &mut idx,
      node_off,
      lead,
      total_size,
    );
  }

  (max_steps, total_steps, header.discarded.get())
}
