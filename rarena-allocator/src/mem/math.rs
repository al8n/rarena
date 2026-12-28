//! MSRV 1.100.0 checked arithmetic and alignment helpers for the `mem` allocator surface.

use core::alloc::Layout;

/// Maximum number of granules representable in the 28-bit `PageMapEntry` payload (`2^28 - 1`).
pub(crate) const MAX_GRANULES: u32 = (1u32 << 28) - 1;

/// Minimum supported `PAGE_SHIFT` (`4 KiB` granules).
pub(crate) const MIN_PAGE_SHIFT: u32 = 12;

/// Maximum supported `PAGE_SHIFT` (`1 MiB` granules).
pub(crate) const MAX_PAGE_SHIFT: u32 = 20;

/// Returns `true` if `page_shift` lies in the supported range `12..=20`.
#[inline]
pub(crate) const fn is_valid_page_shift(page_shift: u32) -> bool {
  page_shift >= MIN_PAGE_SHIFT && page_shift <= MAX_PAGE_SHIFT
}

/// Returns the granule size in bytes (`1 << page_shift`).
#[inline]
pub(crate) const fn granule_size(page_shift: u32) -> usize {
  1usize.unbounded_shl(page_shift)
}

/// Returns the number of 64-byte metadata descriptors that fit in one granule.
#[inline]
pub(crate) const fn metas_per_granule(page_shift: u32) -> usize {
  granule_size(page_shift) >> 6
}

/// The length of a run that holds a block of `layout`, wherever the run begins.
#[inline]
pub(crate) const fn run_for(layout: Layout, page_shift: u32) -> Option<u32> {
  let Some(granules) = bytes_to_granules_ceil(layout.size(), page_shift) else {
    return None;
  };
  // The first granule that is aligned well enough can be the last one of so many.
  let candidates = layout.align() >> page_shift;
  if candidates <= 1 {
    return Some(granules);
  }
  if candidates > MAX_GRANULES as usize {
    return None;
  }
  match granules.checked_add(candidates as u32 - 1) {
    Some(run) if run <= MAX_GRANULES => Some(run),
    _ => None,
  }
}

/// The granules that each of `engines` engines needs for its descriptors, out of `data` granules.
///
/// At worst, every granule that is left is a span of its own and all of them belong to one engine.
#[inline]
pub(crate) const fn descriptor_granules(data: u32, engines: u32, page_shift: u32) -> Option<u32> {
  // One granule of descriptors serves the spans in as many granules as it has slots, and it stands
  // beside one for each other engine. The checked division has no way to panic.
  let served = (metas_per_granule(page_shift) as u32).saturating_add(engines);
  match data.checked_add(served.saturating_sub(1)) {
    Some(sum) => sum.checked_div(served),
    None => None,
  }
}

/// Rounds `val` up to the next multiple of power-of-two `align`, returning `None` on overflow.
#[inline]
pub(crate) const fn checked_align_up(val: usize, align: usize) -> Option<usize> {
  if align == 0 || !align.is_power_of_two() {
    return None;
  }
  match val.checked_add(align - 1) {
    Some(v) => Some(v & !(align - 1)),
    None => None,
  }
}

/// Rounds `val` down to a multiple of power-of-two `align`.
#[inline]
pub(crate) const fn align_down(val: usize, align: usize) -> usize {
  val & !(align - 1)
}

/// Widens `g: u32` to `usize` before scaling and verifies the exact byte count fits in `isize::MAX`.
#[inline]
pub(crate) const fn granules_to_bytes(g: u32, page_shift: u32) -> Option<usize> {
  if !is_valid_page_shift(page_shift) {
    return None;
  }
  let g_bytes = granule_size(page_shift);
  match (g as usize).checked_mul(g_bytes) {
    Some(bytes) if bytes <= isize::MAX as usize => Some(bytes),
    _ => None,
  }
}

/// Checked ceiling division of a non-zero byte count into a `u32` granule count (`1..=MAX_GRANULES`).
#[inline]
pub(crate) const fn bytes_to_granules_ceil(bytes: usize, page_shift: u32) -> Option<u32> {
  if bytes == 0 || !is_valid_page_shift(page_shift) {
    return None;
  }
  let g_size = granule_size(page_shift);
  let rounded = match bytes.checked_add(g_size - 1) {
    Some(v) => v,
    None => return None,
  };
  let count = rounded >> page_shift;
  if count > MAX_GRANULES as usize {
    return None;
  }
  Some(count as u32)
}

/// Computes the checked data-relative byte range `[rel_start, rel_end)` for `[g_start, g_start + g_count)`.
#[inline]
pub(crate) fn granule_range_bytes(
  g_start: u32,
  g_count: u32,
  page_shift: u32,
  data_base_addr: usize,
  data_len: usize,
) -> Option<(usize, usize)> {
  let g_end = g_start.checked_add(g_count)?;
  let rel_start = granules_to_bytes(g_start, page_shift)?;
  let rel_end = granules_to_bytes(g_end, page_shift)?;
  if rel_end > data_len {
    return None;
  }
  let _ = data_base_addr.checked_add(rel_end)?;
  Some((rel_start, rel_end))
}

/// Returns the padding bytes needed so `(root_addr + cand_off + pad) % align == 0`.
#[inline]
pub(crate) fn abs_align_pad(root_addr: usize, cand_off: usize, align: usize) -> Option<usize> {
  if align == 0 || !align.is_power_of_two() {
    return None;
  }
  let cand_addr = root_addr.checked_add(cand_off)?;
  let rem = cand_addr & (align - 1);
  Some(if rem == 0 { 0 } else { align - rem })
}

/// Where `req` granules at this alignment begin in a free run, which is a first granule and a length. `None` if
/// the run has no room for them. `base` is the address of granule 0.
#[inline]
pub(crate) fn place_in_run(
  (start, len): (u32, u32),
  req: u32,
  align: usize,
  page_shift: u32,
  base: usize,
) -> Option<u32> {
  let pad = abs_align_pad(base, granules_to_bytes(start, page_shift)?, align)?;
  let place = start.checked_add(u32::try_from(pad >> page_shift).ok()?)?;
  (place.checked_add(req)? <= start.checked_add(len)?).then_some(place)
}

/// Returns the number of `InternalMeta` granules needed to hold `desc_count` 64-byte descriptors.
#[inline]
pub(crate) const fn meta_granules_for_descriptors(
  desc_count: usize,
  page_shift: u32,
) -> Option<usize> {
  if !is_valid_page_shift(page_shift) {
    return None;
  }
  if desc_count == 0 {
    return Some(0);
  }
  let m = metas_per_granule(page_shift);
  // The number of slots is a power of two, as in DescriptorPool::slot.
  match desc_count.checked_add(m.saturating_sub(1)) {
    Some(v) => v.checked_shr(m.trailing_zeros()),
    None => None,
  }
}
