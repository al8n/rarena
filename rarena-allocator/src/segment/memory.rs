use core::{
  marker::PhantomData,
  mem::{self, MaybeUninit},
  ptr::{self, NonNull},
  slice,
};

#[cfg(all(not(feature = "std"), not(test)))]
use std::boxed::Box;

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
use memmap2::MmapOptions;

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
use super::pages::{AnonMap, LOCK_ON_WINDOWS, lock, settle_file, unlock, unsupported};
use super::{
  common::*,
  freelist::SegregatedIndex,
  pages::touch_and_keep,
  sealed::{GenerationCounter, HeaderV0Ops, HeaderV1Ops, PathRefCounter, RefCounter},
  *,
};
use crate::page_policy::bounded_prefault_end;

pub(crate) enum HeaderStorage<H0, H1> {
  UnifiedV0(u32),
  UnifiedV1(u32),
  HeapV0(H0),
  HeapV1(H1),
}

enum MemoryBackend<P: PathRefCounter> {
  #[allow(dead_code)]
  Vec(AlignedVec, PhantomData<P>),
  /// A slice that somebody has lent. The segment does not move in it, and nobody frees it here.
  Borrowed {
    /// How many bytes there are from the start of the segment on. Its capacity can be less.
    whole: u32,
  },
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  MmapMut {
    path: P,
    buf: *mut memmap2::MmapMut,
    file: Option<std::fs::File>,
    opts: SegmentOptions,
    remove_on_drop: AtomicBool,
    /// The file never gets what is written to a copy, so there is nothing to flush. Windows refuses
    /// it if the file was opened for reading alone.
    is_copy: bool,
  },
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  Mmap {
    path: P,
    buf: *mut memmap2::Mmap,
    file: Option<std::fs::File>,
    remove_on_drop: AtomicBool,
  },
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  AnonymousMmap { map: AnonMap, opts: SegmentOptions },
}

pub(crate) struct Memory<R, P: PathRefCounter, H0, H1, G> {
  refs: R,
  pub(crate) generation: G,
  #[cfg(target_has_atomic = "64")]
  pub(super) freelist_locked: crossbeam_utils::CachePadded<AtomicBool>,
  reserved: usize,
  cap: u32,
  data_offset: usize,
  header_offset: usize,
  pub(crate) flag: MemoryFlags,
  pub(crate) header_storage: HeaderStorage<H0, H1>,
  pub(crate) ptr: *mut u8,
  #[allow(dead_code)]
  backend: MemoryBackend<P>,
  pub(crate) segregated_index: Option<Box<UnsafeCell<SegregatedIndex>>>,
  format_version: FormatVersion,
  effective_page_align_cap: u32,
  freelist_discarded: bool,
  unify: bool,
  magic_version: u16,
  freelist: Freelist,
  read_only: bool,
  max_retries: u8,
  zeroed: bool,
  prefault: PreFault,
}

/// Readies more of a lent slice for the segment at `start`, which has `held` bytes of it and gets
/// `size`: brings the pages of the first `resident` bytes of the segment into RAM, and fills what is
/// new with zeros if it wants that. Otherwise no byte changes.
///
/// Returns `None` if there is no memory for these pages.
///
/// # Safety
/// `[start + held..start + size)` is valid for reads and writes, and nobody uses it.
unsafe fn take_lent(
  start: *mut u8,
  held: usize,
  size: usize,
  zeroed: bool,
  resident: usize,
) -> Option<()> {
  if size <= held {
    return Some(());
  }
  // SAFETY: Both stay in the range of the caller.
  unsafe {
    let new = start.add(held);
    // Before the zeros: the system can say no to this, but a write to a page that it does not have
    // ends the process.
    touch_and_keep(new, resident.min(size).saturating_sub(held)).ok()?;
    if zeroed {
      new.write_bytes(0, size - held);
    }
  }
  Some(())
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap_mut(mmap_options: MmapOptions, file: &std::fs::File) -> std::io::Result<memmap2::MmapMut> {
  // SAFETY: Caller accepts file-backed mmap contract.
  unsafe { mmap_options.map_mut(file) }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap_copy(mmap_options: MmapOptions, file: &std::fs::File) -> std::io::Result<memmap2::MmapMut> {
  // SAFETY: Caller accepts file-backed mmap contract.
  unsafe { mmap_options.map_copy(file) }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap(mmap_options: MmapOptions, file: &std::fs::File) -> std::io::Result<memmap2::Mmap> {
  // SAFETY: Caller accepts file-backed mmap contract.
  unsafe { mmap_options.map(file) }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap_copy_read_only(
  mmap_options: MmapOptions,
  file: &std::fs::File,
) -> std::io::Result<memmap2::Mmap> {
  // SAFETY: Caller accepts file-backed mmap contract.
  unsafe { mmap_options.map_copy_read_only(file) }
}

/// Refuses options that the map of a file cannot meet, before the file is touched.
#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
fn check_file_options(opts: &SegmentOptions) -> std::io::Result<()> {
  if cfg!(windows) && (opts.lock_meta() || opts.mlock()) {
    return Err(unsupported(LOCK_ON_WINDOWS));
  }
  if opts.insists_on_huge_pages() {
    return Err(unsupported(
      "a file cannot be mapped over explicit huge pages",
    ));
  }
  Ok(())
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ValidatedImage {
  pub(crate) version: FormatVersion,
  pub(crate) freelist: Freelist,
  pub(crate) header_offset: usize,
  pub(crate) header_align: usize,
  pub(crate) data_offset: usize,
  pub(crate) allocated: usize,
  pub(crate) all_free_head: u32,
  pub(crate) page_alignment_cap: u32,
  pub(crate) freelist_discarded: bool,
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
fn read_u32_ne(bytes: &[u8], off: usize) -> u32 {
  u32::from_ne_bytes(bytes[off..off + 4].try_into().unwrap())
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
fn read_u64_ne(bytes: &[u8], off: usize) -> u64 {
  u64::from_ne_bytes(bytes[off..off + 8].try_into().unwrap())
}

/// Validates a persisted v0 or v1 segment image strictly on raw bytes.
///
/// Executes identically on live file mappings and in-memory byte-slice tests (including Miri).
#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn validate_existing_bytes<H0: HeaderV0Ops, H1: HeaderV1Ops>(
  existing: &[u8],
  reserved: usize,
  expected_freelist: Option<Freelist>,
  magic_version: u16,
  legacy_v0_policy: LegacyV0Policy,
  recovery_mode: RecoveryMode,
  read_only: bool,
) -> std::io::Result<ValidatedImage> {
  use std::io::{Error as IoError, ErrorKind};

  let preamble_end = reserved
    .checked_add(PREAMBLE_SIZE)
    .ok_or_else(|| invalid_input("file is not in a valid layout"))?;
  if existing.len() < preamble_end {
    return Err(invalid_input("file is not in a valid layout"));
  }

  let preamble = &existing[reserved..preamble_end];
  let preamble_flags = preamble[PREAMBLE_FLAGS_OFFSET];
  let stored_freelist = Freelist::try_from(preamble[FREELIST_OFFSET]).map_err(invalid_data)?;

  // A file has a free list or has none, for good. Under which policy it is used is up to the
  // arena that opens it.
  if expected_freelist.is_some_and(|expected| {
    expected != stored_freelist && !(expected.has_list() && stored_freelist.has_list())
  }) {
    return Err(bad_freelist());
  }

  if preamble[MAGIC_TEXT_OFFSET..MAGIC_TEXT_OFFSET + MAGIC_TEXT_SIZE] != MAGIC_TEXT {
    return Err(bad_magic());
  }

  let stored_magic_version = u16::from_le_bytes(
    preamble[MAGIC_VERSION_OFFSET..MAGIC_VERSION_OFFSET + MAGIC_VERSION_SIZE]
      .try_into()
      .unwrap(),
  );
  if stored_magic_version != magic_version {
    return Err(invalid_data(MagicVersionMismatch::new(
      magic_version,
      stored_magic_version,
    )));
  }

  let stored_version = u16::from_le_bytes(
    preamble[VERSION_OFFSET..VERSION_OFFSET + VERSION_SIZE]
      .try_into()
      .unwrap(),
  );

  match stored_version {
    V1_VERSION => {
      let Some((header_offset, data_offset)) =
        header_meta_for_version::<H0, H1>(reserved, true, FormatVersion::V1)
      else {
        return Err(invalid_input("file is not in a valid layout"));
      };
      if existing.len() < data_offset {
        return Err(invalid_input("file is not in a valid layout"));
      }

      let host_big_endian = if cfg!(target_endian = "big") {
        ENDIAN_BIG_BIT
      } else {
        0
      };
      if (preamble_flags & !ENDIAN_BIG_BIT) != 0 {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "invalid arena preamble flags",
        ));
      }
      if (preamble_flags & ENDIAN_BIG_BIT) != host_big_endian {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "arena endianness mismatch",
        ));
      }

      #[cfg(not(all(loom, test)))]
      let (
        allocated,
        all_free_head,
        freelist_count,
        freelist_bytes,
        state_flags,
        header_size,
        stored_data_offset,
        page_alignment_cap,
        reserved_zero,
      ) = {
        let hdr = &existing[header_offset..data_offset];
        if hdr.len() < 48 {
          return Err(invalid_input("file is not in a valid layout"));
        }
        let mut rz = [0u8; 8];
        rz.copy_from_slice(&hdr[40..48]);
        (
          read_u32_ne(hdr, 0),
          read_u32_ne(hdr, 12),
          read_u32_ne(hdr, 16),
          read_u32_ne(hdr, 20),
          read_u32_ne(hdr, 24),
          read_u32_ne(hdr, 28),
          read_u32_ne(hdr, 32),
          read_u32_ne(hdr, 36),
          rz,
        )
      };

      #[cfg(all(loom, test))]
      let (
        allocated,
        all_free_head,
        freelist_count,
        freelist_bytes,
        state_flags,
        header_size,
        stored_data_offset,
        page_alignment_cap,
        reserved_zero,
      ) = {
        let hdr = &existing[header_offset..data_offset];
        if hdr.len() < mem::size_of::<H1>() {
          return Err(invalid_input("file is not in a valid layout"));
        }
        if mem::size_of::<H1>() == 48 {
          let mut rz = [0u8; 8];
          rz.copy_from_slice(&hdr[40..48]);
          (
            read_u32_ne(hdr, 0),
            read_u32_ne(hdr, 12),
            read_u32_ne(hdr, 16),
            read_u32_ne(hdr, 20),
            read_u32_ne(hdr, 24),
            read_u32_ne(hdr, 28),
            read_u32_ne(hdr, 32),
            read_u32_ne(hdr, 36),
            rz,
          )
        } else {
          let hptr = hdr.as_ptr().cast::<H1>();
          if !hptr.is_aligned() {
            return Err(invalid_input("unaligned arena header"));
          }
          // SAFETY: Under Loom, `sync::HeaderV1` embeds Loom atomics initialized in-process.
          unsafe { (&*hptr).loom_snapshot() }
        }
      };

      let expected_header_size = mem::size_of::<H1>() as u32;
      if header_size != expected_header_size {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "invalid v1 header size",
        ));
      }
      if stored_data_offset != data_offset as u32 {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "v1 header data_offset mismatch",
        ));
      }
      if !page_alignment_cap.is_power_of_two() || !(4096..=16_777_216).contains(&page_alignment_cap)
      {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "invalid v1 page alignment cap",
        ));
      }
      if reserved_zero != [0u8; 8] {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "non-zero v1 reserved header bytes",
        ));
      }
      if (state_flags & !DIRTY_FREELIST_FLAG) != 0 {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "unknown v1 header state flags",
        ));
      }

      let allocated_usize = allocated as usize;
      if !(data_offset..=existing.len()).contains(&allocated_usize) {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "invalid arena allocation boundary",
        ));
      }

      let freelist_discarded = match stored_freelist {
        Freelist::None | Freelist::Discard => {
          if all_free_head != SENTINEL_SEGMENT_NODE_OFFSET
            || freelist_count != 0
            || freelist_bytes != 0
            || (state_flags & DIRTY_FREELIST_FLAG) != 0
          {
            return Err(IoError::new(
              ErrorKind::InvalidData,
              "non-empty freelist metadata on disabled freelist mode",
            ));
          }
          false
        }
        Freelist::Optimistic | Freelist::Pessimistic => {
          let validate = || {
            validate_freelist_v1(
              &existing[..allocated_usize],
              data_offset,
              all_free_head,
              freelist_count,
              freelist_bytes,
              state_flags,
            )
          };
          match recovery_mode {
            RecoveryMode::Strict => {
              validate()?;
              false
            }
            RecoveryMode::DiscardCorruptFreelist => validate().is_err(),
            RecoveryMode::DiscardFreelist => true,
          }
        }
      };

      Ok(ValidatedImage {
        version: FormatVersion::V1,
        freelist: stored_freelist,
        header_offset,
        header_align: mem::align_of::<H1>(),
        data_offset,
        allocated: allocated_usize,
        all_free_head: if freelist_discarded {
          SENTINEL_SEGMENT_NODE_OFFSET
        } else {
          all_free_head
        },
        page_alignment_cap,
        freelist_discarded,
      })
    }
    V0_VERSION => {
      match legacy_v0_policy {
        LegacyV0Policy::Reject => {
          return Err(invalid_data(VersionMismatch::new(V1_VERSION, V0_VERSION)));
        }
        LegacyV0Policy::ReadOnlyOnly if !read_only => {
          return Err(invalid_data(VersionMismatch::new(V1_VERSION, V0_VERSION)));
        }
        LegacyV0Policy::ReadOnlyOnly | LegacyV0Policy::ReadWriteCompat => {}
      }

      let Some((header_offset, data_offset)) =
        header_meta_for_version::<H0, H1>(reserved, true, FormatVersion::V0)
      else {
        return Err(invalid_input("file is not in a valid layout"));
      };
      if existing.len() < data_offset {
        return Err(invalid_input("file is not in a valid layout"));
      }
      if preamble_flags != 0 {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "invalid v0 preamble flags",
        ));
      }

      #[cfg(not(all(loom, test)))]
      let (sentinel, allocated) = {
        let hdr = &existing[header_offset..data_offset];
        (read_u64_ne(hdr, 0), read_u32_ne(hdr, 8) as usize)
      };
      #[cfg(all(loom, test))]
      let (sentinel, allocated) = {
        let hdr = &existing[header_offset..data_offset];
        if mem::size_of::<H0>() == 24 {
          (read_u64_ne(hdr, 0), read_u32_ne(hdr, 8) as usize)
        } else {
          let hptr = hdr.as_ptr().cast::<H0>();
          if !hptr.is_aligned() {
            return Err(invalid_input("unaligned arena header"));
          }
          // SAFETY: Under Loom, `sync::HeaderV0` embeds Loom atomics initialized in-process.
          let (s, a) = unsafe { (&*hptr).loom_snapshot() };
          (s, a as usize)
        }
      };
      if !(data_offset..=existing.len()).contains(&allocated) {
        return Err(IoError::new(
          ErrorKind::InvalidData,
          "invalid arena allocation boundary",
        ));
      }

      let freelist_discarded =
        stored_freelist.has_list() && recovery_mode == RecoveryMode::DiscardFreelist;
      if stored_freelist.has_list() && !freelist_discarded {
        validate_freelist_v0(
          &existing[..allocated],
          data_offset,
          stored_freelist,
          sentinel,
        )?;
      }

      Ok(ValidatedImage {
        version: FormatVersion::V0,
        freelist: stored_freelist,
        header_offset,
        header_align: mem::align_of::<H0>(),
        data_offset,
        allocated,
        all_free_head: SENTINEL_SEGMENT_NODE_OFFSET,
        page_alignment_cap: *PAGE_SIZE,
        freelist_discarded,
      })
    }
    other => Err(invalid_data(VersionMismatch::new(V1_VERSION, other))),
  }
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
fn validate_freelist_v1(
  allocated: &[u8],
  data_offset: usize,
  all_free_head: u32,
  expected_count: u32,
  expected_bytes: u32,
  state_flags: u32,
) -> std::io::Result<()> {
  use std::io::{Error as IoError, ErrorKind};

  if (state_flags & DIRTY_FREELIST_FLAG) != 0 {
    return Err(IoError::new(
      ErrorKind::InvalidData,
      "dirty v1 freelist flag set",
    ));
  }

  if all_free_head == SENTINEL_SEGMENT_NODE_OFFSET {
    if expected_count != 0 || expected_bytes != 0 {
      return Err(IoError::new(
        ErrorKind::InvalidData,
        "empty v1 freelist has non-zero count or bytes",
      ));
    }
    return Ok(());
  }

  // The span of the node, its predecessor and its successor.
  let read_node = |offset: u32| -> std::io::Result<(core::ops::Range<usize>, u32, u32)> {
    let invalid = || IoError::new(ErrorKind::InvalidData, "invalid v1 freelist node");
    let off = offset as usize;
    if off < data_offset || !off.is_multiple_of(8) {
      return Err(invalid());
    }
    let hdr_end = off
      .checked_add(16)
      .filter(|&e| e <= allocated.len())
      .ok_or_else(invalid)?;
    let total_size = read_u32_ne(allocated, off);
    let (prev_all, lead) = freelist::split_prev_and_lead(read_u32_ne(allocated, off + 4));
    let next_all = read_u32_ne(allocated, off + 8);
    let _ = hdr_end;
    if total_size < 16 {
      return Err(invalid());
    }
    let span_start = off
      .checked_sub(lead as usize)
      .filter(|&start| start >= data_offset)
      .ok_or_else(invalid)?;
    let span_end = off
      .checked_add(total_size as usize)
      .filter(|&e| e <= allocated.len())
      .ok_or_else(invalid)?;
    Ok((span_start..span_end, prev_all, next_all))
  };

  // Floyd cycle detection before allocating any Vec storage.
  let max_nodes = (allocated.len() - data_offset) / 16;
  let mut slow = all_free_head;
  let mut fast = all_free_head;
  let mut fast_steps = 0usize;
  while fast != SENTINEL_SEGMENT_NODE_OFFSET {
    fast = read_node(fast)?.2;
    fast_steps += 1;
    if fast_steps > max_nodes {
      return Err(IoError::new(
        ErrorKind::InvalidData,
        "v1 freelist exceeds maximum node count",
      ));
    }
    if fast == SENTINEL_SEGMENT_NODE_OFFSET {
      break;
    }
    fast = read_node(fast)?.2;
    fast_steps += 1;
    if fast_steps > max_nodes {
      return Err(IoError::new(
        ErrorKind::InvalidData,
        "v1 freelist exceeds maximum node count",
      ));
    }
    slow = read_node(slow)?.2;
    if slow == fast {
      return Err(IoError::new(ErrorKind::InvalidData, "v1 freelist cycle"));
    }
  }

  // Linear pass verifying back-pointers, count, and u64 total bytes before overlap sort.
  let mut cur = all_free_head;
  let mut expected_prev = SENTINEL_SEGMENT_NODE_OFFSET;
  let mut walked_count = 0u32;
  let mut walked_bytes = 0u64;
  while cur != SENTINEL_SEGMENT_NODE_OFFSET {
    let (span, prev_all, next_all) = read_node(cur)?;
    if prev_all != expected_prev {
      return Err(IoError::new(
        ErrorKind::InvalidData,
        "broken v1 freelist back-pointer",
      ));
    }
    walked_count = walked_count
      .checked_add(1)
      .ok_or_else(|| IoError::new(ErrorKind::InvalidData, "v1 freelist count overflow"))?;
    walked_bytes += span.len() as u64;
    expected_prev = cur;
    cur = next_all;
  }

  let max_bytes = (allocated.len() - data_offset) as u64;
  if walked_count != expected_count
    || walked_bytes != u64::from(expected_bytes)
    || walked_bytes > max_bytes
  {
    return Err(IoError::new(
      ErrorKind::InvalidData,
      "v1 freelist count or bytes mismatch",
    ));
  }

  if walked_count < 2 {
    return Ok(());
  }

  let mut extents = std::vec::Vec::new();
  extents
    .try_reserve_exact(walked_count as usize)
    .map_err(|_| ErrorKind::OutOfMemory)?;
  let mut cur = all_free_head;
  while cur != SENTINEL_SEGMENT_NODE_OFFSET {
    let (span, _, next_all) = read_node(cur)?;
    extents.push((span.start, span.end));
    cur = next_all;
  }
  extents.sort_unstable_by_key(|&(start, _)| start);
  if extents.windows(2).any(|pair| pair[1].0 < pair[0].1) {
    return Err(IoError::new(
      ErrorKind::InvalidData,
      "overlapping freelist nodes",
    ));
  }
  Ok(())
}

#[cfg(all(
  feature = "std",
  any(test, all(feature = "memmap", not(target_family = "wasm")))
))]
fn validate_freelist_v0(
  allocated: &[u8],
  data_offset: usize,
  freelist: Freelist,
  sentinel: u64,
) -> std::io::Result<()> {
  use std::io::{Error as IoError, ErrorKind};

  let (size, head) = decode_segment_node(sentinel);
  if size != SENTINEL_SEGMENT_NODE_SIZE {
    return Err(IoError::new(
      ErrorKind::InvalidData,
      "invalid freelist sentinel",
    ));
  }

  let node = |offset: u32| -> std::io::Result<(u32, u32, usize)> {
    let invalid_node = || IoError::new(ErrorKind::InvalidData, "invalid freelist node");
    let offset = offset as usize;
    let end = offset.checked_add(8).ok_or_else(invalid_node)?;
    if offset < data_offset || !offset.is_multiple_of(8) || end > allocated.len() {
      return Err(invalid_node());
    }

    let word = u64::from_ne_bytes(allocated[offset..end].try_into().unwrap());
    let (size, next) = decode_segment_node(word);
    let end = end
      .checked_add(size as usize)
      .filter(|&end| end <= allocated.len())
      .ok_or_else(invalid_node)?;
    Ok((size, next, end))
  };

  let mut slow = head;
  let mut fast = head;
  let mut count = 0;
  while fast != SENTINEL_SEGMENT_NODE_OFFSET {
    fast = node(fast)?.1;
    count += 1;
    if fast == SENTINEL_SEGMENT_NODE_OFFSET {
      break;
    }
    fast = node(fast)?.1;
    count += 1;
    slow = node(slow)?.1;
    if slow == fast {
      return Err(ErrorKind::InvalidData.into());
    }
  }
  if count > (allocated.len() - data_offset) / 8 {
    return Err(ErrorKind::InvalidData.into());
  }
  if count < 2 {
    return Ok(());
  }

  let mut extents = std::vec::Vec::new();
  extents
    .try_reserve_exact(count)
    .map_err(|_| ErrorKind::OutOfMemory)?;
  let mut offset = head;
  let mut prev_live_size: Option<u32> = None;
  for _ in 0..count {
    let (size, next, end) = node(offset)?;
    if size != 0 {
      if let Some(prev) = prev_live_size {
        let ordered = match freelist {
          Freelist::Optimistic => prev >= size,
          Freelist::Pessimistic => prev <= size,
          Freelist::None | Freelist::Discard => unreachable!(),
        };
        if !ordered {
          return Err(IoError::new(
            ErrorKind::InvalidData,
            "invalid freelist ordering",
          ));
        }
      }
      prev_live_size = Some(size);
    }
    extents.push((offset as usize, end));
    offset = next;
  }
  extents.sort_unstable_by_key(|&(start, _)| start);
  if extents.windows(2).any(|pair| pair[1].0 < pair[0].1) {
    return Err(IoError::new(
      ErrorKind::InvalidData,
      "overlapping freelist nodes",
    ));
  }
  Ok(())
}

impl<R: RefCounter, PR: PathRefCounter, H0: HeaderV0Ops, H1: HeaderV1Ops, G: GenerationCounter>
  Memory<R, PR, H0, H1, G>
{
  #[inline]
  pub(crate) const fn freelist(&self) -> Freelist {
    self.freelist
  }

  #[inline]
  pub(crate) const fn magic_version(&self) -> u16 {
    self.magic_version
  }

  #[inline]
  pub(crate) const fn format_version(&self) -> FormatVersion {
    self.format_version
  }

  #[inline]
  pub(crate) const fn flag(&self) -> MemoryFlags {
    self.flag
  }

  #[inline]
  pub(crate) const fn data_offset(&self) -> usize {
    self.data_offset
  }

  #[inline]
  pub(crate) const fn reserved(&self) -> usize {
    self.reserved
  }

  #[inline]
  pub(crate) const fn maximum_retries(&self) -> u8 {
    self.max_retries
  }

  #[inline]
  pub(crate) const fn zeroed(&self) -> bool {
    self.zeroed
  }

  #[inline]
  pub(crate) const fn read_only(&self) -> bool {
    self.read_only
  }

  #[inline]
  pub(crate) const fn effective_page_align_cap(&self) -> u32 {
    self.effective_page_align_cap
  }

  #[inline]
  pub(crate) const fn freelist_discarded(&self) -> bool {
    self.freelist_discarded
  }

  #[inline]
  pub(crate) const fn unify(&self) -> bool {
    self.unify || self.flag.contains(MemoryFlags::ON_DISK)
  }

  #[inline]
  pub(crate) fn header_v0(&self) -> &H0 {
    match &self.header_storage {
      // SAFETY: `off` was validated at construction and points to an initialized aligned `H0`.
      HeaderStorage::UnifiedV0(off) => unsafe { &*self.ptr.add(*off as usize).cast::<H0>() },
      HeaderStorage::HeapV0(h) => h,
      HeaderStorage::UnifiedV1(_) | HeaderStorage::HeapV1(_) => {
        unreachable!("header_v0 called on v1 arena")
      }
    }
  }

  #[inline]
  pub(crate) fn header_v1(&self) -> &H1 {
    match &self.header_storage {
      // SAFETY: `off` was validated at construction and points to an initialized aligned `H1`.
      HeaderStorage::UnifiedV1(off) => unsafe { &*self.ptr.add(*off as usize).cast::<H1>() },
      HeaderStorage::HeapV1(h) => h,
      HeaderStorage::UnifiedV0(_) | HeaderStorage::HeapV0(_) => {
        unreachable!("header_v1 called on v0 arena")
      }
    }
  }

  #[inline]
  pub(crate) fn load_allocated(&self) -> u32 {
    match self.format_version {
      FormatVersion::V0 => self.header_v0().load_allocated(),
      FormatVersion::V1 => self.header_v1().load_allocated(),
    }
  }

  #[inline]
  pub(crate) fn load_min_segment_size(&self) -> u32 {
    match self.format_version {
      FormatVersion::V0 => self.header_v0().load_min_segment_size(),
      FormatVersion::V1 => self.header_v1().load_min_segment_size(),
    }
  }

  #[inline]
  fn init_segregated_index(
    version: FormatVersion,
    freelist: Freelist,
    read_only: bool,
  ) -> Option<Box<UnsafeCell<SegregatedIndex>>> {
    if version == FormatVersion::V1
      && !read_only
      && matches!(freelist, Freelist::Optimistic | Freelist::Pessimistic)
    {
      Some(Box::new(UnsafeCell::new(SegregatedIndex::new())))
    } else {
      None
    }
  }

  /// Resets the segment in-place via `&self`, never forming `&mut Memory` so cached raw pointers
  /// into `HeaderStorage` remain valid across `self` and all sibling clones.
  pub(crate) unsafe fn clear(&self) {
    let old_allocated = self.load_allocated() as usize;
    let min_segment_size = self.load_min_segment_size();

    // SAFETY: Caller guarantees quiescence (no concurrent accesses or live guards).
    unsafe {
      if self.unify {
        if self.reserved > 0 {
          ptr::write_bytes(self.ptr, 0, self.reserved);
        }
        write_preamble(
          self.format_version,
          self.freelist as u8,
          self.magic_version,
          slice::from_raw_parts_mut(self.ptr.add(self.reserved), PREAMBLE_SIZE),
        );
        let pad_start = self.reserved + PREAMBLE_SIZE;
        if self.header_offset > pad_start {
          ptr::write_bytes(self.ptr.add(pad_start), 0, self.header_offset - pad_start);
        }
      } else {
        ptr::write_bytes(self.ptr, 0, self.data_offset);
      }

      match self.format_version {
        FormatVersion::V0 => self
          .header_v0()
          .reset_in_place(self.data_offset as u32, min_segment_size),
        FormatVersion::V1 => self
          .header_v1()
          .reset_in_place(self.data_offset as u32, min_segment_size),
      }

      if self.zeroed && old_allocated > self.data_offset {
        ptr::write_bytes(
          self.ptr.add(self.data_offset),
          0,
          old_allocated - self.data_offset,
        );
      }
    }

    if let Some(ref idx) = self.segregated_index {
      with_cell_mut(idx, SegregatedIndex::reset);
    }

    self.generation.bump();
  }

  #[inline]
  #[cfg(not(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))]
  pub(crate) fn truncate(&mut self, allocated: usize, size: usize) -> Result<(), Error> {
    let Ok(size_u32) = u32::try_from(size) else {
      return Err(Error::InsufficientSpace {
        requested: u32::MAX,
        available: self.room(),
      });
    };
    if size < self.data_offset {
      return Err(Error::InsufficientSpace {
        requested: self.data_offset as u32,
        available: size_u32,
      });
    }
    match &mut self.backend {
      MemoryBackend::Vec(aligned_vec, _) => {
        let resident = bounded_prefault_end(self.data_offset, self.prefault, size);
        let new = AlignedVec::try_new(size, aligned_vec.align, self.zeroed, resident).ok_or(
          Error::OutOfMemory {
            requested: size_u32,
          },
        )?;
        // SAFETY: `allocated <= size` and both buffers are disjoint.
        unsafe {
          let ptr = new.ptr.as_ptr();
          ptr::copy_nonoverlapping(aligned_vec.ptr.as_ptr(), ptr, allocated);
          self.ptr = ptr;
        }
        *aligned_vec = new;
      }
      MemoryBackend::Borrowed { whole } => {
        if size_u32 > *whole {
          return Err(Error::InsufficientSpace {
            requested: size_u32,
            available: *whole,
          });
        }
        let resident = bounded_prefault_end(self.data_offset, self.prefault, size);
        // SAFETY: `size <= whole`, and the slice is there for this arena alone. Nothing in use lies
        // behind its capacity.
        unsafe { take_lent(self.ptr, self.cap as usize, size, self.zeroed, resident) }.ok_or(
          Error::OutOfMemory {
            requested: size_u32,
          },
        )?;
      }
    }
    self.cap = size_u32;
    self.generation.bump();
    Ok(())
  }

  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn truncate(&mut self, allocated: usize, size: usize) -> std::io::Result<()> {
    let mut size_u32 = validate_mmap_capacity(size as u64, self.data_offset as u64)?;
    let data_offset = self.data_offset;
    let zeroed = self.zeroed;

    match &mut self.backend {
      MemoryBackend::Vec(aligned_vec, _) => {
        let resident = bounded_prefault_end(data_offset, self.prefault, size);
        // An error of this kind needs no memory itself.
        let new = AlignedVec::try_new(size, aligned_vec.align, zeroed, resident)
          .ok_or(std::io::ErrorKind::OutOfMemory)?;
        // SAFETY: `allocated <= size` and old/new heap allocations are disjoint.
        unsafe {
          let ptr = new.ptr.as_ptr();
          ptr::copy_nonoverlapping(aligned_vec.ptr.as_ptr(), ptr, allocated);
          self.ptr = ptr;
        }
        *aligned_vec = new;
      }
      MemoryBackend::Borrowed { whole } => {
        if size_u32 > *whole {
          return Err(invalid_input(format!(
            "the slice has room for an arena of {whole} bytes"
          )));
        }
        let resident = bounded_prefault_end(data_offset, self.prefault, size);
        // SAFETY: `size <= whole`, and the slice is there for this arena alone. Nothing in use lies
        // behind its capacity.
        unsafe { take_lent(self.ptr, self.cap as usize, size, zeroed, resident) }
          .ok_or(std::io::ErrorKind::OutOfMemory)?;
      }
      MemoryBackend::MmapMut {
        buf,
        file,
        opts,
        is_copy,
        ..
      } => {
        if *is_copy {
          return Err(std::io::Error::new(
            std::io::ErrorKind::Unsupported,
            "cannot truncate copy-on-write file mapping",
          ));
        }

        let target_len = opts
          .offset
          .checked_add(size_u32 as u64)
          .ok_or_else(|| invalid_input("arena file length overflow"))?;
        let file_ref = file
          .as_ref()
          .ok_or_else(|| invalid_input("backing file already closed"))?;
        let current_file_size = file_ref.metadata()?.len();

        #[cfg(not(windows))]
        {
          if current_file_size < target_len {
            file_ref.set_len(target_len)?;
          }
          let mut mmap = mmap_mut(opts.with_capacity(size_u32).to_mmap_options(), file_ref)?;
          settle_file(&mmap, opts, data_offset)?;
          let ptr = mmap.as_mut_ptr();
          let new_buf = Box::into_raw(Box::new(mmap));

          if !buf.is_null() {
            // SAFETY: Caller holds `&mut Memory` with `refs == 1`; old mapping is replaced by `new_buf`.
            let old = unsafe { Box::from_raw(*buf) };
            *buf = new_buf;
            drop(old);
          } else {
            *buf = new_buf;
          }
          self.ptr = ptr;
        }

        #[cfg(windows)]
        {
          let old_cap = self.cap;
          if !buf.is_null() {
            // SAFETY: Windows requires unmapping existing views before resizing the file handle.
            let old = unsafe { Box::from_raw(*buf) };
            *buf = ptr::null_mut();
            drop(old);
          }

          let mut restore_or_abort = |err: std::io::Error| -> std::io::Error {
            match mmap_mut(opts.with_capacity(old_cap).to_mmap_options(), file_ref) {
              Ok(mut restored) => {
                let ptr = restored.as_mut_ptr();
                *buf = Box::into_raw(Box::new(restored));
                self.ptr = ptr;
                err
              }
              Err(_) => super::abort(),
            }
          };

          if current_file_size < target_len
            && let Err(err) = file_ref.set_len(target_len)
          {
            return Err(restore_or_abort(err));
          }

          let mapped = mmap_mut(opts.with_capacity(size_u32).to_mmap_options(), file_ref)
            .and_then(|mmap| settle_file(&mmap, opts, data_offset).map(|()| mmap));
          let mut mmap = match mapped {
            Ok(m) => m,
            Err(err) => return Err(restore_or_abort(err)),
          };
          let ptr = mmap.as_mut_ptr();
          *buf = Box::into_raw(Box::new(mmap));
          self.ptr = ptr;
        }
      }
      MemoryBackend::Mmap { .. } => return Ok(()),
      MemoryBackend::AnonymousMmap { map, opts } => {
        let mut new = AnonMap::new(&opts.with_capacity(size_u32), data_offset)?;
        size_u32 = new.cap();
        let new_ptr = new.as_mut_ptr();
        // SAFETY: `allocated` bytes fit into both maps, which are disjoint.
        unsafe { ptr::copy_nonoverlapping(self.ptr, new_ptr, allocated) };
        self.ptr = new_ptr;
        *map = new;
      }
    }

    self.cap = size_u32;
    self.generation.bump();
    Ok(())
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[inline]
  pub(crate) const fn path(&self) -> Option<&PR> {
    match &self.backend {
      MemoryBackend::MmapMut { path, .. } => Some(path),
      MemoryBackend::Mmap { path, .. } => Some(path),
      _ => None,
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn huge_pages(&self) -> HugePagePolicy {
    match &self.backend {
      MemoryBackend::AnonymousMmap { map, .. } => map.huge_pages(),
      _ => HugePagePolicy::None,
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[inline]
  pub(crate) fn set_remove_on_drop(&self, val: bool) {
    match &self.backend {
      MemoryBackend::MmapMut { remove_on_drop, .. } => {
        remove_on_drop.store(val, Ordering::Release);
      }
      MemoryBackend::Mmap { remove_on_drop, .. } => {
        remove_on_drop.store(val, Ordering::Release);
      }
      _ => {}
    }
  }

  /// The greatest capacity that the memory of the segment has room for.
  #[inline]
  pub(crate) const fn room(&self) -> u32 {
    match self.backend {
      MemoryBackend::Borrowed { whole } => whole,
      _ => self.cap,
    }
  }

  pub(crate) fn alloc(opts: SegmentOptions) -> Result<Self, Error> {
    let alignment = Self::alignment(&opts)?;
    let cap = opts.capacity();
    let offsets = Self::offsets(&opts, cap)?;
    let resident = bounded_prefault_end(offsets.1, opts.prefault(), cap as usize);
    let mut vec = AlignedVec::try_new(cap as usize, alignment, opts.zeroed(), resident)
      .ok_or(Error::OutOfMemory { requested: cap })?;
    let ptr = vec.as_mut_ptr();
    let backend = MemoryBackend::Vec(vec, PhantomData);
    // SAFETY: The block begins at a multiple of `alignment` and has `cap` bytes, which are zeros if
    // the options say so. It goes with the arena, and nobody else knows it.
    Ok(unsafe { Self::new_at(ptr, cap, offsets, &opts, backend) })
  }

  /// Makes a segment in a slice that somebody has lent.
  ///
  /// # Safety
  /// `memory` comes from a `&mut` to the slice, and nobody uses the slice in another way for as long
  /// as the segment lives.
  pub(crate) unsafe fn in_slice(
    memory: NonNull<[MaybeUninit<u8>]>,
    opts: SegmentOptions,
  ) -> Result<Self, Error> {
    let alignment = Self::alignment(&opts)?;
    let start = memory.cast::<u8>();
    let lead = start.addr().get().wrapping_neg() & (alignment - 1);
    let whole = memory.len().saturating_sub(lead);
    // An offset has 32 bits.
    let whole = u32::try_from(whole).unwrap_or(u32::MAX);
    let cap = opts.capacity.unwrap_or(whole);
    if cap > whole {
      return Err(Error::InsufficientSpace {
        requested: cap,
        available: whole,
      });
    }
    let offsets = Self::offsets(&opts, cap)?;
    let resident = bounded_prefault_end(offsets.1, opts.prefault(), cap as usize);

    // SAFETY: `whole` is not 0, because the arena has a byte of its own at least. So it is what the
    // slice has behind `lead`, or less, and the caller has the slice for this arena alone.
    unsafe {
      let ptr = start.as_ptr().add(lead);
      take_lent(ptr, 0, cap as usize, opts.zeroed(), resident)
        .ok_or(Error::OutOfMemory { requested: cap })?;
      let backend = MemoryBackend::Borrowed { whole };
      Ok(Self::new_at(ptr, cap, offsets, &opts, backend))
    }
  }

  /// How a segment on the heap or in a slice is aligned: a power of two, and 8 at least. These have
  /// neither locks nor huge pages.
  fn alignment(opts: &SegmentOptions) -> Result<usize, Error> {
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    if opts.mlock() || opts.insists_on_huge_pages() {
      return Err(Error::Io(std::io::ErrorKind::Unsupported));
    }
    let header = match opts.format_version() {
      FormatVersion::V0 => mem::align_of::<H0>(),
      FormatVersion::V1 => mem::align_of::<H1>(),
    };
    Ok(opts.maximum_alignment().max(header).max(8))
  }

  /// Where the header and the blocks of such a segment begin, if `cap` bytes hold its own data.
  fn offsets(opts: &SegmentOptions, cap: u32) -> Result<(usize, usize), Error> {
    let reserved = opts.reserved() as usize;
    check_capacity_for_version::<H0, H1>(
      reserved,
      opts.unify(),
      opts.format_version(),
      cap as usize,
    )
  }

  /// Makes such a segment in the `cap` bytes from `ptr` on, and writes its own data to the first of
  /// them.
  ///
  /// # Safety
  /// - `ptr` is a multiple of [`alignment`](Self::alignment). The bytes are valid for reads and
  ///   writes for as long as `backend` lives, and nobody else uses them.
  /// - They are zeros if `opts` say so.
  /// - The offsets are those that [`offsets`](Self::offsets) returns for `cap`.
  unsafe fn new_at(
    ptr: *mut u8,
    cap: u32,
    (header_offset, data_offset): (usize, usize),
    opts: &SegmentOptions,
    backend: MemoryBackend<PR>,
  ) -> Self {
    let version = opts.format_version();
    let min_segment_size = opts.minimum_segment_size();
    let unify = opts.unify();
    let reserved = opts.reserved() as usize;

    // SAFETY: `data_offset <= cap` and `header_offset` is aligned for the chosen header type.
    let header_storage = unsafe {
      if !opts.zeroed() {
        // Zero the full `[0..data_offset)` prefix so reserved bytes, padding, and non-unified
        // marker byte are always initialized.
        ptr::write_bytes(ptr, 0, data_offset);
      }

      if unify {
        write_preamble(
          version,
          opts.freelist() as u8,
          opts.magic_version(),
          slice::from_raw_parts_mut(ptr.add(reserved), PREAMBLE_SIZE),
        );
        match version {
          FormatVersion::V0 => {
            ptr
              .add(header_offset)
              .cast::<H0>()
              .write(H0::new(data_offset as u32, min_segment_size));
            HeaderStorage::UnifiedV0(header_offset as u32)
          }
          FormatVersion::V1 => {
            ptr.add(header_offset).cast::<H1>().write(H1::new(
              data_offset as u32,
              min_segment_size,
              *PAGE_SIZE,
            ));
            HeaderStorage::UnifiedV1(header_offset as u32)
          }
        }
      } else {
        match version {
          FormatVersion::V0 => HeaderStorage::HeapV0(H0::new(data_offset as u32, min_segment_size)),
          FormatVersion::V1 => {
            HeaderStorage::HeapV1(H1::new(data_offset as u32, min_segment_size, *PAGE_SIZE))
          }
        }
      }
    };

    let segregated_index = Self::init_segregated_index(version, opts.freelist(), false);

    Self {
      refs: R::new(1),
      generation: G::new(1),
      #[cfg(target_has_atomic = "64")]
      freelist_locked: crossbeam_utils::CachePadded::new(AtomicBool::new(false)),
      reserved,
      cap,
      data_offset,
      header_offset,
      flag: MemoryFlags::empty(),
      header_storage,
      ptr,
      backend,
      segregated_index,
      format_version: version,
      effective_page_align_cap: u32::MAX,
      freelist_discarded: false,
      unify,
      magic_version: opts.magic_version(),
      freelist: opts.freelist(),
      read_only: false,
      max_retries: opts.maximum_retries(),
      zeroed: opts.zeroed(),
      prefault: opts.prefault(),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_mut<P: AsRef<std::path::Path>>(
    path: P,
    opts: SegmentOptions,
  ) -> std::io::Result<Self> {
    Self::map_mut_in(path.as_ref().to_path_buf(), opts, false, mmap_mut)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_copy<P: AsRef<std::path::Path>>(
    path: P,
    opts: SegmentOptions,
  ) -> std::io::Result<Self> {
    Self::map_mut_in(path.as_ref().to_path_buf(), opts, true, mmap_copy)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_mut_in(
    path: std::path::PathBuf,
    opts: SegmentOptions,
    is_copy: bool,
    f: impl FnOnce(MmapOptions, &std::fs::File) -> std::io::Result<memmap2::MmapMut>,
  ) -> std::io::Result<Self> {
    let opts = if is_copy {
      // Never allow copy-on-write mapping to create, truncate, or append to the backing file.
      // Explicit `with_write(true)` is preserved solely for callers extending a validated image
      // prior to private copy-on-write mapping.
      opts
        .with_create(false)
        .with_create_new(false)
        .with_read(true)
        .with_append(false)
        .with_truncate(false)
    } else {
      opts
    };
    let allow_file_extend = !is_copy || opts.write();
    let reserved = opts.reserved() as usize;

    // 1. Version-independent pre-open validation.
    check_file_options(&opts)?;
    if (opts.reserved() as u64)
      .checked_add(PREAMBLE_SIZE as u64)
      .is_none_or(|e| e > u32::MAX as u64)
    {
      return Err(invalid_input("file is not in a valid layout"));
    }

    let target_len = opts
      .capacity
      .map(|cap| {
        validate_mmap_capacity(cap as u64, (reserved + PREAMBLE_SIZE) as u64)?;
        opts
          .offset
          .checked_add(cap as u64)
          .ok_or_else(|| invalid_input("arena file length overflow"))
      })
      .transpose()?;

    if !opts.offset.is_multiple_of(8) {
      return Err(invalid_input("unaligned arena header"));
    }

    if !is_copy && (opts.create_new() || opts.truncate()) {
      let cap = opts
        .capacity
        .ok_or_else(|| invalid_input("arena capacity is required when creating or truncating"))?;
      let Some((_, prefix_size)) =
        header_meta_for_version::<H0, H1>(reserved, true, opts.format_version())
      else {
        return Err(invalid_input("file is not in a valid layout"));
      };
      validate_mmap_capacity(cap as u64, prefix_size as u64)?;
    }

    // 2. Atomic open / create / truncate.
    let (new_file, created, file) = opts.open::<H0, H1>(&path)?;
    let is_new = created || opts.is_blank::<H0, H1>(&file)?;
    let file_size = file.metadata()?.len();
    let original_available = file_size.saturating_sub(opts.offset);

    let min_segment_size = opts.minimum_segment_size();
    let mut freelist = opts.freelist();
    let magic_version = opts.magic_version();

    if !is_new {
      let min_preamble = (reserved as u64) + (PREAMBLE_SIZE as u64);
      if original_available < min_preamble {
        return Err(invalid_input("file is not in a valid layout"));
      }
      if opts.capacity.is_none() || !allow_file_extend {
        let mapped_len = opts
          .capacity
          .map_or(original_available, |cap| original_available.min(cap as u64));
        validate_mmap_capacity(mapped_len, min_preamble)?;
      }
    }

    // 3. Pre-extension validation before calling `file.set_len(target_len)`.
    if allow_file_extend
      && let Some(target_len) = target_len
      && file_size < target_len
    {
      if !is_new {
        let existing_len = usize::try_from(original_available).map_err(invalid_input)?;
        // SAFETY: Caller excludes concurrent external modifications while mapped.
        let existing = unsafe {
          MmapOptions::new()
            .offset(opts.offset)
            .len(existing_len)
            .map(&file)?
        };
        let validated = validate_existing_bytes::<H0, H1>(
          &existing,
          reserved,
          Some(freelist),
          magic_version,
          opts.legacy_v0_policy(),
          opts.recovery_mode(),
          false,
        )?;
        if !(existing.as_ptr().addr() + validated.header_offset)
          .is_multiple_of(validated.header_align)
        {
          return Err(invalid_input("unaligned arena header"));
        }
        drop(existing);
      }
      file.set_len(target_len)?;
    }

    // 4. Final mapping, validation, and post-`Deref` `as_mut_ptr()`.
    let mmap_opts = if !allow_file_extend {
      let mapped_len = opts
        .capacity
        .map_or(original_available, |cap| original_available.min(cap as u64));
      let mapped_u32 = validate_mmap_capacity(mapped_len, (reserved + PREAMBLE_SIZE) as u64)?;
      opts.with_capacity(mapped_u32).to_mmap_options()
    } else {
      opts.to_mmap_options()
    };
    let mut mmap = f(mmap_opts, &file)?;
    let cap_u32 = validate_mmap_capacity(mmap.len() as u64, (reserved + PREAMBLE_SIZE) as u64)?;
    let cap = cap_u32 as usize;

    let (
      version,
      header_offset,
      header_align,
      data_offset,
      allocated,
      all_free_head,
      page_alignment_cap,
      freelist_discarded,
    ) = if is_new {
      let ver = opts.format_version();
      let Some((hdr_off, data_off)) = header_meta_for_version::<H0, H1>(reserved, true, ver) else {
        return Err(invalid_input("file is not in a valid layout"));
      };
      if cap < data_off {
        return Err(invalid_input(
          "arena capacity is smaller than layout prefix",
        ));
      }
      let hdr_align = match ver {
        FormatVersion::V0 => mem::align_of::<H0>(),
        FormatVersion::V1 => mem::align_of::<H1>(),
      };
      (
        ver,
        hdr_off,
        hdr_align,
        data_off,
        data_off,
        SENTINEL_SEGMENT_NODE_OFFSET,
        *PAGE_SIZE,
        false,
      )
    } else {
      let existing_len = cap.min(usize::try_from(original_available).unwrap_or(usize::MAX));
      let v = validate_existing_bytes::<H0, H1>(
        &mmap[..existing_len],
        reserved,
        Some(freelist),
        magic_version,
        opts.legacy_v0_policy(),
        opts.recovery_mode(),
        false,
      )?;
      if cap < v.data_offset {
        return Err(invalid_input(
          "arena capacity is smaller than layout prefix",
        ));
      }
      if v.allocated > cap {
        return Err(std::io::Error::new(
          std::io::ErrorKind::InvalidData,
          "invalid arena allocation boundary",
        ));
      }
      if v.version == FormatVersion::V0 {
        // The list of a v0 file is sorted by the policy that it was created with.
        freelist = v.freelist;
      }
      (
        v.version,
        v.header_offset,
        v.header_align,
        v.data_offset,
        v.allocated,
        v.all_free_head,
        v.page_alignment_cap,
        v.freelist_discarded,
      )
    };

    if !(mmap.as_ptr().addr() + header_offset).is_multiple_of(header_align) {
      return Err(invalid_input("unaligned arena header"));
    }

    settle_file(&mmap, &opts, data_offset)?;

    // Derive root mutable pointer strictly after every `&mmap[..]`.
    let ptr = mmap.as_mut_ptr();
    let mut segregated_index = Self::init_segregated_index(version, freelist, false);

    // SAFETY: `ptr` carries mutable root provenance over `[0..cap)`, `header_offset` is aligned,
    // and `data_offset <= allocated <= cap`.
    let header_storage = unsafe {
      if is_new {
        ptr::write_bytes(ptr, 0, data_offset);
        write_preamble(
          version,
          freelist as u8,
          magic_version,
          slice::from_raw_parts_mut(ptr.add(reserved), PREAMBLE_SIZE),
        );
        match version {
          FormatVersion::V0 => {
            ptr
              .add(header_offset)
              .cast::<H0>()
              .write(H0::new(data_offset as u32, min_segment_size));
            HeaderStorage::UnifiedV0(header_offset as u32)
          }
          FormatVersion::V1 => {
            ptr.add(header_offset).cast::<H1>().write(H1::new(
              data_offset as u32,
              min_segment_size,
              *PAGE_SIZE,
            ));
            HeaderStorage::UnifiedV1(header_offset as u32)
          }
        }
      } else {
        let existing_len = cap.min(usize::try_from(original_available).unwrap_or(usize::MAX));
        if opts.zeroed() && existing_len > allocated {
          ptr::write_bytes(ptr.add(allocated), 0, existing_len - allocated);
        }
        match version {
          FormatVersion::V0 => {
            let hdr_ref = &*ptr.add(header_offset).cast::<H0>();
            if freelist_discarded {
              hdr_ref.discard_freelist_in_place();
            }
            HeaderStorage::UnifiedV0(header_offset as u32)
          }
          FormatVersion::V1 => {
            let hdr_ref = &*ptr.add(header_offset).cast::<H1>();
            if freelist_discarded {
              hdr_ref.discard_freelist_in_place();
            } else if let Some(ref mut idx_cell) = segregated_index {
              with_cell_mut(idx_cell, |idx| {
                freelist::rebuild_index_from_all_free_v1(
                  ptr,
                  data_offset as u32,
                  cap_u32,
                  all_free_head,
                  idx,
                );
              });
            }
            HeaderStorage::UnifiedV1(header_offset as u32)
          }
        }
      }
    };

    if is_new {
      // The header reaches the disk before anything else can, so that no loss of power leaves
      // data without it. On macOS, the flush alone ends in the cache of the drive.
      mmap.flush_range(reserved, data_offset - reserved)?;
      file.sync_all()?;
    }
    new_file.keep();

    let effective_page_align_cap = match version {
      FormatVersion::V0 => *PAGE_SIZE,
      FormatVersion::V1 => (*PAGE_SIZE).min(page_alignment_cap),
    };

    Ok(Self {
      refs: R::new(1),
      generation: G::new(1),
      #[cfg(target_has_atomic = "64")]
      freelist_locked: crossbeam_utils::CachePadded::new(AtomicBool::new(false)),
      reserved,
      cap: cap_u32,
      data_offset,
      header_offset,
      flag: MemoryFlags::ON_DISK | MemoryFlags::MMAP,
      header_storage,
      ptr,
      backend: MemoryBackend::MmapMut {
        remove_on_drop: AtomicBool::new(false),
        path: PR::new(path),
        buf: Box::into_raw(Box::new(mmap)),
        opts,
        file: Some(file),
        is_copy,
      },
      segregated_index,
      format_version: version,
      effective_page_align_cap,
      freelist_discarded: false,
      unify: true,
      magic_version,
      freelist,
      read_only: false,
      max_retries: opts.maximum_retries(),
      zeroed: opts.zeroed(),
      prefault: opts.prefault(),
    })
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map<P: AsRef<std::path::Path>>(
    path: P,
    opts: SegmentOptions,
  ) -> std::io::Result<Self> {
    Self::map_in(path.as_ref().to_path_buf(), opts, mmap)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_copy_read_only<P: AsRef<std::path::Path>>(
    path: P,
    opts: SegmentOptions,
  ) -> std::io::Result<Self> {
    Self::map_in(path.as_ref().to_path_buf(), opts, mmap_copy_read_only)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_in(
    path: std::path::PathBuf,
    opts: SegmentOptions,
    f: impl FnOnce(MmapOptions, &std::fs::File) -> std::io::Result<memmap2::Mmap>,
  ) -> std::io::Result<Self> {
    check_file_options(&opts)?;
    if !opts.offset.is_multiple_of(8) {
      return Err(invalid_input("unaligned arena header"));
    }
    let reserved = opts.reserved() as usize;
    let min_preamble = (opts.reserved() as u64)
      .checked_add(PREAMBLE_SIZE as u64)
      .filter(|&e| e <= u32::MAX as u64)
      .ok_or_else(|| invalid_input("file is not in a valid layout"))?;

    let opts = opts
      .with_create(false)
      .with_create_new(false)
      .with_read(true)
      .with_write(false)
      .with_append(false)
      .with_truncate(false);

    let (_, _, file) = opts.open::<H0, H1>(&path)?;
    let magic_version = opts.magic_version();
    let size = file.metadata()?.len();
    let offset = opts.offset();
    let available = size.saturating_sub(offset);
    let mapped_len = opts
      .capacity
      .map_or(available, |cap| available.min(cap as u64));
    validate_mmap_capacity(mapped_len, min_preamble)?;

    let mut mmap_opts = MmapOptions::new();
    if offset > 0 {
      mmap_opts.offset(offset);
    }
    if let Some(cap) = opts.capacity {
      mmap_opts.len(available.min(cap as u64) as usize);
    }

    let mmap = f(mmap_opts, &file)?;
    let len_u32 = validate_mmap_capacity(mmap.len() as u64, min_preamble)?;
    let len = len_u32 as usize;

    let v = validate_existing_bytes::<H0, H1>(
      &mmap[..len],
      reserved,
      None,
      magic_version,
      opts.legacy_v0_policy(),
      opts.recovery_mode(),
      true,
    )?;

    if !(mmap.as_ptr().addr() + v.header_offset).is_multiple_of(v.header_align) {
      return Err(invalid_input("unaligned arena header"));
    }

    settle_file(&mmap, &opts, v.data_offset)?;

    let ptr = mmap.as_ptr() as *mut u8;
    let header_storage = match v.version {
      FormatVersion::V0 => HeaderStorage::UnifiedV0(v.header_offset as u32),
      FormatVersion::V1 => HeaderStorage::UnifiedV1(v.header_offset as u32),
    };
    let effective_page_align_cap = match v.version {
      FormatVersion::V0 => *PAGE_SIZE,
      FormatVersion::V1 => (*PAGE_SIZE).min(v.page_alignment_cap),
    };

    Ok(Self {
      refs: R::new(1),
      generation: G::new(1),
      #[cfg(target_has_atomic = "64")]
      freelist_locked: crossbeam_utils::CachePadded::new(AtomicBool::new(false)),
      reserved,
      cap: len_u32,
      data_offset: v.data_offset,
      header_offset: v.header_offset,
      flag: MemoryFlags::ON_DISK | MemoryFlags::MMAP,
      header_storage,
      ptr,
      backend: MemoryBackend::Mmap {
        remove_on_drop: AtomicBool::new(false),
        path: PR::new(path),
        buf: Box::into_raw(Box::new(mmap)),
        file: Some(file),
      },
      segregated_index: None,
      format_version: v.version,
      effective_page_align_cap,
      freelist_discarded: v.freelist_discarded,
      unify: true,
      magic_version,
      freelist: v.freelist,
      read_only: true,
      max_retries: opts.maximum_retries(),
      zeroed: opts.zeroed(),
      prefault: opts.prefault(),
    })
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_anon(opts: SegmentOptions) -> std::io::Result<Self> {
    let unify = opts.unify();
    let reserved = opts.reserved() as usize;
    let version = opts.format_version();
    let Some((header_offset, data_offset)) =
      header_meta_for_version::<H0, H1>(reserved, unify, version)
    else {
      return Err(invalid_input("file is not in a valid layout"));
    };
    let mut map = AnonMap::new(&opts, data_offset)?;
    let ptr = map.as_mut_ptr();

    let freelist = opts.freelist();
    let min_segment_size = opts.minimum_segment_size();
    let magic_version = opts.magic_version();

    // Anonymous OS mappings are demand-zeroed; write only `[0..data_offset)` without eagerly
    // faulting unused pages above `data_offset`.
    // SAFETY: `data_offset <= map.cap()` and the arena begins at an OS page (`>= 4096`).
    let header_storage = unsafe {
      if unify {
        write_preamble(
          version,
          freelist as u8,
          magic_version,
          slice::from_raw_parts_mut(ptr.add(reserved), PREAMBLE_SIZE),
        );
        match version {
          FormatVersion::V0 => {
            ptr
              .add(header_offset)
              .cast::<H0>()
              .write(H0::new(data_offset as u32, min_segment_size));
            HeaderStorage::UnifiedV0(header_offset as u32)
          }
          FormatVersion::V1 => {
            ptr.add(header_offset).cast::<H1>().write(H1::new(
              data_offset as u32,
              min_segment_size,
              *PAGE_SIZE,
            ));
            HeaderStorage::UnifiedV1(header_offset as u32)
          }
        }
      } else {
        match version {
          FormatVersion::V0 => HeaderStorage::HeapV0(H0::new(data_offset as u32, min_segment_size)),
          FormatVersion::V1 => {
            HeaderStorage::HeapV1(H1::new(data_offset as u32, min_segment_size, *PAGE_SIZE))
          }
        }
      }
    };

    let segregated_index = Self::init_segregated_index(version, freelist, false);

    Ok(Self {
      refs: R::new(1),
      generation: G::new(1),
      #[cfg(target_has_atomic = "64")]
      freelist_locked: crossbeam_utils::CachePadded::new(AtomicBool::new(false)),
      reserved,
      cap: map.cap(),
      data_offset,
      header_offset,
      flag: MemoryFlags::MMAP,
      header_storage,
      ptr,
      backend: MemoryBackend::AnonymousMmap { map, opts },
      segregated_index,
      format_version: version,
      effective_page_align_cap: u32::MAX,
      freelist_discarded: false,
      unify,
      magic_version,
      freelist,
      read_only: false,
      max_retries: opts.maximum_retries(),
      zeroed: opts.zeroed(),
      prefault: opts.prefault(),
    })
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn lock_exclusive(&self) -> std::io::Result<()> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut {
        file: Some(file), ..
      }
      | MemoryBackend::Mmap {
        file: Some(file), ..
      } => FileExt::lock(file),
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn lock_shared(&self) -> std::io::Result<()> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut {
        file: Some(file), ..
      }
      | MemoryBackend::Mmap {
        file: Some(file), ..
      } => FileExt::lock_shared(file),
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn map_try_lock(res: Result<(), fs4::TryLockError>) -> std::io::Result<bool> {
    match res {
      Ok(()) => Ok(true),
      Err(fs4::TryLockError::WouldBlock) => Ok(false),
      Err(fs4::TryLockError::Error(err)) => Err(err),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn try_lock_exclusive(&self) -> std::io::Result<bool> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut {
        file: Some(file), ..
      }
      | MemoryBackend::Mmap {
        file: Some(file), ..
      } => Self::map_try_lock(FileExt::try_lock(file)),
      _ => Ok(false),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn try_lock_shared(&self) -> std::io::Result<bool> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut {
        file: Some(file), ..
      }
      | MemoryBackend::Mmap {
        file: Some(file), ..
      } => Self::map_try_lock(FileExt::try_lock_shared(file)),
      _ => Ok(false),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn unlock(&self) -> std::io::Result<()> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut {
        file: Some(file), ..
      }
      | MemoryBackend::Mmap {
        file: Some(file), ..
      } => FileExt::unlock(file),
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn check_lockable(&self, offset: usize, len: usize) -> std::io::Result<()> {
    if cfg!(windows) {
      return Err(unsupported(LOCK_ON_WINDOWS));
    }
    // These two share their first and their last page with others.
    match self.backend {
      MemoryBackend::Vec(..) => {
        return Err(unsupported("an arena on the heap cannot be locked in RAM"));
      }
      MemoryBackend::Borrowed { .. } => {
        return Err(unsupported("an arena in a slice cannot be locked in RAM"));
      }
      _ => {}
    }
    let cap = self.cap as usize;
    if offset.checked_add(len).is_none_or(|end| end > cap) {
      return Err(range_out_of_bounds(offset, len, cap));
    }
    Ok(())
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) unsafe fn mlock(&self, offset: usize, len: usize) -> std::io::Result<()> {
    self.check_lockable(offset, len)?;
    // SAFETY: Checked `offset + len <= cap`; `self.ptr` points into the live mapping.
    unsafe { lock(self.ptr.add(offset), len) }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) unsafe fn munlock(&self, offset: usize, len: usize) -> std::io::Result<()> {
    self.check_lockable(offset, len)?;
    // SAFETY: Checked `offset + len <= cap`; `self.ptr` points into the live mapping.
    unsafe { unlock(self.ptr.add(offset), len) }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush(&self) -> std::io::Result<()> {
    match &self.backend {
      MemoryBackend::MmapMut {
        buf: mmap,
        is_copy: false,
        ..
      } if !mmap.is_null() => {
        // SAFETY: Live `MmapMut` owned by `self`.
        unsafe { (&**mmap).flush() }
      }
      _ => Ok(()),
    }
  }

  /// Writes the whole segment to its file and waits until the file has it.
  ///
  /// Does nothing for a segment that no file keeps: one without a file, a read-only or a
  /// copy-on-write one, and one whose file goes with it.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn persist(&self) -> std::io::Result<()> {
    match &self.backend {
      MemoryBackend::MmapMut {
        file: Some(file),
        remove_on_drop,
        is_copy: false,
        ..
      } if !remove_on_drop.load(Ordering::Acquire) => {
        self.flush()?;
        file.sync_all()
      }
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_async(&self) -> std::io::Result<()> {
    match &self.backend {
      MemoryBackend::MmapMut {
        buf: mmap,
        is_copy: false,
        ..
      } if !mmap.is_null() => {
        // SAFETY: Live `MmapMut` owned by `self`.
        unsafe { (&**mmap).flush_async() }
      }
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    match &self.backend {
      MemoryBackend::MmapMut {
        buf: mmap,
        is_copy: false,
        ..
      } if !mmap.is_null() => {
        // SAFETY: Live `MmapMut` owned by `self`.
        let mmap = unsafe { &**mmap };
        let mmap_len = mmap.len();
        if offset.checked_add(len).is_none_or(|end| end > mmap_len) {
          return Err(range_out_of_bounds(offset, len, mmap_len));
        }
        mmap.flush_range(offset, len)
      }
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_async_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    match &self.backend {
      MemoryBackend::MmapMut {
        buf: mmap,
        is_copy: false,
        ..
      } if !mmap.is_null() => {
        // SAFETY: Live `MmapMut` owned by `self`.
        let mmap = unsafe { &**mmap };
        let mmap_len = mmap.len();
        if offset.checked_add(len).is_none_or(|end| end > mmap_len) {
          return Err(range_out_of_bounds(offset, len, mmap_len));
        }
        mmap.flush_async_range(offset, len)
      }
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn flush_header_and_range_impl(
    &self,
    offset: usize,
    len: usize,
    is_async: bool,
  ) -> std::io::Result<()> {
    let MemoryBackend::MmapMut {
      buf: mmap,
      is_copy: false,
      ..
    } = &self.backend
    else {
      return Ok(());
    };
    if mmap.is_null() {
      return Ok(());
    }
    // SAFETY: Live `MmapMut` owned by `self`.
    let mmap = unsafe { &**mmap };
    let mmap_len = mmap.len();
    let header_start = self.reserved;
    let header_end = self.data_offset;
    let header_len = header_end - header_start;

    let do_flush = |off: usize, n: usize| {
      if is_async {
        mmap.flush_async_range(off, n)
      } else {
        mmap.flush_range(off, n)
      }
    };

    let Some(flush_end) = offset.checked_add(len).filter(|&end| end <= mmap_len) else {
      return Err(range_out_of_bounds(offset, len, mmap_len));
    };

    if len == 0 {
      return do_flush(header_start, header_len);
    }

    let page_size = (*PAGE_SIZE) as usize;
    let header_start_page = header_start / page_size;
    let header_end_page = header_end.div_ceil(page_size);
    let range_start_page = offset / page_size;
    let range_end_page = flush_end.div_ceil(page_size);

    if header_start_page == range_start_page && header_end_page == range_end_page {
      let start = header_start.min(offset);
      return do_flush(start, header_end.max(flush_end) - start);
    }

    if offset <= header_start && header_end <= flush_end {
      return do_flush(offset, len);
    }

    do_flush(header_start, header_len).and_then(|()| do_flush(offset, len))
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_header_and_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    self.flush_header_and_range_impl(offset, len, false)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_async_header_and_range(
    &self,
    offset: usize,
    len: usize,
  ) -> std::io::Result<()> {
    self.flush_header_and_range_impl(offset, len, true)
  }

  #[inline]
  pub(crate) const fn as_mut_ptr(&self) -> *mut u8 {
    self.ptr
  }

  #[inline]
  pub(crate) const fn cap(&self) -> u32 {
    self.cap
  }

  #[inline]
  pub(crate) const fn refs(&self) -> &R {
    &self.refs
  }

  /// Releases file mappings on final segment drop.
  ///
  /// # Safety
  /// Must be called exclusively from the last live segment's `Drop` implementation.
  #[allow(unused_unsafe)]
  pub(crate) unsafe fn unmount(&mut self) {
    // SAFETY: Caller guarantees exclusive last-owner access during `Arena::drop`.
    unsafe {
      #[cfg(all(loom, test))]
      match &self.header_storage {
        HeaderStorage::UnifiedV0(off) => {
          ptr::drop_in_place(self.ptr.add(*off as usize).cast::<H0>());
        }
        HeaderStorage::UnifiedV1(off) => {
          ptr::drop_in_place(self.ptr.add(*off as usize).cast::<H1>());
        }
        HeaderStorage::HeapV0(_) | HeaderStorage::HeapV1(_) => {}
      }

      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      match &mut self.backend {
        MemoryBackend::MmapMut {
          buf,
          file,
          path,
          remove_on_drop,
          is_copy,
          ..
        } => {
          let remove = remove_on_drop.load(Ordering::Acquire);
          if !buf.is_null() {
            let _ = Box::from_raw(*buf);
            *buf = ptr::null_mut();
          }
          if remove {
            drop(file.take());
            let _ = std::fs::remove_file(path.as_path());
          } else if !*is_copy && let Some(f) = file.as_ref() {
            let _ = f.sync_all();
          }
        }
        MemoryBackend::Mmap {
          path,
          file,
          buf,
          remove_on_drop,
          ..
        } => {
          let remove = remove_on_drop.load(Ordering::Acquire);
          if !buf.is_null() {
            let _ = Box::from_raw(*buf);
            *buf = ptr::null_mut();
          }
          if remove {
            drop(file.take());
            let _ = std::fs::remove_file(path.as_path());
          }
        }
        _ => {}
      }
    }
  }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
pub(super) fn validate_mmap_capacity_with_max(
  cap: u64,
  prefix_size: u64,
  max_isize: u64,
) -> std::io::Result<u32> {
  let cap_u32 = u32::try_from(cap).map_err(|_| invalid_input("arena capacity exceeds u32::MAX"))?;
  if cap > max_isize || usize::try_from(cap_u32).is_err() {
    return Err(invalid_input("arena capacity exceeds isize::MAX"));
  }
  if cap < prefix_size {
    return Err(invalid_input(
      "arena capacity is smaller than layout prefix",
    ));
  }
  Ok(cap_u32)
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
pub(super) fn validate_mmap_capacity(cap: u64, prefix_size: u64) -> std::io::Result<u32> {
  validate_mmap_capacity_with_max(cap, prefix_size, isize::MAX as u64)
}

#[inline]
pub(crate) fn header_meta_for_version<H0, H1>(
  reserved: usize,
  unify: bool,
  version: FormatVersion,
) -> Option<(usize, usize)> {
  let reserved = u64::try_from(reserved).ok()?;
  let (header_offset, prefix_size) = if unify {
    let (align, size) = match version {
      FormatVersion::V0 => (mem::align_of::<H0>() as u64, mem::size_of::<H0>() as u64),
      FormatVersion::V1 => (mem::align_of::<H1>() as u64, mem::size_of::<H1>() as u64),
    };
    let header_offset = reserved
      .checked_next_multiple_of(align)?
      .checked_add(align)?;
    let prefix_size = header_offset.checked_add(size)?;
    (header_offset, prefix_size)
  } else {
    let prefix_size = reserved.checked_add(1)?;
    (prefix_size, prefix_size)
  };
  if prefix_size > u32::MAX as u64 {
    return None;
  }
  Some((
    usize::try_from(header_offset).ok()?,
    usize::try_from(prefix_size).ok()?,
  ))
}

#[inline]
fn check_capacity_for_version<H0, H1>(
  reserved: usize,
  unify: bool,
  version: FormatVersion,
  capacity: usize,
) -> Result<(usize, usize), Error> {
  let available = u32::try_from(capacity).unwrap_or(u32::MAX);
  let Some((header_offset, prefix_size)) =
    header_meta_for_version::<H0, H1>(reserved, unify, version)
  else {
    return Err(Error::InsufficientSpace {
      requested: u32::MAX,
      available,
    });
  };

  if prefix_size > capacity {
    return Err(Error::InsufficientSpace {
      requested: prefix_size as u32,
      available,
    });
  }

  Ok((header_offset, prefix_size))
}
