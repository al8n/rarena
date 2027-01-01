//! Differential live-interval model for `LocalHybridArena`, `LocalSlabTlsfArena`,
//! and slice-backed `LocalTlsfArena`.
//!
//! Tracks every live allocation `(start, len, layout, tag)` and verifies after each
//! allocation, grow, shrink, and deallocation that:
//! - every block is properly aligned to `layout.align()` and at least `layout.size()` bytes;
//! - every non-empty block lies inside the arena bounds;
//! - no two live intervals overlap;
//! - `allocate_zeroed` / `grow_zeroed` zero all fresh bytes;
//! - payload bytes survive untouched across neighbors' allocations, resizes, and frees;
//! - `stats().region_live_allocs()` matches the live-interval count and `try_destroy()` succeeds
//!   once all live blocks are returned.
#![no_main]

use core::{
  alloc::{Allocator, Layout},
  mem::MaybeUninit,
  ptr::NonNull,
};

use libfuzzer_sys::fuzz_target;
use rarena_allocator::arena::{
  ArenaOptions, BackingKind, EpochOptions, LocalHybridArena, LocalSlabTlsfArena, LocalTlsfArena,
  MemoryOptions, PurgeMode, TlsfOptions,
};

const MAX_OPS: usize = 256;
const MAX_LIVE: usize = 64;

struct Live {
  ptr: NonNull<u8>,
  layout: Layout,
  len: usize,
  tag: u8,
}

impl Live {
  fn range(&self) -> (usize, usize) {
    let start = self.ptr.addr().get();
    (start, start + self.len)
  }
}

fn check_no_overlap(live: &[Live], start: usize, len: usize, skip_idx: Option<usize>) {
  if len == 0 {
    return;
  }
  let end = start
    .checked_add(len)
    .expect("live allocation range overflow");
  for (i, other) in live.iter().enumerate() {
    if Some(i) == skip_idx || other.len == 0 {
      continue;
    }
    let (os, oe) = other.range();
    assert!(
      end <= os || oe <= start,
      "overlapping live allocations: [{start:#x}..{end:#x}) vs [{os:#x}..{oe:#x})"
    );
  }
}

/// Fill deterministic sentinel bytes at head, middle, and tail of `len` bytes.
unsafe fn write_tag(ptr: NonNull<u8>, len: usize, tag: u8) {
  if len == 0 {
    return;
  }
  // SAFETY: Caller guarantees `[ptr, ptr + len)` is exclusively owned and writable.
  let slice = unsafe { core::slice::from_raw_parts_mut(ptr.as_ptr(), len) };
  slice[0] = tag;
  if len > 2 {
    slice[len / 2] = tag.wrapping_add(1);
  }
  if len > 1 {
    slice[len - 1] = tag.wrapping_add(2);
  }
}

unsafe fn verify_tag(ptr: NonNull<u8>, len: usize, tag: u8) {
  if len == 0 {
    return;
  }
  // SAFETY: Caller guarantees `[ptr, ptr + len)` was tagged by `write_tag`.
  let slice = unsafe { core::slice::from_raw_parts(ptr.as_ptr(), len) };
  assert_eq!(slice[0], tag, "head byte corrupted");
  if len > 2 {
    assert_eq!(slice[len / 2], tag.wrapping_add(1), "middle byte corrupted");
  }
  if len > 1 {
    assert_eq!(slice[len - 1], tag.wrapping_add(2), "tail byte corrupted");
  }
}

/// Decode a size (0..=16384) and power-of-two alignment (1..=512).
fn decode_layout(size_lo: u8, size_hi: u8, align_byte: u8) -> Layout {
  let raw_size = u16::from_le_bytes([size_lo, size_hi]) as usize;
  let size = match raw_size % 8 {
    0 => 0,
    1..=4 => 1 + (raw_size % 256),
    5..=6 => 256 + (raw_size % 4096),
    _ => 4096 + (raw_size % 12_289),
  };
  let align = 1usize << (align_byte % 10); // 1, 2, 4, ..., 512
  Layout::from_size_align(size, align).expect("valid layout")
}

fn drive_arena<A: Allocator>(
  arena: &mut A,
  contains: impl Fn(&A, *const u8) -> bool,
  live_count: impl Fn(&A) -> usize,
  purge: impl Fn(&A),
  reset: impl Fn(&mut A),
  ops: &[u8],
) {
  let mut live: Vec<Live> = Vec::new();
  let mut next_tag = 1u8;

  for chunk in ops.chunks_exact(4).take(MAX_OPS) {
    let op = chunk[0] % 8;
    match op {
      0 | 1 | 2 => {
        if live.len() >= MAX_LIVE {
          continue;
        }
        let layout = decode_layout(chunk[1], chunk[2], chunk[3]);
        let zeroed = op == 1;
        let res = if zeroed {
          arena.allocate_zeroed(layout)
        } else {
          arena.allocate(layout)
        };
        if let Ok(block) = res {
          let ptr = block.cast::<u8>();
          let len = block.len();
          let start = ptr.addr().get();
          assert_eq!(start % layout.align(), 0, "misaligned allocation");
          assert!(len >= layout.size(), "allocation shorter than requested");
          if layout.size() > 0 {
            assert!(contains(arena, ptr.as_ptr()), "allocation outside arena");
            check_no_overlap(&live, start, len, None);
            if zeroed {
              // SAFETY: Newly allocated zeroed block of `len` bytes.
              let bytes = unsafe { core::slice::from_raw_parts(ptr.as_ptr(), len) };
              assert!(bytes.iter().all(|&b| b == 0), "allocate_zeroed not zero");
            }
          }
          let tag = next_tag;
          next_tag = next_tag.wrapping_add(3).max(1);
          // SAFETY: Exclusively owned newly allocated slice of `layout.size()` bytes.
          unsafe { write_tag(ptr, layout.size(), tag) };
          live.push(Live {
            ptr,
            layout,
            len,
            tag,
          });
        }
      }
      3 | 4 => {
        // Grow or grow_zeroed an existing live allocation.
        if live.is_empty() {
          continue;
        }
        let idx = (chunk[1] as usize) % live.len();
        let old_layout = live[idx].layout;
        let extra = 1 + (u16::from_le_bytes([chunk[2], chunk[3] & 0x3F]) as usize % 4096);
        let new_size = old_layout.size().saturating_add(extra).min(32 * 1024);
        let new_align =
          1usize << ((chunk[3] >> 6) + old_layout.align().trailing_zeros() as u8).min(9);
        let new_layout = Layout::from_size_align(new_size, new_align).expect("valid grow layout");
        let zeroed = op == 4;

        // SAFETY: `live[idx]` is live with `old_layout`.
        unsafe { verify_tag(live[idx].ptr, old_layout.size(), live[idx].tag) };
        let res = if zeroed {
          // SAFETY: `live[idx]` came from `arena` with `old_layout` and `new_size >= old_layout.size()`.
          unsafe { arena.grow_zeroed(live[idx].ptr, old_layout, new_layout) }
        } else {
          // SAFETY: As above.
          unsafe { arena.grow(live[idx].ptr, old_layout, new_layout) }
        };
        if let Ok(block) = res {
          let ptr = block.cast::<u8>();
          let len = block.len();
          let start = ptr.addr().get();
          assert_eq!(start % new_layout.align(), 0, "misaligned grow");
          assert!(len >= new_layout.size(), "grown block too short");
          if new_layout.size() > 0 {
            assert!(contains(arena, ptr.as_ptr()), "grown block outside arena");
            check_no_overlap(&live, start, len, Some(idx));
            // Old prefix bytes must be preserved.
            // SAFETY: Old `old_layout.size()` bytes were preserved by `grow`.
            unsafe { verify_tag(ptr, old_layout.size(), live[idx].tag) };
            if zeroed && len > old_layout.size() {
              // SAFETY: Grown tail `[old_layout.size()..len)` must be zeroed.
              let tail = unsafe {
                core::slice::from_raw_parts(
                  ptr.as_ptr().add(old_layout.size()),
                  len - old_layout.size(),
                )
              };
              assert!(tail.iter().all(|&b| b == 0), "grow_zeroed tail not zero");
            }
          }
          let tag = next_tag;
          next_tag = next_tag.wrapping_add(3).max(1);
          // SAFETY: Exclusively owned grown block of `new_layout.size()` bytes.
          unsafe { write_tag(ptr, new_layout.size(), tag) };
          live[idx] = Live {
            ptr,
            layout: new_layout,
            len,
            tag,
          };
        } else {
          // On failure the old block must remain intact.
          // SAFETY: Failed grow leaves the old allocation untouched.
          unsafe { verify_tag(live[idx].ptr, old_layout.size(), live[idx].tag) };
        }
      }
      5 => {
        // Shrink an existing live allocation.
        if live.is_empty() {
          continue;
        }
        let idx = (chunk[1] as usize) % live.len();
        let old_layout = live[idx].layout;
        let new_size = if old_layout.size() == 0 {
          0
        } else {
          (chunk[2] as usize) % (old_layout.size() + 1)
        };
        let new_align = 1usize << ((chunk[3] as u32) % (old_layout.align().trailing_zeros() + 1));
        let new_layout = Layout::from_size_align(new_size, new_align).expect("valid shrink layout");

        // SAFETY: `live[idx]` is live with `old_layout`.
        unsafe { verify_tag(live[idx].ptr, old_layout.size(), live[idx].tag) };
        let old_head = if new_size > 0 {
          // SAFETY: `new_size <= old_layout.size()`, so byte 0 is initialized.
          Some(unsafe { live[idx].ptr.as_ptr().read() })
        } else {
          None
        };
        // SAFETY: `live[idx]` came from `arena` with `old_layout` and `new_size <= old_layout.size()`.
        if let Ok(block) = unsafe { arena.shrink(live[idx].ptr, old_layout, new_layout) } {
          let ptr = block.cast::<u8>();
          let len = block.len();
          let start = ptr.addr().get();
          assert_eq!(start % new_layout.align(), 0, "misaligned shrink");
          assert!(len >= new_layout.size(), "shrunk block too short");
          if let Some(head) = old_head {
            assert!(contains(arena, ptr.as_ptr()), "shrunk block outside arena");
            check_no_overlap(&live, start, len, Some(idx));
            // SAFETY: Byte 0 of the preserved prefix was read before `shrink`.
            assert_eq!(
              unsafe { ptr.as_ptr().read() },
              head,
              "shrink corrupted prefix"
            );
          }
          let tag = next_tag;
          next_tag = next_tag.wrapping_add(3).max(1);
          // SAFETY: Exclusively owned shrunk block.
          unsafe { write_tag(ptr, new_layout.size(), tag) };
          live[idx] = Live {
            ptr,
            layout: new_layout,
            len,
            tag,
          };
        }
      }
      6 => {
        // Deallocate one live block.
        if live.is_empty() {
          continue;
        }
        let idx = (chunk[1] as usize) % live.len();
        let entry = live.swap_remove(idx);
        // SAFETY: `entry` is live with `entry.layout`.
        unsafe {
          verify_tag(entry.ptr, entry.layout.size(), entry.tag);
          arena.deallocate(entry.ptr, entry.layout);
        }
      }
      _ => {
        // Purge or full reset.
        if chunk[1] & 1 == 0 {
          purge(arena);
        } else if chunk[1] & 7 == 1 {
          for entry in &live {
            // SAFETY: Every entry in `live` is valid before `reset`.
            unsafe { verify_tag(entry.ptr, entry.layout.size(), entry.tag) };
          }
          live.clear();
          reset(arena);
        }
      }
    }

    let expected_non_zst = live.iter().filter(|e| e.layout.size() > 0).count();
    assert_eq!(live_count(arena), expected_non_zst);
  }

  for entry in live.drain(..) {
    // SAFETY: Every remaining entry is live with `entry.layout`.
    unsafe {
      verify_tag(entry.ptr, entry.layout.size(), entry.tag);
      arena.deallocate(entry.ptr, entry.layout);
    }
  }
  assert_eq!(live_count(arena), 0);
}

fuzz_target!(|data: &[u8]| {
  let Some((&cfg, ops)) = data.split_first() else {
    return;
  };
  let zero_on_free = cfg & 1 != 0;
  let opts = ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(512 * 1024)
        .with_zero_on_free(zero_on_free),
    )
    .with_tlsf(TlsfOptions::new().with_span_size(64 * 1024))
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(64 * 1024)
        .with_initial_chunks(1),
    );

  match (cfg >> 1) % 3 {
    0 => {
      let mut arena = LocalHybridArena::try_new(opts).expect("LocalHybridArena init");
      drive_arena(
        &mut arena,
        |a, p| a.contains(p),
        |a| a.stats().region_live_allocs(),
        |a| {
          let _ = a.purge(PurgeMode::ToPool);
        },
        |a| a.reset(),
        ops,
      );
      arena.reset();
      assert_eq!(arena.stats().region_live_allocs(), 0);
      arena.try_destroy().expect("clean destroy");
    }
    1 => {
      let mut arena = LocalSlabTlsfArena::try_new(opts).expect("LocalSlabTlsfArena init");
      drive_arena(
        &mut arena,
        |a, p| a.contains(p),
        |a| a.stats().region_live_allocs(),
        |a| {
          let _ = a.purge(PurgeMode::ToPool);
        },
        |a| a.reset(),
        ops,
      );
      arena.reset();
      assert_eq!(arena.stats().region_live_allocs(), 0);
      arena.try_destroy().expect("clean destroy");
    }
    _ => {
      let mut backing = vec![MaybeUninit::<u8>::uninit(); 64 * 1024];
      let slice_opts =
        ArenaOptions::new().with_memory(MemoryOptions::new().with_zero_on_free(zero_on_free));
      let mut arena =
        LocalTlsfArena::try_from_slice(&mut backing, slice_opts).expect("LocalTlsfArena slice");
      drive_arena(
        &mut arena,
        |a, p| a.contains(p),
        |a| a.stats().region_live_allocs(),
        |a| {
          let _ = a.purge(PurgeMode::ToPool);
        },
        |a| a.reset(),
        ops,
      );
      arena.reset();
      assert_eq!(arena.stats().region_live_allocs(), 0);
      arena.try_destroy().expect("clean destroy");
    }
  }
});
