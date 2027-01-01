//! Differential live-interval model for `segment::Segment` and `segment::LocalSegment`.
//!
//! Backs the arena with a 64 KiB slice via `SegmentOptions::in_slice`, exercises `alloc_bytes`,
//! `alloc_bytes_zeroed`, `alloc_uninit` + `commit`, `alloc_uninit_aligned`, and `dealloc`,
//! and verifies every live `[offset, offset + len)` interval is aligned, in-bounds, pairwise
//! non-overlapping, and byte-exact until freed.
#![no_main]

use core::mem::MaybeUninit;

use libfuzzer_sys::fuzz_target;
use rarena_allocator::segment::{
  AnySegment, Borrows, Buffer, Freelist, LocalSegment, Segment, SegmentOptions,
};

const MAX_OPS: usize = 256;
const MAX_LIVE: usize = 64;

struct LiveSpan {
  offset: u32,
  len: u32,
  memory_offset: u32,
  memory_size: u32,
  tag: u8,
}

fn check_no_overlap(live: &[LiveSpan], start: u32, len: u32) {
  if len == 0 {
    return;
  }
  let end = start.checked_add(len).expect("span overflow");
  for other in live {
    if other.len == 0 {
      continue;
    }
    let os = other.offset;
    let oe = os + other.len;
    assert!(
      end <= os || oe <= start,
      "overlapping live offset spans: [{start}..{end}) vs [{os}..{oe})"
    );
  }
}

fn drive<'a, A: Borrows<'a>>(arena: &A, ops: &[u8]) {
  let mut live: Vec<LiveSpan> = Vec::new();
  let mut next_tag = 1u8;

  for chunk in ops.chunks_exact(4).take(MAX_OPS) {
    let op = chunk[0] % 5;
    match op {
      0 | 1 | 2 => {
        if live.len() >= MAX_LIVE {
          continue;
        }
        let size = (u16::from_le_bytes([chunk[1], chunk[2]]) as u32) % 2048 + 1;
        let align = 1u32 << (chunk[3] % 7); // 1, 2, 4, ..., 64
        let tag = next_tag;
        next_tag = next_tag.wrapping_add(1).max(1);

        let res = match op {
          0 => {
            // `alloc_uninit_aligned` + write + `commit`.
            arena.alloc_uninit_aligned(size, align).map(|mut vb| {
              let fill = vec![tag; size as usize];
              vb.put_slice(&fill).expect("put_slice fits reserved size");
              let span = vb.commit();
              (
                span.offset(),
                span.len(),
                span.memory_offset(),
                span.memory_size(),
              )
            })
          }
          1 => {
            // `alloc_bytes_zeroed` + verify zeros + detach.
            arena.alloc_bytes_zeroed(size).map(|mut bytes| {
              assert!(bytes.iter().all(|&b| b == 0), "alloc_bytes_zeroed not zero");
              bytes.fill(tag);
              let off = bytes.offset() as u32;
              let len = bytes.len() as u32;
              let moff = bytes.buffer_offset() as u32;
              let msize = bytes.buffer_capacity() as u32;
              // SAFETY: Tracked in `live` and freed via `arena.dealloc(moff, msize)`.
              unsafe { bytes.detach() };
              (off, len, moff, msize)
            })
          }
          _ => {
            // `alloc_bytes` + write + detach.
            arena.alloc_bytes(size).map(|mut bytes| {
              let fill = vec![tag; size as usize];
              bytes
                .put_slice(&fill)
                .expect("put_slice fits allocated capacity");
              let off = bytes.offset() as u32;
              let len = bytes.len() as u32;
              let moff = bytes.buffer_offset() as u32;
              let msize = bytes.buffer_capacity() as u32;
              // SAFETY: Tracked in `live` and freed via `arena.dealloc(moff, msize)`.
              unsafe { bytes.detach() };
              (off, len, moff, msize)
            })
          }
        };

        if let Ok((offset, len, memory_offset, memory_size)) = res {
          if op == 0 {
            // SAFETY: `offset` was just returned by `alloc_uninit_aligned` inside `arena`.
            let ptr = unsafe { arena.get_pointer(offset as usize) };
            assert_eq!(
              (ptr as usize) % (align as usize),
              0,
              "misaligned segment allocation"
            );
          }
          assert_eq!(len, size);
          assert!((offset as usize) >= arena.data_offset());
          assert!((offset as usize) + (len as usize) <= arena.allocated());
          check_no_overlap(&live, offset, len);
          live.push(LiveSpan {
            offset,
            len,
            memory_offset,
            memory_size,
            tag,
          });
        }
      }
      3 => {
        // Verify payload bytes of one live span.
        if live.is_empty() {
          continue;
        }
        let idx = (chunk[1] as usize) % live.len();
        let span = &live[idx];
        // SAFETY: Single-threaded fuzz driver; no concurrent mutation overlaps `span`.
        let bytes = unsafe { arena.get_bytes(span.offset as usize, span.len as usize) };
        assert!(
          bytes.iter().all(|&b| b == span.tag),
          "live offset span corrupted"
        );
      }
      _ => {
        // Verify and deallocate one live span.
        if live.is_empty() {
          continue;
        }
        let idx = (chunk[1] as usize) % live.len();
        let span = live.swap_remove(idx);
        // SAFETY: Single-threaded fuzz driver; no concurrent mutation overlaps `span`.
        let bytes = unsafe { arena.get_bytes(span.offset as usize, span.len as usize) };
        assert!(
          bytes.iter().all(|&b| b == span.tag),
          "offset span corrupted before dealloc"
        );
        // SAFETY: `span` is exclusively owned and detached/committed in `arena`.
        let _ = unsafe { arena.dealloc(span.memory_offset, span.memory_size) };
      }
    }
  }

  for span in live.drain(..) {
    // SAFETY: Single-threaded fuzz driver; no concurrent mutation overlaps `span`.
    let bytes = unsafe { arena.get_bytes(span.offset as usize, span.len as usize) };
    assert!(
      bytes.iter().all(|&b| b == span.tag),
      "offset span corrupted at teardown"
    );
    // SAFETY: `span` is live in `arena`.
    let _ = unsafe { arena.dealloc(span.memory_offset, span.memory_size) };
  }
}

fuzz_target!(|data: &[u8]| {
  let Some((&cfg, ops)) = data.split_first() else {
    return;
  };
  let freelist = match cfg & 3 {
    0 => Freelist::Pessimistic,
    1 => Freelist::Optimistic,
    _ => Freelist::None,
  };
  let zeroed = cfg & 4 != 0;
  let mut backing = vec![MaybeUninit::<u8>::uninit(); 64 * 1024];
  let opts = SegmentOptions::new()
    .with_freelist(freelist)
    .with_zeroed(zeroed);

  if cfg & 8 == 0 {
    let arena = opts
      .in_slice::<Segment<'_>>(&mut backing)
      .expect("sync offset arena in slice");
    drive(&arena, ops);
  } else {
    let arena = opts
      .in_slice::<LocalSegment<'_>>(&mut backing)
      .expect("unsync offset arena in slice");
    drive(&arena, ops);
  }
});
