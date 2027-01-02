//! Overflowing virtual capacities, extreme `Layout` allocation errors,
//! arena-backed `Vec`/`Box` differential behavior, exact-once `Drop` counting
//! across `retain` unwinds, arena-scoped cyclic graphs, and concurrent
//! independent arena construction.
#![cfg(all(
  feature = "arena",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "ptr"
))]

use core::{
  alloc::{Allocator, Layout},
  cell::Cell,
  mem::MaybeUninit,
};
use std::sync::{
  Arc,
  atomic::{AtomicUsize, Ordering},
};

#[cfg(target_has_atomic = "64")]
use rarena_allocator::arena::{Arena, SyncOptions};
use rarena_allocator::arena::{
  ArenaOptions, BackingKind, Config, Epoch, EpochOptions, Hybrid, LocalArena, MemoryOptions, Slab,
  Tlsf, TlsfOptions,
};

mod support;

use support::config::Pages4K;

fn heap_opts(capacity: usize) -> ArenaOptions {
  ArenaOptions::new()
    .with_memory(
      MemoryOptions::new()
        .with_backing(BackingKind::AlignedHeap)
        .with_virtual_capacity(capacity),
    )
    .with_epoch(
      EpochOptions::new()
        .with_chunk_size(4096)
        .with_initial_chunks(0),
    )
    .with_tlsf(
      TlsfOptions::new()
        .with_span_size(4096)
        .with_huge_direct_threshold(16 << 10),
    )
}

#[cfg(target_has_atomic = "64")]
fn sync_heap_opts(capacity: usize) -> ArenaOptions {
  heap_opts(capacity).with_sync(SyncOptions::new().with_max_shards(4))
}

struct Rng(u64);

impl Rng {
  fn new(seed: u64) -> Self {
    Self(seed)
  }

  fn next_u64(&mut self) -> u64 {
    self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = self.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
  }

  fn gen_range(&mut self, upper: usize) -> usize {
    (self.next_u64() as usize) % upper
  }
}

#[derive(Debug)]
struct Tracked {
  id: usize,
  dropped: Arc<AtomicUsize>,
}

impl Tracked {
  fn new(id: usize, created: &Arc<AtomicUsize>, dropped: &Arc<AtomicUsize>) -> Self {
    created.fetch_add(1, Ordering::SeqCst);
    Self {
      id,
      dropped: Arc::clone(dropped),
    }
  }
}

impl Drop for Tracked {
  fn drop(&mut self) {
    self.dropped.fetch_add(1, Ordering::SeqCst);
  }
}

#[test]
fn arena_construction_rejects_overflowing_virtual_capacities() {
  let over_isize = (isize::MAX as usize) + 1;

  for cap in [over_isize, usize::MAX] {
    let opts = heap_opts(cap);
    assert!(LocalArena::<Pages4K<Epoch>>::try_new(opts).is_err());
    assert!(LocalArena::<Pages4K<Slab>>::try_new(opts).is_err());
    assert!(LocalArena::<Pages4K<Tlsf>>::try_new(opts).is_err());
    assert!(LocalArena::<Pages4K<Hybrid>>::try_new(opts).is_err());

    #[cfg(target_has_atomic = "64")]
    {
      let sopts = sync_heap_opts(cap);
      assert!(Arena::<Pages4K<Hybrid>>::try_new(sopts).is_err());
    }
  }
}

#[test]
fn arena_allocate_rejects_near_isize_max_layout_without_overflow() {
  let huge = Layout::from_size_align(isize::MAX as usize, 1).unwrap();
  let near_aligned = Layout::from_size_align((isize::MAX as usize) - 63, 64).unwrap();

  fn check_local<C: Config>() {
    let arena = LocalArena::<C>::try_new(heap_opts(256 << 10)).unwrap();
    let guard = Box::new_in(0xCAFE_BABE_u64, &arena);

    assert!(arena.allocate(huge).is_err());
    assert!(arena.allocate_zeroed(huge).is_err());
    assert!(arena.allocate(near_aligned).is_err());

    assert_eq!(*guard, 0xCAFE_BABE_u64);
    let after = Box::new_in(0x1234_5678_u64, &arena);
    assert_eq!(*after, 0x1234_5678_u64);
  }

  check_local::<Pages4K<Epoch>>();
  check_local::<Pages4K<Slab>>();
  check_local::<Pages4K<Tlsf>>();
  check_local::<Pages4K<Hybrid>>();

  #[cfg(target_has_atomic = "64")]
  {
    let arena = Arena::<Pages4K<Hybrid>>::try_new(sync_heap_opts(512 << 10)).unwrap();
    let guard = Box::new_in(0xDEAD_BEEF_u64, &arena);
    assert!(arena.allocate(huge).is_err());
    assert!(arena.allocate_zeroed(huge).is_err());
    assert!(arena.allocate(near_aligned).is_err());
    assert_eq!(*guard, 0xDEAD_BEEF_u64);
    let after = Box::new_in(0x9999_u64, &arena);
    assert_eq!(*after, 0x9999_u64);
  }
}

#[test]
fn arena_backed_vec_growth_write_shrink_and_differential_oracle() {
  fn exercise<A: Allocator>(alloc: &A) {
    // 1. Repeated push growth, extend_from_slice, resize, shrink_to_fit, and clear.
    let count = if cfg!(miri) { 128 } else { 512 };
    let mut v: Vec<u64, &A> = Vec::new_in(alloc);
    for i in 0..count {
      v.push(i as u64 * 3 + 1);
    }
    assert_eq!(v.len(), count);
    for i in 0..count {
      assert_eq!(v[i], i as u64 * 3 + 1);
    }

    let extra: Vec<u64> = (0..64).map(|x| 10_000 + x).collect();
    v.extend_from_slice(&extra);
    assert_eq!(v.len(), count + 64);
    assert_eq!(&v[count..], extra.as_slice());

    v.resize(40, 0x5555);
    v.shrink_to_fit();
    assert_eq!(v.len(), 40);
    assert!(v.capacity() >= 40);

    v.resize(96, 0xAAAA);
    assert_eq!(v.len(), 96);
    assert!(v[40..96].iter().all(|&x| x == 0xAAAA));

    v.clear();
    v.shrink_to_fit();
    assert!(v.is_empty());

    // 2. std::io::Write into Vec<u8, &A> matching std::vec::Vec<u8>.
    #[cfg(feature = "std")]
    {
      use std::io::Write;
      let mut arena_bytes: Vec<u8, &A> = Vec::new_in(alloc);
      let mut std_bytes: Vec<u8> = Vec::new();
      for chunk in [
        b"".as_slice(),
        b"alpha-",
        b"beta-gamma-delta-",
        &[0xCC; 128],
        b"-omega",
      ] {
        arena_bytes.write_all(chunk).unwrap();
        std_bytes.write_all(chunk).unwrap();
      }
      arena_bytes.flush().unwrap();
      assert_eq!(arena_bytes.as_slice(), std_bytes.as_slice());
    }

    // 3. Randomized operation sequence matching std::vec::Vec<u64>.
    let mut rng = Rng::new(0xA18_C0DE_5EED);
    let steps = if cfg!(miri) { 60 } else { 250 };
    let mut got: Vec<u64, &A> = Vec::new_in(alloc);
    let mut want: Vec<u64> = Vec::new();

    for step in 0..steps {
      match rng.gen_range(8) {
        0 | 1 => {
          let val = rng.next_u64();
          got.push(val);
          want.push(val);
        }
        2 => {
          assert_eq!(got.pop(), want.pop());
        }
        3 => {
          let n = rng.gen_range(16);
          let batch: Vec<u64> = (0..n).map(|i| (step as u64) * 100 + i as u64).collect();
          got.extend_from_slice(&batch);
          want.extend_from_slice(&batch);
        }
        4 => {
          let pos = rng.gen_range(got.len() + 1);
          let val = step as u64;
          got.insert(pos, val);
          want.insert(pos, val);
        }
        5 if !got.is_empty() => {
          let pos = rng.gen_range(got.len());
          assert_eq!(got.remove(pos), want.remove(pos));
        }
        6 => {
          let target = rng.gen_range(64);
          let fill = step as u64 ^ 0xFF;
          got.resize(target, fill);
          want.resize(target, fill);
        }
        _ => {
          if got.len() > 24 {
            let half = got.len() / 2;
            got.truncate(half);
            want.truncate(half);
            got.shrink_to_fit();
            want.shrink_to_fit();
          }
        }
      }
      assert_eq!(got.as_slice(), want.as_slice());
    }
  }

  let local_hybrid = LocalArena::<Pages4K<Hybrid>>::try_new(heap_opts(512 << 10)).unwrap();
  exercise(&local_hybrid);

  let local_tlsf = LocalArena::<Pages4K<Tlsf>>::try_new(heap_opts(512 << 10)).unwrap();
  exercise(&local_tlsf);

  let local_epoch = LocalArena::<Pages4K<Epoch>>::try_new(heap_opts(512 << 10)).unwrap();
  exercise(&local_epoch);

  #[cfg(target_has_atomic = "64")]
  {
    let sync_hybrid = Arena::<Pages4K<Hybrid>>::try_new(sync_heap_opts(512 << 10)).unwrap();
    exercise(&sync_hybrid);
  }
}

#[test]
fn arena_backed_collections_exact_drop_counting_retain_unwind_and_cycles() {
  fn check_drops<A: Allocator>(alloc: &A) {
    let created = Arc::new(AtomicUsize::new(0));
    let dropped = Arc::new(AtomicUsize::new(0));

    {
      let mut v: Vec<Tracked, &A> = Vec::new_in(alloc);
      for id in 0..48 {
        v.push(Tracked::new(id, &created, &dropped));
      }
      assert_eq!(dropped.load(Ordering::SeqCst), 0);

      let popped = v.pop().unwrap();
      assert_eq!(popped.id, 47);
      drop(popped);
      assert_eq!(dropped.load(Ordering::SeqCst), 1);

      v.truncate(20);
      assert_eq!(dropped.load(Ordering::SeqCst), 28);

      let boxed = Box::new_in(Tracked::new(999, &created, &dropped), alloc);
      assert_eq!(boxed.id, 999);
      drop(boxed);

      v.clear();
    }
    assert_eq!(
      dropped.load(Ordering::SeqCst),
      created.load(Ordering::SeqCst)
    );

    #[cfg(feature = "std")]
    {
      let mut v: Vec<Tracked, &A> = Vec::new_in(alloc);
      for id in 0..32 {
        v.push(Tracked::new(id, &created, &dropped));
      }
      let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        v.retain(|item| {
          if item.id == 17 {
            panic!("retain-predicate-boom");
          }
          item.id % 2 == 0
        });
      }));
      assert!(res.is_err());
      drop(v);
      assert_eq!(
        dropped.load(Ordering::SeqCst),
        created.load(Ordering::SeqCst),
        "every element must drop exactly once after retain panic"
      );
    }
  }

  let local_hybrid = LocalArena::<Pages4K<Hybrid>>::try_new(heap_opts(512 << 10)).unwrap();
  check_drops(&local_hybrid);

  #[cfg(target_has_atomic = "64")]
  {
    let sync_hybrid = Arena::<Pages4K<Hybrid>>::try_new(sync_heap_opts(512 << 10)).unwrap();
    check_drops(&sync_hybrid);
  }

  // Cyclic references scoped to a borrowed-slice arena lifetime (zero heap leak).
  struct CycleNode<'a> {
    id: u32,
    next: Cell<Option<&'a CycleNode<'a>>>,
  }

  let mut raw = vec![MaybeUninit::<u8>::uninit(); 16 * 4096];
  {
    let opts = ArenaOptions::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
    let arena = LocalArena::<Pages4K<Epoch>>::try_from_slice(&mut raw, opts).unwrap();

    let a: &CycleNode<'_> = Box::leak(Box::new_in(
      CycleNode {
        id: 1,
        next: Cell::new(None),
      },
      &arena,
    ));
    let b: &CycleNode<'_> = Box::leak(Box::new_in(
      CycleNode {
        id: 2,
        next: Cell::new(Some(a)),
      },
      &arena,
    ));
    let c: &CycleNode<'_> = Box::leak(Box::new_in(
      CycleNode {
        id: 3,
        next: Cell::new(Some(b)),
      },
      &arena,
    ));
    a.next.set(Some(c));

    assert_eq!(a.id, 1);
    assert_eq!(a.next.get().unwrap().id, 3);
    assert_eq!(a.next.get().unwrap().next.get().unwrap().id, 2);
    assert_eq!(
      a.next
        .get()
        .unwrap()
        .next
        .get()
        .unwrap()
        .next
        .get()
        .unwrap()
        .id,
      1
    );
  }
  assert_eq!(raw.len(), 16 * 4096);
}

#[cfg(all(feature = "std", not(target_family = "wasm")))]
#[test]
fn independent_arenas_and_segments_constructed_concurrently_do_not_race() {
  let threads: usize = if cfg!(miri) { 2 } else { 4 };
  let rounds: usize = if cfg!(miri) { 4 } else { 16 };

  std::thread::scope(|s| {
    for tid in 0..threads {
      s.spawn(move || {
        for round in 0..rounds {
          let local = LocalArena::<Pages4K<Hybrid>>::try_new(heap_opts(256 << 10)).unwrap();
          let zst_box = Box::new_in((), &local);
          let val_box = Box::new_in((tid as u64) * 1000 + round as u64, &local);
          assert_eq!(*val_box, (tid as u64) * 1000 + round as u64);
          drop(zst_box);
          drop(val_box);

          #[cfg(target_has_atomic = "64")]
          {
            let shared = Arena::<Pages4K<Hybrid>>::try_new(sync_heap_opts(512 << 10)).unwrap();
            let mut v: Vec<u32, _> = Vec::new_in(&shared);
            v.extend_from_slice(&[tid as u32, round as u32]);
            let z = Box::new_in([(); 4], &shared);
            assert_eq!(v.as_slice(), &[tid as u32, round as u32]);
            drop(z);
            drop(v);
          }

          #[cfg(feature = "segment")]
          {
            use rarena_allocator::segment::{AnySegment, LocalSegment, SegmentOptions};
            let seg = SegmentOptions::new()
              .with_capacity(2048)
              .alloc::<LocalSegment<'static>>()
              .unwrap();
            let mut zbuf = seg.alloc_bytes(0).unwrap();
            zbuf.put_slice(&[]).unwrap();
            let mut buf = seg.alloc_bytes(16).unwrap();
            buf.put_slice(&[tid as u8, round as u8]).unwrap();
            assert_eq!(&*buf, &[tid as u8, round as u8]);
          }
        }
      });
    }
  });
}
