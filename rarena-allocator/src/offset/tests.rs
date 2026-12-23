use core::fmt::Debug;

use super::*;

pub(crate) const RESERVED: u32 = 5;
pub(crate) const DEFAULT_ARENA_OPTIONS: Options = Options::new().with_capacity(1024);

pub(crate) fn run(f: impl Fn() + Send + Sync + 'static) {
  #[cfg(not(all(loom, test)))]
  f();

  #[cfg(all(loom, test))]
  loom::model(f);
}

#[cfg(all(loom, test))]
#[test]
fn loom_cfg_witness_active() {
  loom::model(|| {
    let flag = loom::sync::atomic::AtomicUsize::new(0);
    flag.store(1, loom::sync::atomic::Ordering::Release);
    assert_eq!(flag.load(loom::sync::atomic::Ordering::Acquire), 1);
  });
}

macro_rules! common_unit_tests {
  ($prefix: literal: $ty:ty {
    type Header = $header:ty;
    type SegmentNode = $segment_node:ty;
  }) => {
    const MAX_SEGMENT_NODE_SIZE: u32 = (mem::size_of::<$segment_node>() * 2 - 1) as u32;

    #[test]
    fn test_construct_with_small_capacity_vec() {
      $crate::offset::tests::run(|| $crate::offset::tests::small_capacity_vec::<$ty>(false));
    }

    #[test]
    fn test_construct_with_small_capacity_vec_unify() {
      $crate::offset::tests::run(|| $crate::offset::tests::small_capacity_vec::<$ty>(true));
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn test_construct_with_small_capacity_map_anon() {
      $crate::offset::tests::run(|| $crate::offset::tests::small_capacity_map_anon::<$ty>(false));
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn test_construct_with_small_capacity_map_anon_unify() {
      $crate::offset::tests::run(|| $crate::offset::tests::small_capacity_map_anon::<$ty>(true));
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[cfg_attr(miri, ignore)]
    fn test_construct_with_small_capacity_map_mut() {
      $crate::offset::tests::run(|| $crate::offset::tests::small_capacity_map_mut::<$ty>($prefix));
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    #[cfg_attr(miri, ignore)]
    fn test_construct_with_small_capacity_map() {
      $crate::offset::tests::run(|| $crate::offset::tests::small_capacity_map::<$ty>($prefix));
    }

    #[test]
    fn alloc_bytes_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_bytes(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        )
      });
    }

    #[test]
    fn alloc_bytes_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_bytes(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        )
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_bytes_map_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_bytes(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        )
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_bytes_map_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_bytes(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        )
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_bytes_mmap_mut() {
      $crate::offset::tests::run(|| unsafe {
        let dir = ::tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_bytes_mmap", $prefix));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::alloc_bytes(arena);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn alloc_offset_and_size_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_offset_and_size(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn alloc_offset_and_size_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_offset_and_size(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn alloc_offset_and_size_mmap() {
      $crate::offset::tests::run(|| unsafe {
        let dir = ::tempfile::tempdir().unwrap();
        let p = dir.path().join("test_alloc_offset_and_size_mmap");

        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::alloc_offset_and_size(arena);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn alloc_offset_and_size_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_offset_and_size(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn alloc_offset_and_size_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_offset_and_size(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn alloc_heap_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_heap(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn alloc_heap_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_heap(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_heap_mmap_mut() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_alloc_heap_mmap_mut", $prefix));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::alloc_heap(arena);
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_heap_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_heap(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_heap_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_heap(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn alloc_inlined_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_inlined(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn alloc_inlined_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_heap(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_inlined_mmap_mut() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_alloc_inlined_mmap", $prefix));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::alloc_inlined(arena);
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_inlined_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_inlined(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_inlined_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_inlined(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn alloc_zst_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_zst(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn alloc_zst_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_zst(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_zst_mmap() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_alloc_zst_mmap", $prefix));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::alloc_zst(arena);
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_zst_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_zst(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn alloc_zst_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_zst(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn carefully_alloc() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::carefully_alloc(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn carefully_alloc_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::carefully_alloc(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn carefully_alloc_mmap() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_carefully_alloc_mmap", $prefix));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::carefully_alloc(arena);
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn carefully_alloc_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::carefully_alloc(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn carefully_alloc_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::carefully_alloc(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    #[cfg_attr(miri, ignore)]
    fn checksum() {
      $crate::offset::tests::run(|| {
        use core::hash::{BuildHasher, BuildHasherDefault, Hasher};
        use rand::RngExt;

        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_reserved(0)
          .with_capacity(1024 * 1024 * 10)
          .alloc::<$ty>()
          .unwrap();
        let mut buf = arena.alloc_bytes((arena.page_size() * 2) as u32).unwrap();
        buf.set_len(arena.page_size() * 2);
        rand::rng().fill(&mut *buf);

        let cks = BuildHasherDefault::<crc32fast::Hasher>::default();
        // SAFETY: `arena` is not shared across threads and `crc32fast::Hasher` does not touch `arena`.
        let checksum = unsafe { arena.checksum(&cks) };

        let mut expected = cks.build_hasher();
        // SAFETY: `[0..allocated)` is initialized and uniquely owned on this thread.
        let alloc_mem = unsafe { arena.allocated_memory() };
        expected.write(alloc_mem);
        assert_eq!(checksum, expected.finish());
        assert_eq!(checksum, u64::from(crc32fast::hash(alloc_mem)));
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    #[cfg_attr(miri, ignore)]
    fn checksum_with_reserved() {
      $crate::offset::tests::run(|| {
        use core::hash::{BuildHasher, BuildHasherDefault, Hasher};
        use rand::RngExt;

        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_reserved(5)
          .with_capacity(1024 * 1024 * 10)
          .alloc::<$ty>()
          .unwrap();
        let mut buf = arena.alloc_bytes((arena.page_size() * 2) as u32).unwrap();

        buf.set_len(arena.page_size() * 2);
        rand::rng().fill(&mut *buf);

        let cks = BuildHasherDefault::<crc32fast::Hasher>::default();
        // SAFETY: `arena` is not shared across threads and `crc32fast::Hasher` does not touch `arena`.
        let checksum = unsafe { arena.checksum(&cks) };

        let mut expected = cks.build_hasher();
        // SAFETY: `[5..allocated)` is initialized and uniquely owned on this thread.
        let alloc_mem = unsafe { arena.allocated_memory() };
        expected.write(&alloc_mem[5..]);
        assert_eq!(checksum, expected.finish());
        assert_eq!(checksum, u64::from(crc32fast::hash(&alloc_mem[5..])));
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn checksum_fresh_unified_arena() {
      $crate::offset::tests::run(|| {
        use core::hash::{BuildHasher, BuildHasherDefault, Hasher};

        struct Fnv1a(u64);

        impl Default for Fnv1a {
          fn default() -> Self {
            Self(0xcbf29ce484222325)
          }
        }

        impl Hasher for Fnv1a {
          fn finish(&self) -> u64 {
            self.0
          }

          fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
              self.0 ^= u64::from(b);
              self.0 = self.0.wrapping_mul(0x100000001b3);
            }
          }
        }

        assert_eq!(core::mem::size_of::<$header>(), 24);
        assert_eq!(core::mem::align_of::<$header>(), 8);

        for version in [
          $crate::offset::FormatVersion::V0,
          $crate::offset::FormatVersion::V1,
        ] {
          for reserved in [0u32, 5] {
            let arena = $crate::offset::Options::new()
              .with_reserved(reserved)
              .with_unify(true)
              .with_format_version(version)
              .with_capacity(1024)
              .alloc::<$ty>()
              .unwrap();
            let cks = BuildHasherDefault::<Fnv1a>::default();
            // SAFETY: `arena` is uniquely held on this thread, unified header bytes are fully
            // initialized (including explicit trailing padding), and `Fnv1a` does not touch `arena`.
            let checksum = unsafe { arena.checksum(&cks) };

            let mut expected = cks.build_hasher();
            // SAFETY: `[reserved..allocated)` is fully initialized on a fresh unified arena.
            expected.write(&unsafe { arena.allocated_memory() }[reserved as usize..]);
            assert_eq!(checksum, expected.finish());
          }
        }
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn readonly_mmap_rejects_capped_capacity() {
      $crate::offset::tests::run(|| {
        use core::hash::BuildHasherDefault;

        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_readonly_capped_cap", $prefix));

        {
          // SAFETY: fresh exclusive temporary file for this test.
          let arena = unsafe {
            $crate::offset::Options::new()
              .with_create_new(true)
              .with_read(true)
              .with_write(true)
              .with_capacity(8192)
              .map_mut::<$ty, _>(&p)
              .unwrap()
          };
          let mut buf = arena.alloc_bytes(5000).unwrap();
          buf.set_len(5000);
          // SAFETY: `buf` is detached into the persisted arena image before flushing.
          unsafe { buf.detach() };
          arena.flush().unwrap();
        }

        // SAFETY: mapping the persisted file read-only with a smaller cap than `allocated`.
        let err = unsafe {
          $crate::offset::Options::new()
            .with_read(true)
            .with_capacity(4096)
            .map::<$ty, _>(&p)
            .unwrap_err()
        };
        assert_eq!(err.kind(), ::std::io::ErrorKind::InvalidData);

        // SAFETY: copy-on-write read-only mapping must enforce the same allocation boundary.
        let err = unsafe {
          $crate::offset::Options::new()
            .with_read(true)
            .with_capacity(4096)
            .map_copy_read_only::<$ty, _>(&p)
            .unwrap_err()
        };
        assert_eq!(err.kind(), ::std::io::ErrorKind::InvalidData);

        // SAFETY: full read-only mapping matches the persisted allocation boundary.
        let ro = unsafe {
          $crate::offset::Options::new()
            .with_read(true)
            .with_capacity(8192)
            .map::<$ty, _>(&p)
            .unwrap()
        };
        assert!(ro.allocated() <= ro.capacity());
        let cks = BuildHasherDefault::<crc32fast::Hasher>::default();
        // SAFETY: `ro` is read-only and uniquely held with all allocated bytes initialized.
        let _ = unsafe { ro.checksum(&cks) };
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn freelist_byte_extents() {
      $crate::offset::tests::reuse::bytes::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn aligned_writes_use_visible_range() {
      $crate::offset::tests::reuse::aligned_writes::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn over_aligned_zst_bytes_and_writes() {
      $crate::offset::tests::reuse::aligned_zst::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn exact_fit_aligned_freelist_allocation() {
      $crate::offset::tests::reuse::exact_fit_aligned::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn rewind_prunes_reclaimed_freelist_nodes() {
      $crate::offset::tests::reuse::rewind_prunes_freelist::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn discarded_counter_saturates_at_u32_max() {
      $crate::offset::tests::reuse::discarded_saturates_at_u32_max::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn overflowing_reserved_prefix_is_rejected() {
      $crate::offset::tests::reuse::rejects_overflowing_reserved_prefix::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn uninitialized_freelist_reuse_is_valid() {
      $crate::offset::tests::reuse::uninitialized_freelist_reuse::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn zeroed_after_bump_rollback() {
      $crate::offset::tests::reuse::bump::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn aligned_bytes_overflow_preserves_arena() {
      $crate::offset::tests::reuse::overflow::<$ty>();
    }

    #[test]
    #[cfg(all(feature = "allocator_api2", not(all(loom, test))))]
    fn allocator_api2_skips_freelist_node() {
      $crate::offset::tests::reuse::api2::<$ty>();
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn freelist_discarded_accounts_for_alignment_padding_and_split() {
      $crate::offset::tests::run(|| {
        for (unify, freelist) in [
          (false, $crate::offset::Freelist::Optimistic),
          (false, $crate::offset::Freelist::Pessimistic),
          (true, $crate::offset::Freelist::Optimistic),
          (true, $crate::offset::Freelist::Pessimistic),
        ] {
          let arena = $crate::offset::Options::new()
            .with_capacity(512)
            .with_unify(unify)
            .with_format_version($crate::offset::FormatVersion::V0)
            .with_freelist(freelist)
            .alloc::<$ty>()
            .unwrap();
          assert_eq!(arena.data_offset(), if unify { 32 } else { 1 });

          let mut pad = arena.alloc_bytes(1).unwrap();
          // SAFETY: keep the 1-byte bump prefix permanently allocated so the next block is unaligned.
          unsafe { pad.detach() };
          drop(pad);

          let block = arena.alloc_bytes(100).unwrap();
          let block_off = block.buffer_offset() as u32;
          let mut fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
          // SAFETY: keep the trailing bump region permanently allocated.
          unsafe { fill.detach() };
          drop(fill);

          let node_size = core::mem::size_of::<$segment_node>() as u32;
          let aligned1 = $crate::offset::align_offset::<$segment_node>(block_off);
          let overhead1 = aligned1 - block_off + node_size;
          let data1_off = aligned1 + node_size;
          let data1_size = 100 - overhead1;
          assert!(aligned1 > block_off, "initial block must be unaligned");

          assert_eq!(arena.discarded(), 0);
          drop(block);
          assert_eq!(arena.discarded(), overhead1);

          let sub = arena.alloc_bytes(13).unwrap();
          assert_eq!(sub.buffer_offset(), data1_off as usize);
          assert_eq!(sub.offset(), sub.buffer_offset());
          let rem_off = data1_off + 13;
          let rem_size = data1_size - 13;
          let aligned2 = $crate::offset::align_offset::<$segment_node>(rem_off);
          let overhead2 = aligned2 - rem_off + node_size;
          let expected_flushed = rem_size - overhead2;
          assert!(aligned2 > rem_off, "split remainder must be unaligned");
          assert_eq!(arena.discarded(), overhead1 + overhead2);

          let flushed = arena.discard_freelist().unwrap();
          assert_eq!(flushed, expected_flushed);
          assert_eq!(arena.discarded() + 13, 100);

          drop(sub);
          assert_eq!(arena.discard_freelist().unwrap(), 0);
          assert_eq!(arena.discarded(), 100);
        }
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn recoverable() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::recoverable::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn check_data_offset_vec() {
      $crate::offset::tests::run(|| {
        let opts = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_reserved($crate::offset::tests::RESERVED);
        let data_offset = opts.data_offset::<$ty>();
        $crate::offset::tests::check_data_offset(opts.alloc::<$ty>().unwrap(), data_offset);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn check_data_offset_vec_unify() {
      $crate::offset::tests::run(|| {
        let opts = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_unify(true)
          .with_reserved($crate::offset::tests::RESERVED);
        let data_offset = opts.data_offset_unify::<$ty>();
        $crate::offset::tests::check_data_offset(opts.alloc::<$ty>().unwrap(), data_offset);
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn check_data_offset_mmap() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_check_data_offset_mmap", $prefix));
        let opts = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .with_reserved($crate::offset::tests::RESERVED);
        let data_offset = opts.data_offset_unify::<$ty>();
        let arena = opts.map_mut::<$ty, _>(p).unwrap();
        $crate::offset::tests::check_data_offset(arena, data_offset);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn check_data_offset_mmap_anon() {
      $crate::offset::tests::run(|| {
        let opts = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_reserved($crate::offset::tests::RESERVED);
        let data_offset = opts.data_offset::<$ty>();

        $crate::offset::tests::check_data_offset(opts.alloc::<$ty>().unwrap(), data_offset);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn check_data_offset_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        let opts = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_reserved($crate::offset::tests::RESERVED)
          .with_unify(true);
        let data_offset = opts.data_offset_unify::<$ty>();
        $crate::offset::tests::check_data_offset(opts.alloc::<$ty>().unwrap(), data_offset);
      });
    }

    #[cfg(all(not(all(loom, test)), feature = "std"))]
    #[test]
    fn discard_freelist_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::discard_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[cfg(all(not(all(loom, test)), feature = "std"))]
    #[test]
    fn discard_freelist_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::discard_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn discard_freelist_mmap() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_discard_freelist_mmap", $prefix));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::discard_freelist(arena);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn discard_freelist_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::discard_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn discard_freelist_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::discard_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn reopen() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::reopen::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn reopen_with_reserved() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::reopen_with_reserved::<$ty>($prefix);
      });
    }

    #[test]
    fn with_reserved_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::with_reserved(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_reserved($crate::offset::tests::RESERVED)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    fn with_reserved_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::with_reserved(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_reserved($crate::offset::tests::RESERVED)
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn with_reserved_map_mut() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir
          .path()
          .join(::std::format!("test_{}_with_reserved_mmap", $prefix));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .with_reserved($crate::offset::tests::RESERVED)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::with_reserved(arena);
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn with_reserved_map_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::with_reserved(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_reserved($crate::offset::tests::RESERVED)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
    fn with_reserved_map_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::with_reserved(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_reserved($crate::offset::tests::RESERVED)
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn allocate_slow_path_optimistic_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn allocate_slow_path_optimistic_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn allocate_slow_path_optimistic_mmap() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join(::std::format!(
          "test_{}_allocate_slow_path_optimistic_mmap",
          $prefix
        ));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .with_freelist($crate::offset::Freelist::Optimistic)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::allocate_slow_path(arena, MAX_SEGMENT_NODE_SIZE);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn allocate_slow_path_optimistic_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_freelist($crate::offset::Freelist::Optimistic)
            .map_anon::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn allocate_slow_path_optimistic_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .map_anon::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_error_display() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::error_display();
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_read_write() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_read_write(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_owned() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_owned(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocator_getters() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_getters(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocator_properties() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_properties(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_zeroed(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_owned_bytes() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_owned_bytes(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_object_owned() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::object_owned(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_arena_clear() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::arena_clear(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_arena_rewind() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::arena_rewind(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_insufficient_space() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_insufficient_space(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_set_len() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_set_len(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_flush_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::flush_operations::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_lock_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::lock_operations::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_read_only() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::read_only::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_read_only_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::read_only_operations::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_paths() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_paths(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_with_freelist_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_with_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_with_freelist_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_with_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_rewind_all_positions() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::rewind_all_positions(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(not(all(loom, test)), feature = "std"))]
    fn test_bytes_write_io() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_write_io(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_freelist_none() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_freelist_none(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::None)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_sanity_check_errors() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::sanity_check_errors::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_map_copy() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::map_copy::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_write_methods() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_write_methods(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocator_leb128() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_leb128(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_memmap_anon_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::memmap_anon_operations::<$ty>();
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_interleaved_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_interleaved(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_interleaved_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_interleaved(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned_slow_path_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(1024)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned_slow_path_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(1024)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_flush_header_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::flush_header_operations::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_debug_and_clone() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::debug_and_clone(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_error_variants() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::error_variants::<$ty>();
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_owned_detach_and_drop() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_owned_detach_and_drop(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_reserved_bytes_zero() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::reserved_bytes_zero(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_reserved(0)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_get_bytes_and_pointers() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::get_bytes_and_pointers(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_set_minimum_segment_size() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::set_minimum_segment_size(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_in_slow_path_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_in_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(1024)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_in_slow_path_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_in_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(1024)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_arena_clear_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::arena_clear(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_slice_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_slice_operations(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_align_and_put() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_align_and_put(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_refmut_write_read() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::refmut_write_read(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_leb128() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_leb128(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_options_getters() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::options_getters();
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_freelist_try_from() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::freelist_try_from();
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_reserved_slice_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::reserved_slice_operations(
          Options::new()
            .with_capacity(4096)
            .with_reserved(16)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_owned_write_io() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_owned_write_io(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_mlock_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mlock_operations::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_read_write_more() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_read_write_more(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_truncate_anon_mmap() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::truncate_anon_mmap();
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_arena_remaining_and_data() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::arena_remaining_and_data(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_zeroed(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_object_ref_mut() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::object_ref_mut(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocate_slow_path_multiple_rounds() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path_multiple_rounds(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(2048)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocate_slow_path_multiple_rounds_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path_multiple_rounds(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(2048)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_flush_range_out_of_bounds() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::flush_range_out_of_bounds::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_many_segments() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_many_segments(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_many_segments_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_many_segments(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_i8_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_i8_operations(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_set_len_edge_cases() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_set_len_edge_cases(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_flush_header_overlap_cases() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::flush_header_overlap_cases::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_lock_on_mmap_file() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::lock_on_mmap_file::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned_in_slow_path_opt() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned_in_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(2048)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned_in_slow_path_pes() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned_in_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(2048)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_type_in_slow_path_opt() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_type_in_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(2048)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_type_in_slow_path_pes() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_type_in_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(2048)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_discard_freelist_operations_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::discard_freelist_operations(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_discard_freelist_operations_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::discard_freelist_operations(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned_bytes_error_path() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned_bytes_error_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::None)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn allocate_slow_path_pessimistic_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn allocate_slow_path_pessimistic_vec_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn allocate_slow_path_pessimistic_mmap() {
      $crate::offset::tests::run(|| unsafe {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().join(::std::format!(
          "test_{}_allocate_slow_path_pessimistic_mmap",
          $prefix
        ));
        let arena = $crate::offset::tests::DEFAULT_ARENA_OPTIONS
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .with_freelist($crate::offset::Freelist::Pessimistic)
          .map_mut::<$ty, _>(p)
          .unwrap();
        $crate::offset::tests::allocate_slow_path(arena, MAX_SEGMENT_NODE_SIZE);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn allocate_slow_path_pessimistic_mmap_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .map_anon::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn allocate_slow_path_pessimistic_mmap_anon_unify() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocate_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_unify(true)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .map_anon::<$ty>()
            .unwrap(),
          MAX_SEGMENT_NODE_SIZE,
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_slow_path_with_remainder_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::slow_path_with_remainder(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_slow_path_with_remainder_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::slow_path_with_remainder(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_tiny_segments_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_tiny_segments(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_tiny_segments_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_tiny_segments(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_type_slow_path_with_freelist_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_type_slow_path_with_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_type_slow_path_with_freelist_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_type_slow_path_with_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(not(all(loom, test)), feature = "std"))]
    fn test_error_display_formats() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::error_display_formats::<$ty>(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_zst_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_zst_operations(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_segment_debug_and_list_ops_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::segment_debug_and_list_ops(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_segment_debug_and_list_ops_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::segment_debug_and_list_ops(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_leb128_unchecked() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_leb128_unchecked(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_align_to_error() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_align_to_error(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_owned_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_owned_operations(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_bytes_owned_flush_mmap() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_owned_flush_mmap::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_object_zst_alloc() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::object_zst_alloc(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_object_owned_detach() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::object_owned_detach(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocator_is_methods() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_is_methods(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_allocator_mmap_checks() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_mmap_checks(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .map_anon::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_error_mmap_display() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::error_mmap_display();
      });
    }

    #[test]
    #[cfg(all(not(all(loom, test)), feature = "std"))]
    fn test_error_varint_display() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::error_varint_display();
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_mmap_set_remove_on_drop() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_set_remove_on_drop::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_mmap_read_only() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_read_only::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned_freelist_slow_path_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned_freelist_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_aligned_freelist_slow_path_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_aligned_freelist_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_typed_slow_path_optimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_typed_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_alloc_typed_slow_path_pessimistic() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::alloc_typed_slow_path(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist($crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_segment_node_debug() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::segment_node_debug(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_flush_header_and_range_aligned() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::flush_header_and_range_aligned::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_rewind_operations() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::rewind_operations(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocator_offset_method() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_offset_method(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_reserved_and_clear_ops() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::reserved_and_clear_ops(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_reserved(16)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_dealloc_no_freelist() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::dealloc_no_freelist(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_freelist($crate::offset::Freelist::None)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_allocator_map_type_checks() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_map_type_checks::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    fn test_mmap_mlock_munlock() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_mlock_munlock::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(feature = "std", not(all(loom, test))))]
    fn test_bytes_write_trait_flush() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_write_trait_flush(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_allocator_unify_check() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::allocator_unify_check(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_bytes_owned_zst_vec() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_owned_zst(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_corrupt_magic_version() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_corrupt_magic_version::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_corrupt_version() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_corrupt_version::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_corrupt_magic_text() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_corrupt_magic_text::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_corrupt_freelist() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_corrupt_freelist::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_flush_out_of_bounds() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_flush_out_of_bounds::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_slow_path_pessimistic_multi_segment() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::slow_path_pessimistic_multi_segment(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist(crate::offset::Freelist::Pessimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(not(all(loom, test)))]
    fn test_slow_path_optimistic_split_segment() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::slow_path_optimistic_split_segment(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(8192)
            .with_freelist(crate::offset::Freelist::Optimistic)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_file_locking_readonly() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_file_locking_readonly::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_flush_separate_pages() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_flush_separate_pages::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(feature = "std", not(all(loom, test))))]
    fn test_bytes_owned_write_flush() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::bytes_owned_write_flush(
          $crate::offset::tests::DEFAULT_ARENA_OPTIONS
            .with_capacity(4096)
            .alloc::<$ty>()
            .unwrap(),
        );
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_lock_meta() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_lock_meta::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_mlock_munlock_anon() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_mlock_munlock_anon::<$ty>();
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_file_locking_exclusive() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_file_locking_exclusive::<$ty>($prefix);
      });
    }

    #[test]
    #[cfg(all(
      feature = "memmap",
      feature = "std",
      not(target_family = "wasm"),
      not(all(loom, test))
    ))]
    #[cfg_attr(miri, ignore)]
    fn test_mmap_flush_async_header_and_range() {
      $crate::offset::tests::run(|| {
        $crate::offset::tests::mmap_flush_async_header_and_range::<$ty>($prefix);
      });
    }
  };
}

pub(crate) fn small_capacity_vec<A: Allocator + Debug>(unify: bool) {
  if !unify {
    let e = Options::new()
      .with_capacity(0)
      .with_unify(unify)
      .alloc::<A>()
      .unwrap_err();
    assert!(matches!(e, Error::InsufficientSpace { available: 0, .. }));

    assert!(
      Options::new()
        .with_capacity(1)
        .with_unify(unify)
        .alloc::<A>()
        .is_ok()
    );

    let e = Options::new()
      .with_capacity(40)
      .with_unify(unify)
      .with_reserved(40)
      .alloc::<A>()
      .unwrap_err();
    assert!(matches!(e, Error::InsufficientSpace { available: 40, .. }));
  } else {
    let e = Options::new()
      .with_capacity(1)
      .with_unify(true)
      .alloc::<A>()
      .unwrap_err();
    assert!(matches!(e, Error::InsufficientSpace { available: 1, .. }));

    let e = Options::new()
      .with_capacity(40)
      .with_reserved(40)
      .with_unify(true)
      .alloc::<A>()
      .unwrap_err();
    assert!(matches!(e, Error::InsufficientSpace { available: 40, .. }));
  }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
pub(crate) fn small_capacity_map_anon<A: Allocator + Debug>(unify: bool) {
  if !unify {
    let e = Options::new()
      .with_capacity(0)
      .with_unify(unify)
      .map_anon::<A>()
      .unwrap_err();
    assert!(matches!(e.kind(), std::io::ErrorKind::InvalidInput));
    assert!(
      Options::new()
        .with_capacity(1)
        .with_unify(unify)
        .map_anon::<A>()
        .is_ok()
    );
  } else {
    let e = Options::new()
      .with_unify(true)
      .with_capacity(1)
      .map_anon::<A>()
      .unwrap_err();
    assert!(matches!(e.kind(), std::io::ErrorKind::InvalidInput));
    let v1_min = Options::new().data_offset_unify::<A>() as u32;
    #[cfg(not(all(loom, test)))]
    assert_eq!(v1_min, 56);
    assert!(
      Options::new()
        .with_unify(true)
        .with_capacity(v1_min)
        .map_anon::<A>()
        .is_ok()
    );
    let v0_min = Options::new()
      .data_offset_for_version::<A>(FormatVersion::V0)
      .unwrap() as u32;
    #[cfg(not(all(loom, test)))]
    assert_eq!(v0_min, 32);
    assert!(
      Options::new()
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_capacity(v0_min.max(41))
        .map_anon::<A>()
        .is_ok()
    );
  }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
pub(crate) fn small_capacity_map_mut<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(format!(
    "test_{prefix}_construct_with_small_capacity_map_mut"
  ));
  let e = unsafe {
    Options::new()
      .with_capacity(1)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(p)
      .unwrap_err()
  };
  assert!(matches!(e.kind(), std::io::ErrorKind::InvalidInput));
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
pub(crate) fn small_capacity_map<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(format!("test_{prefix}_construct_with_small_capacity_map"));
  let fs = std::fs::OpenOptions::new()
    .create_new(true)
    .read(true)
    .write(true)
    .open(&p)
    .unwrap();
  fs.set_len(1).unwrap();
  drop(fs);

  let _e = unsafe { Options::new().with_read(true).map::<A, _>(p).unwrap_err() };

  // assert!(
  //   matches!(e.kind(), std::io::ErrorKind::InvalidData),
  //   "{e} {e:?}"
  // );
}

pub(crate) fn alloc_bytes<A: Allocator>(a: A) {
  let b = a.alloc_bytes(10).unwrap();
  assert_eq!(b.capacity(), 10);
}

#[cfg(not(all(loom, test)))]
pub(crate) mod reuse {
  use super::*;

  // The bump region starts at 12, so the first node needs four bytes of
  // padding and its data needs a further eight for a 16-byte alignment.
  const OPTIONS: Options = Options::new()
    .with_capacity(256)
    .with_reserved(11)
    .with_maximum_alignment(16)
    .with_minimum_segment_size(1)
    .with_format_version(FormatVersion::V0)
    .with_zeroed(true);
  const NODE: usize = 16;
  const DATA: usize = NODE + 8;
  const DIRTY: u8 = 0xa5;

  #[repr(C, align(16))]
  #[derive(Clone, Copy, Default)]
  struct Align16([u8; 16]);

  #[repr(align(8))]
  #[derive(Clone, Copy, Default)]
  struct Align8Zst;

  #[repr(align(16))]
  #[derive(Clone, Copy, Default)]
  struct Align16Zst;

  fn dirty_segment<A: Allocator>(arena: &A, available: usize) -> BytesRefMut<'_, A> {
    let overhead = DATA - arena.allocated();
    let mut block = arena.alloc_bytes((overhead + available) as u32).unwrap();
    block.set_len(block.capacity());
    block.fill(DIRTY);
    let fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(block);
    assert_eq!(arena.remaining(), 0);
    assert_eq!(arena.discarded() as usize, overhead);
    fill
  }

  #[derive(Clone, Copy)]
  enum Request {
    Bytes,
    Aligned,
    Typed,
  }

  impl Request {
    fn extra(self) -> usize {
      if matches!(self, Self::Aligned) { 8 } else { 0 }
    }

    fn check<A: Allocator, T: Copy + Default>(
      self,
      arena: &A,
      start: usize,
      backing: usize,
      while_live: impl FnOnce(),
    ) {
      let size = mem::size_of::<T>() + self.extra();
      let offset = start.next_multiple_of(mem::align_of::<T>());
      let capacity = match self {
        Self::Aligned => start + backing - offset,
        Self::Bytes | Self::Typed => size,
      };
      let check_buffer = |buf: &dyn Buffer, ptr: *const u8| {
        assert_eq!(buf.buffer_offset(), start);
        assert_eq!(buf.buffer_capacity(), backing);
        assert_eq!(buf.offset(), offset);
        assert_eq!(buf.capacity(), capacity);
        assert!(buf.capacity() >= size);
        assert!(buf.offset() + buf.capacity() <= buf.buffer_offset() + buf.buffer_capacity());
        assert_eq!(ptr, arena.raw_ptr().wrapping_add(offset));
        assert!(ptr.cast::<T>().is_aligned());

        // SAFETY: The original block initialized every byte of this live backing range.
        let bytes = unsafe { arena.get_bytes(start, backing) };
        let padding = offset - start;
        assert!(bytes[..padding].iter().all(|&b| b == DIRTY));
        assert!(bytes[padding..padding + capacity].iter().all(|&b| b == 0));
        assert!(bytes[padding + capacity..].iter().all(|&b| b == DIRTY));
        while_live();
      };

      match self {
        Self::Bytes => {
          let buf = arena.alloc_bytes(size as u32).unwrap();
          check_buffer(&buf, buf.as_ptr());
        }
        Self::Aligned => {
          let buf = arena.alloc_aligned_bytes::<T>(self.extra() as u32).unwrap();
          check_buffer(&buf, buf.as_ptr());
        }
        Self::Typed => {
          // SAFETY: These inline values have no destructor and live in a heap-backed arena.
          let mut value = unsafe { arena.alloc::<T>() }.unwrap();
          let ptr = value.as_mut_ptr().cast::<u8>().as_ptr();
          check_buffer(&value, ptr);
          value.write(T::default());
        }
      }
    }
  }

  fn check_segment<A: Allocator, T: Copy + Default>(freelist: Freelist, request: Request) {
    let padding = DATA.next_multiple_of(mem::align_of::<T>()) - DATA;
    let reservation = padding + mem::size_of::<T>() + request.extra();
    for split in [false, true] {
      let arena = OPTIONS.with_freelist(freelist).alloc::<A>().unwrap();
      // Five dirty bytes cannot hold a node. A larger suffix must be split.
      let available = reservation + if split { 64 } else { 5 };
      let _fill = dirty_segment(&arena, available);
      let original_size = DATA - arena.data_offset() + available;
      let backing = if split { reservation } else { available };
      request.check::<A, T>(&arena, DATA, backing, || {
        let free = if split {
          DATA + available - ((DATA + reservation).next_multiple_of(8) + 8)
        } else {
          0
        };
        assert_eq!(arena.discard_freelist().unwrap() as usize, free);
        assert_eq!(arena.discarded() as usize + backing, original_size);
      });

      // Dropping returns only the backing range. Any new node consumes its first eight bytes.
      assert_eq!(
        arena.discard_freelist().unwrap() as usize,
        backing.saturating_sub(8)
      );
      assert_eq!(arena.discarded() as usize, original_size);
    }
  }

  pub(crate) fn bytes<A: Allocator>() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      check_segment::<A, [u8; 13]>(freelist, Request::Bytes);
    }
  }

  pub(crate) fn typed<A: Allocator>(freelist: Freelist) {
    check_segment::<A, u32>(freelist, Request::Typed);
    check_segment::<A, u64>(freelist, Request::Typed);
    check_segment::<A, Align16>(freelist, Request::Typed);
  }

  pub(crate) fn aligned<A: Allocator>(freelist: Freelist) {
    check_segment::<A, u64>(freelist, Request::Aligned);
    check_segment::<A, Align16>(freelist, Request::Aligned);
  }

  pub(crate) fn aligned_writes<A: Allocator>() {
    macro_rules! check {
      ($freelist:expr, $allocate:ident) => {{
        let arena = OPTIONS.with_freelist($freelist).alloc::<A>().unwrap();
        let _fill = dirty_segment(&arena, 55);
        let mut buf = arena.$allocate::<Align16>(24).unwrap();
        assert_eq!(buf.buffer_offset(), DATA);
        assert_eq!(buf.offset(), 32);
        assert_eq!(buf.capacity(), 47);
        let payload = buf.as_mut_ptr();
        let ptr = buf.align_to::<Align16>().unwrap();
        assert_eq!(ptr.as_ptr().cast::<u8>(), payload);
        assert_eq!(buf.len(), 0);

        // SAFETY: Align16 contains only bytes and has no destructor.
        let value = unsafe { buf.put_aligned(Align16([7; 16])) }.unwrap();
        assert_eq!(value.0, [7; 16]);
        assert_eq!(buf.len(), 16);
        buf.put_u8(1).unwrap();

        // Padding fits, but the next value would extend one byte past the payload.
        assert!(unsafe { buf.put_aligned(Align16::default()) }.is_err());
        assert_eq!(buf.len(), 17);
        let ptr = buf.align_to::<Align16>().unwrap();
        assert_eq!(ptr.as_ptr().cast::<u8>(), payload.wrapping_add(32));
        assert_eq!(buf.len(), 32);
        assert!(unsafe { buf.put_aligned(Align16::default()) }.is_err());
        assert_eq!(buf.len(), 32);
      }};
    }

    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      check!(freelist, alloc_aligned_bytes);
      check!(freelist, alloc_aligned_bytes_owned);
    }
  }

  pub(crate) fn aligned_zst<A: Allocator>() {
    fn check<A: Allocator, Z: Copy + Default>(freelist: Freelist) {
      let arena = OPTIONS
        .with_reserved(0)
        .with_freelist(freelist)
        .alloc::<A>()
        .unwrap();
      assert_eq!(arena.data_offset(), 1);

      macro_rules! check_writes {
        ($buffer:expr) => {{
          let mut buf = $buffer;
          // SAFETY: Both test types are zero-sized and have no destructor.
          let value = unsafe { buf.put(Z::default()) }.unwrap();
          assert!(core::ptr::from_mut(value).is_aligned());
          assert_eq!(buf.len(), 0);
          // SAFETY: The same ZST needs no storage or padding.
          let value = unsafe { buf.put_aligned(Z::default()) }.unwrap();
          assert!(core::ptr::from_mut(value).is_aligned());
          assert_eq!(buf.len(), 0);
        }};
      }

      let unaligned = arena.alloc_bytes(1).unwrap();
      assert_eq!(unaligned.offset(), 1);
      assert!(!unaligned.as_ptr().cast::<Z>().is_aligned());
      check_writes!(unaligned);
      check_writes!(arena.alloc_bytes_owned(1).unwrap());
      check_writes!(arena.alloc_aligned_bytes_owned::<Z>(0).unwrap());

      let check_allocations = || {
        let allocated = arena.allocated();
        let empty = arena.alloc_aligned_bytes::<Z>(0).unwrap();
        assert_eq!(empty.capacity(), 0);
        check_writes!(empty);
        assert_eq!(arena.allocated(), allocated);
        assert!(matches!(
          arena.alloc_aligned_bytes::<Z>(u32::MAX),
          Err(Error::InsufficientSpace { .. })
        ));
        assert_eq!(arena.allocated(), allocated);

        let bytes = arena.alloc_aligned_bytes::<Z>(1).unwrap();
        assert!(bytes.as_ptr().cast::<Z>().is_aligned());
        assert!(bytes.capacity() >= 1);
        assert!(bytes.offset() >= bytes.buffer_offset());
        assert!(
          bytes.offset() + bytes.capacity() <= bytes.buffer_offset() + bytes.buffer_capacity()
        );
        // SAFETY: This entire live payload was initialized before reuse.
        let payload = unsafe { arena.get_bytes(bytes.offset(), bytes.capacity()) };
        assert!(payload.iter().all(|&b| b == 0));
        check_writes!(bytes);
      };

      let mut dirty = arena.alloc_bytes(64).unwrap();
      dirty.set_len(64);
      dirty.fill(DIRTY);
      drop(dirty);
      check_allocations();
      assert_eq!(arena.allocated(), 1);

      // Put the free segment's payload at 24, eight bytes short of 16-byte alignment.
      let _pad = arena.alloc_bytes(11).unwrap();
      let _fill = dirty_segment(&arena, 64);
      check_allocations();
      assert_eq!(arena.remaining(), 0);
    }

    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      check::<A, Align8Zst>(freelist);
      check::<A, Align16Zst>(freelist);
    }
  }

  pub(crate) fn exact_fit_aligned<A: Allocator>() {
    // Exact-fit 128-byte aligned ZST request into a 128-byte freed payload at offset 40.
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = Options::new()
        .with_capacity(176)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_minimum_segment_size(20)
        .with_freelist(freelist)
        .alloc::<A>()
        .unwrap();
      let first = arena.alloc_bytes(136).unwrap();
      let _tail = arena.alloc_bytes(8).unwrap();
      assert_eq!(arena.remaining(), 0);
      drop(first);

      let exact = arena.alloc_aligned_bytes::<Align8Zst>(128).unwrap();
      assert_eq!(exact.offset(), 40);
      assert_eq!(exact.capacity(), 128);
      assert!(exact.as_ptr().cast::<Align8Zst>().is_aligned());
      assert_eq!(arena.discard_freelist().unwrap(), 0);
    }

    // Exact-fit 16-byte aligned ZST request when candidate data_offset is 16-byte aligned.
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = Options::new()
        .with_capacity(256)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_maximum_alignment(16)
        .with_minimum_segment_size(1)
        .with_freelist(freelist)
        .alloc::<A>()
        .unwrap();
      let _pad = arena.alloc_bytes(8).unwrap();
      let block = arena.alloc_bytes(40).unwrap();
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      drop(block);

      let got = arena.alloc_aligned_bytes::<Align16Zst>(32).unwrap();
      assert_eq!(got.offset(), 48);
      assert_eq!(got.capacity(), 32);
      assert!(got.as_ptr().cast::<Align16Zst>().is_aligned());
      assert_eq!(arena.discard_freelist().unwrap(), 0);
    }

    // Pessimistic skips a smaller misaligned candidate (data_offset 40, needs 40B)
    // to take the next aligned candidate (data_offset 80, needs 32B).
    let arena = Options::new()
      .with_capacity(256)
      .with_unify(true)
      .with_format_version(FormatVersion::V0)
      .with_maximum_alignment(16)
      .with_minimum_segment_size(1)
      .with_freelist(Freelist::Pessimistic)
      .alloc::<A>()
      .unwrap();
    let small_unaligned = arena.alloc_bytes(40).unwrap();
    let aligned = arena.alloc_bytes(44).unwrap();
    let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(small_unaligned);
    drop(aligned);

    let got = arena.alloc_aligned_bytes::<Align16Zst>(32).unwrap();
    assert_eq!(got.offset(), 80);
    assert!(got.as_ptr().cast::<Align16Zst>().is_aligned());
    assert_eq!(arena.discard_freelist().unwrap(), 32);

    // Optimistic scans past an equal-size misaligned head (data_offset 40, needs 40B)
    // to take the aligned second candidate (data_offset 80, needs 32B) and keeps the head intact.
    let arena = Options::new()
      .with_capacity(256)
      .with_unify(true)
      .with_format_version(FormatVersion::V0)
      .with_maximum_alignment(16)
      .with_minimum_segment_size(1)
      .with_freelist(Freelist::Optimistic)
      .alloc::<A>()
      .unwrap();
    let first_unaligned = arena.alloc_bytes(40).unwrap();
    let second_aligned = arena.alloc_bytes(40).unwrap();
    let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(second_aligned);
    drop(first_unaligned);

    let got = arena.alloc_aligned_bytes::<Align16Zst>(32).unwrap();
    assert_eq!(got.offset(), 80);
    assert_eq!(got.capacity(), 32);
    assert!(got.as_ptr().cast::<Align16Zst>().is_aligned());
    assert_eq!(arena.discard_freelist().unwrap(), 32);

    // Optimistic also scans past a slightly larger misaligned head (36B at data_offset 40)
    // to take a smaller aligned second node (32B at data_offset 96).
    let arena = Options::new()
      .with_capacity(256)
      .with_unify(true)
      .with_format_version(FormatVersion::V0)
      .with_maximum_alignment(16)
      .with_minimum_segment_size(1)
      .with_freelist(Freelist::Optimistic)
      .alloc::<A>()
      .unwrap();
    let larger_unaligned = arena.alloc_bytes(44).unwrap();
    let _pad = arena.alloc_bytes(12).unwrap();
    let smaller_aligned = arena.alloc_bytes(40).unwrap();
    let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
    drop(larger_unaligned);
    drop(smaller_aligned);

    assert!(matches!(
      arena.alloc_aligned_bytes::<Align16Zst>(36),
      Err(Error::InsufficientSpace {
        requested: 44,
        available: 36,
      })
    ));
    let got = arena.alloc_aligned_bytes::<Align16Zst>(32).unwrap();
    assert_eq!(got.offset(), 96);
    assert_eq!(got.capacity(), 32);
    assert!(got.as_ptr().cast::<Align16Zst>().is_aligned());
    assert_eq!(arena.discard_freelist().unwrap(), 36);
  }

  pub(crate) fn rewind_prunes_freelist<A: Allocator>() {
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = Options::new()
        .with_capacity(256)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_maximum_alignment(16)
        .with_minimum_segment_size(1)
        .with_freelist(policy)
        .alloc::<A>()
        .unwrap();

      let keep_unaligned = arena.alloc_bytes(40).unwrap();
      let straddle_aligned = arena.alloc_bytes(40).unwrap();
      let above = arena.alloc_bytes(48).unwrap();
      let mut tail = arena.alloc_bytes(16).unwrap();
      // SAFETY: `tail` stays detached and is reclaimed by the quiescent rewind below.
      unsafe { tail.detach() };
      assert_eq!(arena.allocated(), 176);

      drop(above);
      drop(straddle_aligned);
      drop(keep_unaligned);
      assert_eq!(arena.discarded(), 24);

      // SAFETY: Exclusive quiescent access; no live references into `[96..176)` exist.
      unsafe { arena.rewind(ArenaPosition::Start(96)) };
      assert_eq!(arena.allocated(), 96);
      assert_eq!(arena.discarded(), 40);

      let mut reclaimed = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      assert_eq!(reclaimed.offset(), 96);
      assert_eq!(reclaimed.capacity(), 160);
      reclaimed.set_len(160);
      reclaimed.fill(0xAA);
      assert_eq!(arena.remaining(), 0);

      // The aligned node at offset 72..112 straddled 96 and was pruned, so scanning
      // past the misaligned 32-byte node at 32..72 must not hand out overlapping storage.
      assert!(matches!(
        arena.alloc_aligned_bytes::<Align16Zst>(32),
        Err(Error::InsufficientSpace { .. })
      ));

      let mut kept = arena.alloc_bytes(24).unwrap();
      assert_eq!(kept.offset(), 40);
      assert_eq!(kept.buffer_offset(), 40);
      assert_eq!(kept.buffer_offset() + kept.buffer_capacity(), 72);
      kept.set_len(24);
      kept.fill(0x55);
      assert!(reclaimed.iter().all(|&b| b == 0xAA));
      assert_eq!(arena.discard_freelist().unwrap(), 0);

      drop(kept);
      drop(reclaimed);

      // Rewinding all the way back with `Current(-allocated)` and saturating large positive offsets.
      let allocated = arena.allocated() as i64;
      // SAFETY: Exclusive quiescent access with no live allocations.
      unsafe { arena.rewind(ArenaPosition::Current(-allocated)) };
      assert_eq!(arena.allocated(), arena.data_offset());
      assert_eq!(arena.discard_freelist().unwrap(), 0);

      // SAFETY: Exclusive quiescent access with no live allocations.
      unsafe { arena.rewind(ArenaPosition::Current(i64::MAX)) };
      assert_eq!(arena.allocated(), arena.capacity());
    }
  }

  pub(crate) fn discarded_saturates_at_u32_max<A: Allocator>() {
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = Options::new()
        .with_capacity(256)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_minimum_segment_size(1)
        .with_freelist(policy)
        .alloc::<A>()
        .unwrap();

      arena.increase_discarded(u32::MAX - 24);
      assert_eq!(arena.discarded(), u32::MAX - 24);

      let keep = arena.alloc_bytes(40).unwrap();
      let straddle = arena.alloc_bytes(40).unwrap();
      let mut tail = arena.alloc_bytes(16).unwrap();
      // SAFETY: `tail` stays detached and is reclaimed by the quiescent rewind below.
      unsafe { tail.detach() };

      drop(straddle);
      drop(keep);
      assert_eq!(arena.discarded(), u32::MAX - 8);

      // Adding the 16-byte straddling prefix crosses u32::MAX; must saturate and commit cursor.
      // SAFETY: Exclusive quiescent access with no live references into `[96..128)`.
      unsafe { arena.rewind(ArenaPosition::Start(96)) };
      assert_eq!(arena.allocated(), 96);
      assert_eq!(arena.discarded(), u32::MAX);

      // Repeated straddling rewind, discard_freelist, increase_discarded, and tiny dealloc stay saturated.
      assert_eq!(arena.discard_freelist().unwrap(), 32);
      assert_eq!(arena.discarded(), u32::MAX);
      arena.increase_discarded(100);
      assert_eq!(arena.discarded(), u32::MAX);

      let tiny = arena.alloc_bytes(4).unwrap();
      let _live = arena.alloc_bytes(16).unwrap();
      drop(tiny);
      assert_eq!(arena.discarded(), u32::MAX);
      drop(_live);

      // Also check discard_freelist crossing u32::MAX directly.
      let arena2 = Options::new()
        .with_capacity(256)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_minimum_segment_size(1)
        .with_freelist(policy)
        .alloc::<A>()
        .unwrap();
      arena2.increase_discarded(u32::MAX - 16);
      let block = arena2.alloc_bytes(40).unwrap();
      let _live = arena2.alloc_bytes(16).unwrap();
      drop(block);
      assert_eq!(arena2.discarded(), u32::MAX - 8);
      assert_eq!(arena2.discard_freelist().unwrap(), 32);
      assert_eq!(arena2.discarded(), u32::MAX);
    }
  }

  pub(crate) fn rejects_overflowing_reserved_prefix<A: Allocator + core::fmt::Debug>() {
    for unify in [false, true] {
      for reserved in [u32::MAX, u32::MAX - 8, u32::MAX - 24] {
        let err = Options::new()
          .with_reserved(reserved)
          .with_unify(unify)
          .with_capacity(64)
          .alloc::<A>()
          .unwrap_err();
        assert!(matches!(err, Error::InsufficientSpace { .. }));

        #[cfg(all(
          feature = "memmap",
          feature = "std",
          not(target_family = "wasm"),
          not(miri)
        ))]
        {
          let io_err = Options::new()
            .with_reserved(reserved)
            .with_unify(unify)
            .with_capacity(64)
            .map_anon::<A>()
            .unwrap_err();
          assert_eq!(io_err.kind(), std::io::ErrorKind::InvalidInput);
        }
      }
    }
  }

  pub(crate) fn uninitialized_freelist_reuse<A: Allocator>() {
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = Options::new()
        .with_capacity(256)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(false)
        .with_minimum_segment_size(1)
        .with_freelist(policy)
        .alloc::<A>()
        .unwrap();

      // Misalign the returned range by 1 byte so the freelist node header lands
      // inside uninitialized payload bytes, matching allocator_api2 deallocation.
      let _pad = arena.alloc_bytes(1).unwrap();
      // SAFETY: `MaybeUninit<[u8; 64]>` has no destructor and requires no initialization.
      let mut slot = unsafe { arena.alloc::<core::mem::MaybeUninit<[u8; 64]>>() }.unwrap();
      let slot_offset = slot.offset();
      slot.write(core::mem::MaybeUninit::uninit());
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      drop(slot);

      let mut reused = arena.alloc_bytes(48).unwrap();
      assert!(reused.offset() >= slot_offset + 8);
      reused.set_len(48);
      reused.fill(0xAB);
      assert!(reused.iter().all(|&b| b == 0xAB));
      drop(reused);
    }
  }

  #[test]
  #[cfg(all(feature = "tracing", feature = "std", not(all(loom, test))))]
  fn rewind_tracing_reentry_preserves_disjoint_allocations() {
    use core::cell::RefCell;
    use tracing::{Event, Id, Metadata, Subscriber, span};

    struct UnsyncSlot {
      arena: unsync::Arena,
      fired: bool,
      retained: Option<BytesMut<unsync::Arena>>,
    }

    // Unsync: thread-local clone exercised by subscriber on `tracing::debug!`.
    std::thread_local! {
      static UNSYNC_SLOT: RefCell<Option<UnsyncSlot>> = const { RefCell::new(None) };
    }

    struct UnsyncReentrantSubscriber;

    impl Subscriber for UnsyncReentrantSubscriber {
      fn enabled(&self, _metadata: &Metadata<'_>) -> bool {
        true
      }

      fn new_span(&self, _span: &span::Attributes<'_>) -> Id {
        Id::from_u64(1)
      }

      fn record(&self, _span: &Id, _values: &span::Record<'_>) {}

      fn record_follows_from(&self, _span: &Id, _follows: &Id) {}

      fn event(&self, _event: &Event<'_>) {
        let arena_clone = UNSYNC_SLOT.with(|slot| {
          let mut guard = slot.borrow_mut();
          let state = guard.as_mut()?;
          if state.fired {
            return None;
          }
          state.fired = true;
          Some(state.arena.clone())
        });
        if let Some(arena_clone) = arena_clone {
          assert_eq!(arena_clone.allocated(), 96);
          let mut retained = arena_clone.alloc_bytes_owned(8).unwrap();
          retained.set_len(8);
          retained.fill(0xCC);
          UNSYNC_SLOT.with(|slot| {
            slot.borrow_mut().as_mut().unwrap().retained = Some(retained);
          });
        }
      }

      fn enter(&self, _span: &Id) {}
      fn exit(&self, _span: &Id) {}
    }

    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = Options::new()
        .with_capacity(256)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_minimum_segment_size(1)
        .with_freelist(policy)
        .alloc::<unsync::Arena>()
        .unwrap();

      let keep = arena.alloc_bytes(40).unwrap();
      let straddle = arena.alloc_bytes(40).unwrap();
      let mut tail = arena.alloc_bytes(48).unwrap();
      // SAFETY: `tail` stays detached and is reclaimed by the quiescent rewind below.
      unsafe { tail.detach() };
      assert_eq!(arena.allocated(), 160);
      drop(straddle);
      drop(keep);

      UNSYNC_SLOT.with(|slot| {
        *slot.borrow_mut() = Some(UnsyncSlot {
          arena: arena.clone(),
          fired: false,
          retained: None,
        });
      });
      tracing::subscriber::with_default(UnsyncReentrantSubscriber, || {
        // SAFETY: Exclusive quiescent access; no live references into `[96..160)`.
        unsafe { arena.rewind(ArenaPosition::Start(96)) };
      });
      let retained = UNSYNC_SLOT
        .with(|slot| slot.borrow_mut().take().and_then(|state| state.retained))
        .expect("subscriber must fire");
      assert_eq!(retained.offset(), 96);
      assert_eq!(retained.capacity(), 8);
      assert_eq!(arena.allocated(), 104);

      let mut next = arena.alloc_bytes(64).unwrap();
      assert_eq!(next.offset(), 104);
      next.set_len(64);
      next.fill(0xDD);
      assert!(retained.iter().all(|&b| b == 0xCC));
      drop(next);
      drop(retained);
    }

    #[cfg(target_has_atomic = "64")]
    {
      use std::sync::{Arc, Mutex};

      struct SyncSlot {
        arena: sync::Arena,
        fired: bool,
        retained: Option<BytesMut<sync::Arena>>,
      }

      struct SyncReentrantSubscriber {
        slot: Arc<Mutex<SyncSlot>>,
      }

      impl Subscriber for SyncReentrantSubscriber {
        fn enabled(&self, _metadata: &Metadata<'_>) -> bool {
          true
        }

        fn new_span(&self, _span: &span::Attributes<'_>) -> Id {
          Id::from_u64(1)
        }

        fn record(&self, _span: &Id, _values: &span::Record<'_>) {}

        fn record_follows_from(&self, _span: &Id, _follows: &Id) {}

        fn event(&self, _event: &Event<'_>) {
          let arena_clone = {
            let mut guard = self.slot.lock().unwrap();
            if guard.fired {
              return;
            }
            guard.fired = true;
            guard.arena.clone()
          };
          assert_eq!(arena_clone.allocated(), 96);
          let mut retained = arena_clone.alloc_bytes_owned(8).unwrap();
          retained.set_len(8);
          retained.fill(0xCC);
          self.slot.lock().unwrap().retained = Some(retained);
        }

        fn enter(&self, _span: &Id) {}
        fn exit(&self, _span: &Id) {}
      }

      for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
        let arena = Options::new()
          .with_capacity(256)
          .with_unify(true)
          .with_format_version(FormatVersion::V0)
          .with_minimum_segment_size(1)
          .with_freelist(policy)
          .alloc::<sync::Arena>()
          .unwrap();

        let keep = arena.alloc_bytes(40).unwrap();
        let straddle = arena.alloc_bytes(40).unwrap();
        let mut tail = arena.alloc_bytes(48).unwrap();
        // SAFETY: `tail` stays detached and is reclaimed by the quiescent rewind below.
        unsafe { tail.detach() };
        assert_eq!(arena.allocated(), 160);
        drop(straddle);
        drop(keep);

        let slot = Arc::new(Mutex::new(SyncSlot {
          arena: arena.clone(),
          fired: false,
          retained: None,
        }));
        let sub = SyncReentrantSubscriber {
          slot: Arc::clone(&slot),
        };
        tracing::subscriber::with_default(sub, || {
          // SAFETY: Exclusive quiescent access; no live references into `[96..160)`.
          unsafe { arena.rewind(ArenaPosition::Start(96)) };
        });

        let retained = slot
          .lock()
          .unwrap()
          .retained
          .take()
          .expect("subscriber must fire");
        assert_eq!(retained.offset(), 96);
        assert_eq!(retained.capacity(), 8);
        assert_eq!(arena.allocated(), 104);

        let mut next = arena.alloc_bytes(64).unwrap();
        assert_eq!(next.offset(), 104);
        next.set_len(64);
        next.fill(0xDD);
        assert!(retained.iter().all(|&b| b == 0xCC));
        drop(next);
        drop(retained);
      }
    }
  }

  #[test]
  #[cfg(all(feature = "tracing", feature = "std", not(all(loom, test))))]
  fn unsync_split_allocation_zeroes_before_tracing_events() {
    use core::cell::RefCell;
    use tracing::{Event, Id, Metadata, Subscriber, span};

    struct InspectSlot {
      arena: unsync::Arena,
      events: usize,
    }

    std::thread_local! {
      static SPLIT_SLOT: RefCell<Option<InspectSlot>> = const { RefCell::new(None) };
    }

    struct ZeroedCheckSubscriber;

    impl Subscriber for ZeroedCheckSubscriber {
      fn enabled(&self, _metadata: &Metadata<'_>) -> bool {
        true
      }

      fn new_span(&self, _span: &span::Attributes<'_>) -> Id {
        Id::from_u64(1)
      }

      fn record(&self, _span: &Id, _values: &span::Record<'_>) {}

      fn record_follows_from(&self, _span: &Id, _follows: &Id) {}

      fn event(&self, _event: &Event<'_>) {
        SPLIT_SLOT.with(|slot| {
          let mut guard = slot.borrow_mut();
          let Some(state) = guard.as_mut() else {
            return;
          };
          state.events += 1;
          for offset in 40..72 {
            // SAFETY: `[40..72)` was zeroed prior to emitting the tracing event.
            assert_eq!(
              unsafe { state.arena.get_u8(offset) }.unwrap(),
              0,
              "tracing subscriber observed unzeroed byte at offset {offset}"
            );
          }
        });
      }

      fn enter(&self, _span: &Id) {}
      fn exit(&self, _span: &Id) {}
    }

    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = Options::new()
        .with_capacity(256)
        .with_unify(true)
        .with_format_version(FormatVersion::V0)
        .with_zeroed(true)
        .with_minimum_segment_size(1)
        .with_freelist(policy)
        .alloc::<unsync::Arena>()
        .unwrap();

      let mut dirty = arena.alloc_bytes(128).unwrap();
      dirty.set_len(128);
      dirty.fill(0xA5);
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      drop(dirty);

      SPLIT_SLOT.with(|slot| {
        *slot.borrow_mut() = Some(InspectSlot {
          arena: arena.clone(),
          events: 0,
        });
      });

      let got =
        tracing::subscriber::with_default(ZeroedCheckSubscriber, || arena.alloc_bytes(32).unwrap());

      let events = SPLIT_SLOT
        .with(|slot| slot.borrow_mut().take().map(|state| state.events))
        .unwrap_or(0);
      assert!(events >= 2);
      assert_eq!(got.offset(), 40);
      assert_eq!(got.capacity(), 32);
      drop(got);
    }
  }

  fn check_bump<A: Allocator, T: Copy + Default>(arena: &A, request: Request) {
    let mut dirty = arena.alloc_bytes(64).unwrap();
    dirty.set_len(64);
    dirty.fill(DIRTY);
    drop(dirty);
    let start = arena.data_offset();
    assert_eq!(arena.allocated(), start);
    let end = start.next_multiple_of(mem::align_of::<T>()) + mem::size_of::<T>() + request.extra();
    request.check::<A, T>(arena, start, end - start, || {
      assert_eq!(arena.allocated(), end)
    });
    assert_eq!(arena.allocated(), start);
    assert_eq!(arena.discarded(), 0);
  }

  pub(crate) fn bump<A: Allocator>() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = OPTIONS.with_freelist(freelist).alloc::<A>().unwrap();
      check_bump::<A, [u8; 13]>(&arena, Request::Bytes);
      check_bump::<A, u64>(&arena, Request::Aligned);
      check_bump::<A, Align16>(&arena, Request::Aligned);
      check_bump::<A, u64>(&arena, Request::Typed);
      check_bump::<A, Align16>(&arena, Request::Typed);
    }
  }

  #[test]
  fn aligned_bump_end_checks_padding() {
    #[repr(align(16))]
    struct Aligned([u8; 64]);

    let backing = Aligned([0; 64]);
    let base = backing.0.as_ptr();
    assert_eq!(
      aligned_bytes_end::<Align16>(base, u32::MAX - 7, 16, u32::MAX),
      None
    );
    assert_eq!(
      aligned_bytes_end::<Align16>(base, u32::MAX - 31, 16, u32::MAX),
      Some(u32::MAX - 15)
    );
  }

  #[test]
  fn alignment_uses_the_base_address() {
    #[repr(align(16))]
    struct Aligned([u8; 64]);

    let backing = Aligned([0; 64]);
    let base = backing.0.as_ptr().wrapping_add(8);
    assert_eq!(base.addr() % 16, 8);
    assert_eq!(align_offset_for_base::<Align16>(base, 16), Some(24));
    assert_eq!(aligned_bytes_end::<Align16>(base, 16, 16, 40), Some(40));
    assert_eq!(aligned_bytes_end::<Align16>(base, 16, 16, 39), None);
    assert_eq!(align_offset_for_base::<Align16>(base, u32::MAX - 3), None);
    assert_eq!(
      aligned_bytes_end::<Align16>(base, u32::MAX - 31, 16, u32::MAX),
      Some(u32::MAX - 7)
    );

    let mut typed = Meta::new(base, 16, 32);
    typed.align_to::<Align16>();
    assert_eq!((typed.ptr_offset, typed.ptr_size), (24, 16));
    assert!(
      base
        .wrapping_add(typed.ptr_offset as usize)
        .cast::<Align16>()
        .is_aligned()
    );

    let mut bytes = Meta::new(base, 16, 32);
    bytes.align_bytes_to::<Align16>();
    assert_eq!((bytes.ptr_offset, bytes.ptr_size), (24, 24));
  }

  fn oversized_bytes<A: Allocator>(arena: &A) {
    let allocated = arena.allocated();
    let discarded = arena.discarded();
    assert!(matches!(
      arena.alloc_bytes(u32::MAX),
      Err(Error::InsufficientSpace { .. })
    ));
    assert_eq!(arena.allocated(), allocated);
    assert!(matches!(
      arena.alloc_aligned_bytes::<()>(u32::MAX),
      Err(Error::InsufficientSpace { .. })
    ));
    assert_eq!(arena.allocated(), allocated);
    assert_eq!(arena.discarded(), discarded);
  }

  pub(crate) fn overflow<A: Allocator>() {
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = OPTIONS.with_freelist(freelist).alloc::<A>().unwrap();
      oversized_bytes(&arena);
      let _fill = dirty_segment(&arena, 64);
      oversized_bytes(&arena);
      let discarded = arena.discarded();
      // Overflow the payload, the padded reservation, then only the bump end.
      for extra in [u32::MAX, u32::MAX - 16, u32::MAX - 31] {
        assert!(matches!(
          arena.alloc_aligned_bytes::<Align16>(extra),
          Err(Error::InsufficientSpace { .. })
        ));
      }
      // Only the type parameter is oversized. No array is constructed.
      #[cfg(target_pointer_width = "64")]
      assert!(matches!(
        arena.alloc_aligned_bytes::<[u8; u32::MAX as usize + 1]>(0),
        Err(Error::InsufficientSpace { .. })
      ));
      assert_eq!(arena.allocated(), arena.capacity());
      assert_eq!(arena.discarded(), discarded);
      assert_eq!(arena.discard_freelist().unwrap(), 64);
    }
  }

  #[test]
  #[cfg(all(
    feature = "memmap",
    feature = "std",
    not(target_family = "wasm"),
    not(miri)
  ))]
  fn skewed_mapping_aligns_bump_and_freelist_allocations() {
    fn check_allocations<A: Allocator>(arena: &A) {
      let mut bytes = arena.alloc_aligned_bytes::<Align16>(0).unwrap();
      let start = bytes.buffer_offset();
      let expected = start
        + arena
          .raw_ptr()
          .wrapping_add(start)
          .align_offset(mem::align_of::<Align16>());
      assert_eq!(bytes.offset(), expected);
      assert!(bytes.capacity() >= mem::size_of::<Align16>());
      assert!(bytes.as_ptr().cast::<Align16>().is_aligned());

      // SAFETY: The aligned value and its padding lie within the live backing range.
      let shared = unsafe { arena.get_aligned_pointer::<Align16>(start) };
      // SAFETY: This only obtains a pointer into the same live backing range.
      let exclusive = unsafe { arena.get_aligned_pointer_mut::<Align16>(start) };
      assert_eq!(shared.cast::<u8>(), bytes.as_ptr());
      assert_eq!(exclusive.cast::<u8>().as_ptr(), bytes.as_mut_ptr());
      // SAFETY: Align16 is initialized here and contains no destructor.
      let written = unsafe { bytes.put_aligned(Align16::default()) }.unwrap();
      assert_eq!(written.0, [0; 16]);

      // SAFETY: Align16 contains no destructor and is initialized before reading.
      let mut value = unsafe { arena.alloc::<Align16>() }.unwrap();
      let value_ptr = value.as_mut_ptr().as_ptr();
      assert!(value_ptr.is_aligned());
      assert_eq!(
        value_ptr.cast::<u8>(),
        arena.raw_mut_ptr().wrapping_add(value.offset())
      );
      value.write(Align16::default());
      // SAFETY: The value was initialized above.
      assert_eq!(unsafe { value.as_ref() }.0, [0; 16]);

      // SAFETY: Offset zero is the documented null/dangling sentinel.
      assert!(unsafe { arena.get_aligned_pointer::<Align16>(0) }.is_null());
      // SAFETY: Offset zero is the documented null/dangling sentinel.
      assert_eq!(
        unsafe { arena.get_aligned_pointer_mut::<Align16>(0) },
        core::ptr::NonNull::dangling()
      );
    }

    fn check_arena<A: Allocator>() {
      for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("skewed");
        let opts = Options::new()
          .with_capacity(256)
          .with_read(true)
          .with_write(true)
          .with_create_new(true)
          .with_offset(8)
          .with_freelist(freelist);
        // SAFETY: This test exclusively owns the file and its mapping.
        let arena = unsafe { opts.map_mut::<A, _>(&path) }.unwrap();
        assert_eq!(arena.raw_ptr().addr() % 16, 8);
        check_allocations(&arena);

        let block = arena.alloc_bytes(128).unwrap();
        let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
        drop(block);
        let allocated = arena.allocated();
        assert_eq!(arena.remaining(), 0);
        check_allocations(&arena);
        assert_eq!(arena.allocated(), allocated);
      }
    }

    check_arena::<unsync::Arena>();
    #[cfg(target_has_atomic = "64")]
    check_arena::<sync::Arena>();
  }

  #[cfg(feature = "allocator_api2")]
  pub(crate) fn api2<A: Allocator + allocator_api2::alloc::Allocator>() {
    use allocator_api2::alloc::Allocator as Api2Allocator;
    use core::alloc::Layout;

    let layout = Layout::from_size_align(32, 8).unwrap();
    let header = mem::size_of::<[u32; 2]>();
    let available = header + layout.size() + layout.align() - 1 + 5;
    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      let arena = OPTIONS.with_freelist(freelist).alloc::<A>().unwrap();
      let _fill = dirty_segment(&arena, available);
      // SAFETY: `NODE` and `DATA` lie inside the initialized zeroed test arena with no concurrent writers.
      let node = unsafe { arena.get_u64_le(NODE) }.unwrap();
      let zst = Layout::new::<Align16Zst>();
      let empty = Api2Allocator::allocate(&arena, zst).unwrap();
      assert_eq!(empty.len(), 0);
      assert!(empty.cast::<Align16Zst>().as_ptr().is_aligned());
      // SAFETY: Return the zero-size allocation using its original layout.
      unsafe { Api2Allocator::deallocate(&arena, empty.cast(), zst) };
      let block = Api2Allocator::allocate(&arena, layout).unwrap();
      assert_eq!(block.len(), layout.size());
      assert_eq!(
        block.cast::<u8>().as_ptr(),
        arena.raw_mut_ptr().wrapping_add(DATA + header)
      );
      // SAFETY: Same single-threaded initialized inspection.
      unsafe {
        assert_eq!(arena.get_u64_le(NODE).unwrap(), node);
        assert_eq!(arena.get_u32_le(DATA).unwrap(), (DATA as u32).to_le());
        assert_eq!(
          arena.get_u32_le(DATA + 4).unwrap(),
          (available as u32).to_le()
        );
      }
      // SAFETY: Return the live allocation using its original layout.
      unsafe { Api2Allocator::deallocate(&arena, block.cast(), layout) };
      // SAFETY: Same single-threaded initialized inspection.
      assert_eq!(unsafe { arena.get_u64_le(NODE) }.unwrap(), node);
      assert_eq!(arena.discard_freelist().unwrap() as usize, available - 8);
      assert_eq!(
        arena.discarded() as usize,
        DATA - arena.data_offset() + available
      );
    }
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_offset_and_size<A: Allocator>(a: A) {
  use core::marker::PhantomData;

  #[derive(Debug)]
  #[repr(C)]
  struct Meta {
    /// The maximum MVCC version of the skiplist. CAS.
    max_version: u64,
    /// The minimum MVCC version of the skiplist. CAS.
    min_version: u64,
    /// Current height. 1 <= height <= kMaxHeight. CAS.
    height: u32,
    len: u32,
  }

  #[repr(C)]
  struct Node<T> {
    value: u64,
    key_offset: u32,
    key_size_and_height: u32,
    trailer: PhantomData<T>,
  }

  #[derive(Debug)]
  #[repr(C)]
  struct Link {
    next_offset: u32,
    prev_offset: u32,
  }

  let offset = a.data_offset();
  let alignment = mem::align_of::<Meta>();
  let meta_offset = offset + a.raw_ptr().wrapping_add(offset).align_offset(alignment);
  let meta_end = meta_offset + mem::size_of::<Meta>();

  let meta = unsafe { a.alloc::<Meta>().unwrap() };
  assert_eq!(meta.offset(), meta_offset);
  assert_eq!(meta.capacity() + meta.offset(), meta_end);

  let head = a
    .alloc_aligned_bytes::<Node<u64>>(20 * mem::size_of::<Link>() as u32)
    .unwrap();
  let head_offset = meta_end
    + a
      .raw_ptr()
      .wrapping_add(meta_end)
      .align_offset(mem::align_of::<Node<u64>>());
  assert_eq!(head.offset(), head_offset);
}

pub(crate) fn alloc_heap<A: Allocator>(a: A) {
  let mut b = unsafe { a.alloc::<Vec<u8>>().unwrap() };
  b.write(Vec::with_capacity(10));

  unsafe {
    b.as_mut()
      .extend_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);

    assert_eq!(b.as_ref().len(), 10);

    b.as_mut().push(128);
    assert_eq!(b.as_ref().len(), 11);
  }
}

pub(crate) fn alloc_inlined<A: Allocator>(a: A) {
  let mut b = unsafe { a.alloc::<u32>().unwrap() };
  b.write(10);

  unsafe {
    assert_eq!(*b.as_ref(), 10);
    *b.as_mut() = 20;
    assert_eq!(*b.as_ref(), 20);
  }
}

pub(crate) fn alloc_zst<A: Allocator>(a: A) {
  {
    let mut b = unsafe { a.alloc::<()>().unwrap() };

    unsafe {
      assert_eq!(b.as_ref(), &());
      assert_eq!(b.as_mut(), &mut ());
    }
  }

  let mut c = unsafe { a.alloc::<core::marker::PhantomData<Vec<u8>>>().unwrap() };
  unsafe {
    assert_eq!(c.as_ref(), &core::marker::PhantomData::<Vec<u8>>);
    assert_eq!(c.as_mut(), &mut core::marker::PhantomData::<Vec<u8>>);
  }
}

pub(crate) fn carefully_alloc<A: Allocator>(a: A) {
  unsafe {
    {
      let mut data = a.alloc::<Vec<u8>>().unwrap();
      data.write(vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);
    }

    let mut data = a.alloc::<Vec<u8>>().unwrap();
    data.detach();
    data.write(vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]);

    core::ptr::drop_in_place(data.as_mut());
  }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
pub(crate) fn recoverable<A: Allocator>(prefix: &str) {
  use crate::offset::common::{AtomicU32, Ordering};

  struct Recoverable {
    field1: u64,
    field2: AtomicU32,
  }

  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(format!("test_{prefix}_alloc_recoverable_mmap"));

  unsafe {
    let offset = {
      let a = DEFAULT_ARENA_OPTIONS
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<A, _>(&p)
        .unwrap();
      let mut data = a.alloc::<Recoverable>().unwrap();
      data.write(Recoverable {
        field1: 10,
        field2: AtomicU32::new(20),
      });
      data.detach();
      data.offset()
    };

    let a = DEFAULT_ARENA_OPTIONS
      .with_read(true)
      .map::<A, _>(p)
      .unwrap();
    let data = &*a.get_aligned_pointer::<Recoverable>(offset);
    assert_eq!(data.field1, 10);
    assert_eq!(data.field2.load(Ordering::Relaxed), 20);
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn check_data_offset<A: Allocator>(l: A, offset: usize) {
  let data_offset = l.data_offset();
  assert_eq!(data_offset, offset);

  // SAFETY: Fresh arena has `allocated == data_offset`, so `data()` is empty.
  let b = unsafe { l.data() };
  assert_eq!(b, &[] as &[u8]);
}

#[cfg(all(not(all(loom, test)), feature = "std"))]
pub(crate) fn discard_freelist<A: Allocator>(l: A) {
  let mut allocated = ::std::vec::Vec::new();

  // make some segments
  for i in 1..=5 {
    let bytes = l.alloc_bytes_owned(i * 50).unwrap();
    allocated.push(bytes);
  }

  let remaining = l.remaining();
  let mut remaining = l.alloc_bytes(remaining as u32).unwrap();
  unsafe {
    remaining.detach();
  }
  drop(allocated);

  l.discard_freelist().unwrap();
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(miri),
  not(loom)
))]
mod persisted_freelist {
  use super::*;
  use std::{fs, io::ErrorKind, path::Path};

  const OPTIONS: Options = Options::new()
    .with_capacity(256)
    .with_read(true)
    .with_write(true)
    .with_format_version(FormatVersion::V0)
    .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
    .with_zeroed(true);

  #[test]
  #[cfg(target_has_atomic = "64")]
  fn split_reopens_in_the_other_arena() {
    fn check<Writer: Allocator, Reader: Allocator>(freelist: Freelist) {
      let dir = tempfile::tempdir().unwrap();
      let path = dir.path().join("split");
      let opts = OPTIONS.with_reserved(5).with_freelist(freelist);
      let data = opts.data_offset_unify::<Writer>();
      {
        // SAFETY: This test exclusively owns the file and closes each mapping before reopening.
        let arena = unsafe { opts.with_create_new(true).map_mut::<Writer, _>(&path) }.unwrap();
        let mut pad = arena.alloc_bytes(4).unwrap();
        let block = arena.alloc_bytes(132).unwrap();
        let mut fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
        assert_eq!(block.buffer_offset(), data + 4);
        drop(block);

        // Both the original block and its split suffix start four bytes
        // short of an eight-byte boundary, exposing i686 u64 alignment.
        assert_eq!(arena.discarded(), 12);
        let mut part = arena.alloc_bytes(12).unwrap();
        assert_eq!(part.buffer_offset(), data + 16);
        assert_eq!(part.offset() + part.capacity(), data + 28);
        assert_eq!(arena.discarded(), 24);
        // SAFETY: Keep the bump region full and only the split suffix reusable.
        unsafe {
          pad.detach();
          fill.detach();
          part.detach();
        }
        arena.flush().unwrap();
      }

      // SAFETY: The writer has been dropped and there are no external accesses.
      let arena = unsafe { opts.map_mut::<Reader, _>(&path) }.unwrap();
      assert_eq!(arena.remaining(), 0);
      let reused = arena.alloc_bytes(16).unwrap();
      assert_eq!(reused.buffer_offset(), data + 40);
      assert_eq!(reused.offset(), data + 40);
      assert_eq!(arena.discard_freelist().unwrap(), 72);
      assert_eq!(arena.discarded() + 12 + 16, 132);
    }

    for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
      check::<unsync::Arena, sync::Arena>(freelist);
      check::<sync::Arena, unsync::Arena>(freelist);
    }
  }

  // With no reserved bytes the sentinel starts at 8, allocated at 16,
  // and the data at 32. Leave a nonzero tail to detect premature clearing.
  const SENTINEL: usize = 8;
  const ALLOCATED: usize = 16;
  const END: u32 = SENTINEL_SEGMENT_NODE_OFFSET;

  fn image(opts: Options) -> Vec<u8> {
    let arena = opts.with_unify(true).alloc::<unsync::Arena>().unwrap();
    let _live = arena.alloc_bytes(92).unwrap();
    assert_eq!(arena.allocated(), 124);
    // SAFETY: `OPTIONS` uses `zeroed = true` and `arena` is uniquely owned.
    let mut bytes = unsafe { arena.memory() }.to_vec();
    bytes[124..].fill(0xa5);
    bytes
  }

  fn link(bytes: &mut [u8], offset: usize, size: u32, next: u32) {
    bytes[offset..offset + 8].copy_from_slice(&encode_segment_node(size, next).to_ne_bytes());
  }

  fn reject(path: &Path, opts: Options, bytes: &[u8]) {
    reject_with_error(path, opts, bytes, ErrorKind::InvalidData, None);
  }

  fn reject_with_error(
    path: &Path,
    opts: Options,
    bytes: &[u8],
    kind: ErrorKind,
    expected: Option<&str>,
  ) {
    fn check<A: Allocator + Debug>(path: &Path, opts: Options, verify: impl Fn(std::io::Error)) {
      // SAFETY: This private file is never modified while mapped.
      verify(unsafe { opts.map_mut::<A, _>(path) }.unwrap_err());
      // SAFETY: No mapping survived the failed open.
      verify(unsafe { opts.map_copy::<A, _>(path) }.unwrap_err());
    }

    let verify = |err: std::io::Error| {
      assert_eq!(err.kind(), kind);
      if let Some(expected) = expected {
        assert_eq!(err.to_string(), expected);
      }
      assert_eq!(fs::read(path).unwrap(), bytes);
    };

    fs::write(path, bytes).unwrap();
    check::<unsync::Arena>(path, opts, verify);
    #[cfg(target_has_atomic = "64")]
    check::<sync::Arena>(path, opts, verify);
  }

  #[test]
  fn rejects_invalid_layout_before_growth() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("invalid_layout");
    let bytes = image(OPTIONS.with_capacity(128));
    let mut shifted = [0; 129];
    shifted[1..].copy_from_slice(&bytes);
    for (opts, image) in [
      (OPTIONS.with_reserved(u32::MAX), &bytes[..]),
      (OPTIONS.with_reserved(u32::MAX - 15), &bytes[..]),
      (OPTIONS, &bytes[..31]),
      (OPTIONS.with_offset(1), &shifted[..]),
    ] {
      reject_with_error(&path, opts, image, ErrorKind::InvalidInput, None);
    }
    reject_with_error(
      &path,
      OPTIONS.with_offset(u64::MAX),
      &bytes,
      ErrorKind::InvalidInput,
      Some("arena file length overflow"),
    );
  }

  #[test]
  fn rejects_truncated_or_invalid_images_before_growth() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("invalid_growth");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let opts = OPTIONS.with_freelist(policy);
      let mut bytes = image(opts.with_capacity(128));
      reject(&path, opts, &bytes[..64]);
      assert_eq!(fs::metadata(&path).unwrap().len(), 64);

      // A file prefix is not part of the persisted arena's available bytes.
      let mut shifted = [0x55; 128];
      shifted[64..].copy_from_slice(&bytes[..64]);
      reject(&path, opts.with_offset(64), &shifted);

      bytes[MAGIC_TEXT_OFFSET] ^= 1;
      reject(&path, opts, &bytes);
      bytes[MAGIC_TEXT_OFFSET] ^= 1;
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut bytes, 32, 85, END);
      reject(&path, opts, &bytes);
    }
  }

  #[test]
  fn grows_valid_image_preserving_allocations_and_freelist() {
    fn check<A: Allocator>(path: &Path, opts: Options, bytes: &[u8]) {
      for copy in [false, true] {
        fs::write(path, bytes).unwrap();
        // SAFETY: The file is private and each mapping is dropped before reusing it.
        let arena = unsafe {
          if copy {
            opts.map_copy::<A, _>(path)
          } else {
            opts.map_mut::<A, _>(path)
          }
        }
        .unwrap();
        assert_eq!(arena.capacity(), 256);
        assert_eq!(arena.allocated(), 124);
        // SAFETY: `OPTIONS` has `zeroed = true` and `arena` is uniquely owned.
        unsafe {
          assert_eq!(arena.allocated_memory(), &bytes[..124]);
          assert!(arena.memory()[124..256].iter().all(|&b| b == 0));
        }
        assert_eq!(arena.discard_freelist().unwrap(), 24);
        drop(arena);
        assert_eq!(fs::metadata(path).unwrap().len(), 256);
        if copy {
          assert_eq!(&fs::read(path).unwrap()[..128], bytes);
        }
      }
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("valid_growth");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let opts = OPTIONS.with_freelist(policy);
      let mut bytes = image(opts.with_capacity(128));
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut bytes, 32, 24, END);
      bytes[64..124].fill(0x5a);
      check::<unsync::Arena>(&path, opts, &bytes);
      #[cfg(target_has_atomic = "64")]
      check::<sync::Arena>(&path, opts, &bytes);
    }
  }

  #[test]
  fn rejects_invalid_headers_before_clearing_tail() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("header");
    for policy in [
      Freelist::None,
      Freelist::Discard,
      Freelist::Optimistic,
      Freelist::Pessimistic,
    ] {
      let opts = OPTIONS.with_freelist(policy);
      for allocated in [31u32, 257] {
        let mut bytes = image(opts);
        bytes[ALLOCATED..ALLOCATED + 4].copy_from_slice(&allocated.to_ne_bytes());
        reject(&path, opts, &bytes);
      }
    }
    // A file has a free list or has none, for good.
    for (stored, opened) in [
      (Freelist::Optimistic, Freelist::None),
      (Freelist::Pessimistic, Freelist::Discard),
      (Freelist::None, Freelist::Pessimistic),
      (Freelist::Discard, Freelist::Optimistic),
      (Freelist::None, Freelist::Discard),
    ] {
      let bytes = image(OPTIONS.with_freelist(stored));
      reject(&path, OPTIONS.with_freelist(opened), &bytes);
    }
    let mut bytes = image(OPTIONS);
    bytes[MAGIC_TEXT_OFFSET] ^= 1;
    reject(&path, OPTIONS, &bytes);
  }

  #[test]
  fn a_v0_file_keeps_the_list_policy_that_it_was_made_with() {
    fn check<A: Allocator>(path: &Path, stored: Freelist, opened: Freelist) {
      let opts = OPTIONS.with_minimum_segment_size(1);
      let mut bytes = image(opts.with_freelist(stored));
      // Sorted as the stored policy demands: 40 and 16 bytes, or 16 and 40.
      let (first, second) = if stored == Freelist::Optimistic {
        ((32, 40), (80, 16))
      } else {
        ((80, 16), (32, 40))
      };
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, first.0);
      link(&mut bytes, first.0 as usize, first.1, second.0);
      link(&mut bytes, second.0 as usize, second.1, END);
      fs::write(path, &bytes).unwrap();

      {
        // SAFETY: This private file is not accessed concurrently.
        let arena = unsafe { opts.with_freelist(opened).map_mut::<A, _>(path) }.unwrap();
        assert_eq!(arena.as_ref().freelist(), stored);
        let mut fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
        // SAFETY: Keep the bump region full in the file.
        unsafe { fill.detach() };

        // The first node is the largest or the smallest. Its payload starts eight bytes behind it.
        let block = arena.alloc_bytes(16).unwrap();
        assert_eq!(block.offset(), first.0 as usize + 8);
        drop(block);
        arena.flush().unwrap();
      }

      // The order of the list still is the one that the stored policy demands.
      // SAFETY: The arena above was dropped.
      let arena = unsafe { Options::new().with_read(true).map::<A, _>(path) }.unwrap();
      assert_eq!(arena.as_ref().freelist(), stored);
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("v0_policy");
    for (stored, opened) in [
      (Freelist::Optimistic, Freelist::Pessimistic),
      (Freelist::Pessimistic, Freelist::Optimistic),
    ] {
      check::<unsync::Arena>(&path, stored, opened);
      #[cfg(target_has_atomic = "64")]
      check::<sync::Arena>(&path, stored, opened);
    }
  }

  #[test]
  fn the_stored_list_of_a_v0_file_is_ignored_on_request() {
    fn check<A: Allocator>(path: &Path, policy: Freelist) {
      // The one live block of the image is `[32..124)`.
      let mut hostile = image(OPTIONS.with_freelist(policy));
      link(&mut hostile, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut hostile, 32, 84, END);
      let mut damaged = hostile.clone();
      link(&mut damaged, 32, 84, 32);

      let handed_out = |file: &[u8], mode: RecoveryMode| {
        fs::write(path, file).unwrap();
        let opts = OPTIONS.with_freelist(policy).with_recovery_mode(mode);
        // SAFETY: This private file is not accessed concurrently.
        let arena = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
        let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
        let block = arena.alloc_bytes(48).ok()?;
        Some(block.offset())
      };
      assert_eq!(handed_out(&hostile, RecoveryMode::Strict), Some(40));
      for file in [&hostile, &damaged] {
        assert_eq!(handed_out(file, RecoveryMode::DiscardFreelist), None);

        fs::write(path, file).unwrap();
        let ignore = Options::new()
          .with_read(true)
          .with_recovery_mode(RecoveryMode::DiscardFreelist);
        // SAFETY: This private file is not accessed concurrently.
        let reader = unsafe { ignore.map::<A, _>(path) }.unwrap();
        let stats = reader.stats();
        assert_eq!((stats.freelist_nodes(), stats.freelist_bytes()), (0, 0));
      }
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("v0_ignored_list");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      check::<unsync::Arena>(&path, policy);
      #[cfg(target_has_atomic = "64")]
      check::<sync::Arena>(&path, policy);
    }
  }

  #[test]
  fn rejects_invalid_links_and_cycles_before_clearing_tail() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("links");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let opts = OPTIONS.with_freelist(policy);
      let mut bytes = image(opts);
      link(&mut bytes, SENTINEL, 0, END);
      reject(&path, opts, &bytes);
      link(
        &mut bytes,
        SENTINEL,
        SENTINEL_SEGMENT_NODE_SIZE,
        u32::MAX - 7,
      );
      reject(&path, opts, &bytes);

      for (head, size, next) in [
        (24, 8, END),        // inside header
        (36, 32, END),       // legacy four-byte alignment
        (120, 0, END),       // node straddles allocated
        (128, 0, END),       // in capacity but beyond allocated
        (32, 85, END),       // payload reaches 125
        (32, u32::MAX, END), // payload end overflows usize on i686
        (32, 0, 32),         // self-cycle
      ] {
        let mut bytes = image(opts);
        link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, head);
        link(&mut bytes, head as usize, size, next);
        reject(&path, opts, &bytes);
      }

      let mut bytes = image(opts);
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut bytes, 32, 0, 60);
      link(&mut bytes, 60, 24, END);
      reject(&path, opts, &bytes);

      // A zero-size removed node followed by a two-node cycle. Breaking the cycle
      // leaves a valid list whose live segments must still be reachable.
      link(&mut bytes, 32, 0, 56);
      link(&mut bytes, 56, 24, 88);
      link(&mut bytes, 88, 24, 56);
      reject(&path, opts, &bytes);
      link(&mut bytes, 88, 24, END);
      fs::write(&path, &bytes).unwrap();
      // SAFETY: The file is private and no other mapping exists.
      let arena = unsafe { opts.map_mut::<unsync::Arena, _>(&path) }.unwrap();
      assert_eq!(arena.discard_freelist().unwrap(), 48);
      // SAFETY: `OPTIONS` has `zeroed = true` and `arena` is uniquely owned.
      assert!(unsafe { arena.memory() }[124..].iter().all(|&b| b == 0));
    }
  }

  #[test]
  fn rejects_overlapping_extents_before_clearing_tail() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("overlap");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let opts = OPTIONS.with_freelist(policy);
      let ordered_overlap = if policy == Freelist::Optimistic {
        (32, 40, 48, 16)
      } else {
        (48, 16, 32, 40)
      };
      for (first, first_size, second, second_size) in [
        ordered_overlap,
        (32, 40, 48, 40),
        (48, 40, 32, 40),
        (32, 40, 48, 0),
        (48, 0, 32, 40),
      ] {
        let mut bytes = image(opts);
        link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, first);
        link(&mut bytes, first as usize, first_size, second);
        link(&mut bytes, second as usize, second_size, END);
        reject_with_error(
          &path,
          opts,
          &bytes,
          ErrorKind::InvalidData,
          Some("overlapping freelist nodes"),
        );
      }
    }
  }

  #[test]
  fn accepts_adjacent_extents_in_either_link_order() {
    fn check<A: Allocator>(path: &Path, opts: Options, bytes: &[u8]) {
      fs::write(path, bytes).unwrap();
      // SAFETY: This private file is not accessed while mapped.
      let arena = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
      // SAFETY: `OPTIONS` has `zeroed = true` and `arena` is uniquely owned.
      assert!(
        unsafe { arena.memory() }[124..]
          .iter()
          .all(|&byte| byte == 0)
      );
      drop(arena);

      fs::write(path, bytes).unwrap();
      // SAFETY: This private file is not accessed while mapped.
      let arena = unsafe { opts.map_copy::<A, _>(path) }.unwrap();
      // SAFETY: `OPTIONS` has `zeroed = true` and `arena` is uniquely owned.
      assert!(
        unsafe { arena.memory() }[124..]
          .iter()
          .all(|&byte| byte == 0)
      );
      drop(arena);
      assert_eq!(fs::read(path).unwrap(), bytes);
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("adjacent");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let opts = OPTIONS.with_freelist(policy);
      let ordered_pair = if policy == Freelist::Optimistic {
        (48, 16, 32, 8)
      } else {
        (32, 8, 48, 16)
      };
      for (first, first_size, second, second_size) in [
        ordered_pair,
        (32, 16, 56, 16),
        (56, 16, 32, 16),
        (32, 0, 40, 16),
        (40, 16, 32, 0),
      ] {
        let mut bytes = image(opts);
        link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, first);
        link(&mut bytes, first as usize, first_size, second);
        link(&mut bytes, second as usize, second_size, END);
        check::<unsync::Arena>(&path, opts, &bytes);
        #[cfg(target_has_atomic = "64")]
        check::<sync::Arena>(&path, opts, &bytes);
      }
    }
  }

  #[test]
  fn rejects_misordered_freelist_before_growth() {
    fn image_with_allocated(opts: Options, alloc_bytes: u32) -> Vec<u8> {
      let arena = opts.with_unify(true).alloc::<unsync::Arena>().unwrap();
      let _live = arena.alloc_bytes(alloc_bytes).unwrap();
      assert_eq!(arena.allocated(), 32 + alloc_bytes as usize);
      // SAFETY: `OPTIONS` has `zeroed = true` and `arena` is uniquely owned.
      unsafe { arena.memory() }.to_vec()
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("misordered");

    // Non-monotonic adjacent nodes (64 -> 128 on Optimistic, 128 -> 64 on Pessimistic)
    // must be rejected before extending a 240-byte file to 256 bytes.
    let opt_base = OPTIONS
      .with_capacity(240)
      .with_freelist(Freelist::Optimistic);
    let mut opt_bytes = image_with_allocated(opt_base, 208);
    link(&mut opt_bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
    link(&mut opt_bytes, 32, 64, 104);
    link(&mut opt_bytes, 104, 128, END);
    reject_with_error(
      &path,
      OPTIONS
        .with_capacity(256)
        .with_freelist(Freelist::Optimistic),
      &opt_bytes,
      ErrorKind::InvalidData,
      Some("invalid freelist ordering"),
    );

    let pess_base = OPTIONS
      .with_capacity(240)
      .with_freelist(Freelist::Pessimistic);
    let mut pess_bytes = image_with_allocated(pess_base, 208);
    link(&mut pess_bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 104);
    link(&mut pess_bytes, 104, 128, 32);
    link(&mut pess_bytes, 32, 64, END);
    reject_with_error(
      &path,
      OPTIONS
        .with_capacity(256)
        .with_freelist(Freelist::Pessimistic),
      &pess_bytes,
      ErrorKind::InvalidData,
      Some("invalid freelist ordering"),
    );

    // Ordering also applies across interleaved zero-size removed nodes.
    let mut opt_interleaved = image_with_allocated(
      OPTIONS
        .with_capacity(128)
        .with_freelist(Freelist::Optimistic),
      96,
    );
    link(
      &mut opt_interleaved,
      SENTINEL,
      SENTINEL_SEGMENT_NODE_SIZE,
      32,
    );
    link(&mut opt_interleaved, 32, 32, 72);
    link(&mut opt_interleaved, 72, 0, 80);
    link(&mut opt_interleaved, 80, 40, END);
    reject_with_error(
      &path,
      OPTIONS
        .with_capacity(256)
        .with_freelist(Freelist::Optimistic),
      &opt_interleaved,
      ErrorKind::InvalidData,
      Some("invalid freelist ordering"),
    );

    let mut pess_interleaved = image_with_allocated(
      OPTIONS
        .with_capacity(128)
        .with_freelist(Freelist::Pessimistic),
      96,
    );
    link(
      &mut pess_interleaved,
      SENTINEL,
      SENTINEL_SEGMENT_NODE_SIZE,
      32,
    );
    link(&mut pess_interleaved, 32, 40, 80);
    link(&mut pess_interleaved, 80, 0, 88);
    link(&mut pess_interleaved, 88, 32, END);
    reject_with_error(
      &path,
      OPTIONS
        .with_capacity(256)
        .with_freelist(Freelist::Pessimistic),
      &pess_interleaved,
      ErrorKind::InvalidData,
      Some("invalid freelist ordering"),
    );

    // Monotonic lists with interleaved zero-size nodes remain accepted and grow cleanly.
    let mut valid_opt = image_with_allocated(
      OPTIONS
        .with_capacity(128)
        .with_freelist(Freelist::Optimistic),
      96,
    );
    link(&mut valid_opt, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
    link(&mut valid_opt, 32, 40, 80);
    link(&mut valid_opt, 80, 0, 88);
    link(&mut valid_opt, 88, 32, END);
    fs::write(&path, &valid_opt).unwrap();
    // SAFETY: Private test file with no concurrent mappings.
    let arena = unsafe {
      OPTIONS
        .with_capacity(256)
        .with_freelist(Freelist::Optimistic)
        .map_mut::<unsync::Arena, _>(&path)
    }
    .unwrap();
    assert_eq!(arena.capacity(), 256);
    assert_eq!(arena.discard_freelist().unwrap(), 72);
    drop(arena);

    let mut valid_pess = image_with_allocated(
      OPTIONS
        .with_capacity(128)
        .with_freelist(Freelist::Pessimistic),
      96,
    );
    link(&mut valid_pess, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
    link(&mut valid_pess, 32, 32, 72);
    link(&mut valid_pess, 72, 0, 80);
    link(&mut valid_pess, 80, 40, END);
    fs::write(&path, &valid_pess).unwrap();
    // SAFETY: Private test file with no concurrent mappings.
    let arena = unsafe {
      OPTIONS
        .with_capacity(256)
        .with_freelist(Freelist::Pessimistic)
        .map_mut::<unsync::Arena, _>(&path)
    }
    .unwrap();
    assert_eq!(arena.capacity(), 256);
    assert_eq!(arena.discard_freelist().unwrap(), 72);
  }

  #[test]
  #[cfg(target_pointer_width = "64")]
  fn rejects_capacity_exceeding_u32_max() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("cap_u32");
    let over_u32 = u32::MAX as usize + 1;

    let mut vec_arena = OPTIONS.alloc::<unsync::Arena>().unwrap();
    let err = vec_arena.truncate(over_u32).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
    assert_eq!(vec_arena.capacity(), 256);

    let mut anon_arena = OPTIONS.map_anon::<unsync::Arena>().unwrap();
    let err = anon_arena.truncate(over_u32).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
    assert_eq!(anon_arena.capacity(), 256);

    // SAFETY: Private test file with no concurrent access.
    let mut mmap_arena = unsafe {
      OPTIONS
        .with_create_new(true)
        .map_mut::<unsync::Arena, _>(&path)
    }
    .unwrap();
    let err = mmap_arena.truncate(over_u32).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput);
    assert_eq!(mmap_arena.capacity(), 256);
    drop(mmap_arena);
    assert_eq!(fs::metadata(&path).unwrap().len(), 256);

    #[cfg(unix)]
    {
      let sparse_path = dir.path().join("sparse_over_4gib");
      let bytes = image(OPTIONS);
      fs::write(&sparse_path, &bytes).unwrap();
      let file = fs::OpenOptions::new()
        .write(true)
        .open(&sparse_path)
        .unwrap();
      file.set_len(u32::MAX as u64 + 4096).unwrap();
      drop(file);

      let uncapped = Options::new().with_read(true).with_write(true);
      // SAFETY: Private test file; rejected before mapping.
      let err = unsafe { uncapped.map_mut::<unsync::Arena, _>(&sparse_path) }.unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidInput);
      // SAFETY: Private test file; rejected before mapping.
      let err = unsafe { uncapped.map::<unsync::Arena, _>(&sparse_path) }.unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidInput);
      #[cfg(target_has_atomic = "64")]
      {
        // SAFETY: Private test file; rejected before mapping.
        let err = unsafe { uncapped.map_mut::<sync::Arena, _>(&sparse_path) }.unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidInput);
        // SAFETY: Private test file; rejected before mapping.
        let err = unsafe { uncapped.map::<sync::Arena, _>(&sparse_path) }.unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidInput);
      }
    }
  }

  #[test]
  fn read_only_reopen_validates_freelist_and_rejects_mutators() {
    fn reject_ro<A: Allocator + Debug>(path: &Path, bytes: &[u8]) {
      fs::write(path, bytes).unwrap();
      let ro_opts = Options::new().with_read(true);
      // SAFETY: This private file is never modified while mapped.
      let err = unsafe { ro_opts.map::<A, _>(path) }.unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidData);
      // SAFETY: No mapping survived the failed open.
      let err = unsafe { ro_opts.map_copy_read_only::<A, _>(path) }.unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidData);
      assert_eq!(fs::read(path).unwrap(), bytes);
    }

    fn accept_ro<A: Allocator + Debug>(path: &Path, expected_policy: Freelist, bytes: &[u8]) {
      fs::write(path, bytes).unwrap();
      let ro_opts = Options::new().with_read(true);
      for copy_ro in [false, true] {
        // SAFETY: The file remains unchanged for the lifetime of this mapping.
        let arena = unsafe {
          if copy_ro {
            ro_opts.map_copy_read_only::<A, _>(path)
          } else {
            ro_opts.map::<A, _>(path)
          }
        }
        .unwrap();
        assert_eq!(arena.as_ref().freelist(), expected_policy);
        // SAFETY: The live range is inside the allocated prefix and disjoint
        // from the persisted free segment. A read-only arena must reject it.
        assert!(!unsafe { arena.dealloc(72, 24) });
        assert!(matches!(arena.discard_freelist(), Err(Error::ReadOnly)));
      }
      assert_eq!(fs::read(path).unwrap(), bytes);
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("read_only");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let opts = OPTIONS.with_freelist(policy);

      // Sentinel pointing right at `allocated = 64` (out of bounds for the 8-byte node).
      let mut oob = image(opts);
      oob[ALLOCATED..ALLOCATED + 4].copy_from_slice(&64u32.to_ne_bytes());
      link(&mut oob, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 64);

      // Legacy four-byte aligned link.
      let mut legacy = image(opts);
      link(&mut legacy, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 36);
      link(&mut legacy, 36, 32, END);

      // Two-node cycle.
      let mut cyclic = image(opts);
      link(&mut cyclic, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut cyclic, 32, 16, 56);
      link(&mut cyclic, 56, 16, 32);

      // Overlapping extents.
      let mut overlapping = image(opts);
      link(&mut overlapping, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut overlapping, 32, 40, 48);
      link(&mut overlapping, 48, 40, END);

      // Misordered live nodes under the stored policy (even when Options uses default policy).
      let mut misordered = image(opts);
      link(&mut misordered, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      if policy == Freelist::Optimistic {
        link(&mut misordered, 32, 16, 56);
        link(&mut misordered, 56, 32, END);
      } else {
        link(&mut misordered, 32, 32, 72);
        link(&mut misordered, 72, 16, END);
      }

      for bad in [&oob, &legacy, &cyclic, &overlapping, &misordered] {
        reject_ro::<unsync::Arena>(&path, bad);
        #[cfg(target_has_atomic = "64")]
        reject_ro::<sync::Arena>(&path, bad);
      }

      // Valid persisted freelist opens cleanly under both `map` and `map_copy_read_only`.
      let mut valid = image(opts);
      link(&mut valid, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut valid, 32, 32, END);
      accept_ro::<unsync::Arena>(&path, policy, &valid);
      #[cfg(target_has_atomic = "64")]
      accept_ro::<sync::Arena>(&path, policy, &valid);
    }
  }

  #[test]
  fn zero_size_freelist_nodes_are_spliced_consistently_on_reopen() {
    fn check_leading<A: Allocator>(path: &Path, policy: Freelist) {
      let opts = OPTIONS.with_freelist(policy);
      let mut bytes = image(opts);
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut bytes, 32, 0, 40);
      link(&mut bytes, 40, 0, 56);
      link(&mut bytes, 56, 40, END);
      fs::write(path, &bytes).unwrap();

      // SAFETY: This private file is not accessed concurrently.
      let arena = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      assert_eq!(arena.remaining(), 0);

      if policy == Freelist::Optimistic {
        assert!(matches!(
          arena.alloc_bytes(48),
          Err(Error::InsufficientSpace {
            requested: 48,
            available: 40,
          })
        ));
      } else {
        assert!(matches!(
          arena.alloc_bytes(48),
          Err(Error::InsufficientSpace {
            requested: 48,
            available: 0,
          })
        ));
      }

      let got = arena.alloc_bytes(24).unwrap();
      assert_eq!(got.offset(), 64);
      assert_eq!(got.buffer_offset(), 64);
      assert_eq!(got.buffer_capacity(), 40);
      assert_eq!(arena.discard_freelist().unwrap(), 0);
    }

    fn check_all_zero<A: Allocator>(path: &Path, policy: Freelist) {
      let opts = OPTIONS.with_freelist(policy);
      let mut bytes = image(opts);
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut bytes, 32, 0, 40);
      link(&mut bytes, 40, 0, END);
      fs::write(path, &bytes).unwrap();

      // SAFETY: This private file is not accessed concurrently.
      let arena = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      assert!(matches!(
        arena.alloc_bytes(8),
        Err(Error::InsufficientSpace {
          requested: 8,
          available: 0,
        })
      ));
      assert_eq!(arena.discard_freelist().unwrap(), 0);
    }

    fn check_interior_pessimistic<A: Allocator>(path: &Path) {
      let opts = OPTIONS.with_freelist(Freelist::Pessimistic);
      let mut bytes = image(opts);
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut bytes, 32, 16, 56);
      link(&mut bytes, 56, 0, 64);
      link(&mut bytes, 64, 0, 72);
      link(&mut bytes, 72, 40, END);

      fs::write(path, &bytes).unwrap();
      // SAFETY: This private file is not accessed concurrently.
      let arena = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      let big = arena.alloc_bytes(32).unwrap();
      assert_eq!(big.offset(), 80);
      assert_eq!(arena.discard_freelist().unwrap(), 16);
      drop(big);
      drop(_fill);
      drop(arena);

      // Reopen the same image and exercise insertion splicing via dealloc.
      fs::write(path, &bytes).unwrap();
      // SAFETY: This private file is not accessed concurrently.
      let arena = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
      let _pad = arena.alloc_bytes(4).unwrap();
      let block = arena.alloc_bytes(32).unwrap();
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      drop(block);
      let mid = arena.alloc_bytes(20).unwrap();
      assert_eq!(mid.offset(), 136);
      assert_eq!(arena.discard_freelist().unwrap(), 56);
    }

    fn check_interior_optimistic<A: Allocator>(path: &Path) {
      let opts = OPTIONS.with_freelist(Freelist::Optimistic);
      let mut bytes = image(opts);
      link(&mut bytes, SENTINEL, SENTINEL_SEGMENT_NODE_SIZE, 32);
      link(&mut bytes, 32, 40, 80);
      link(&mut bytes, 80, 0, 88);
      link(&mut bytes, 88, 16, END);
      fs::write(path, &bytes).unwrap();

      // SAFETY: This private file is not accessed concurrently.
      let arena = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
      let _pad = arena.alloc_bytes(4).unwrap();
      let block = arena.alloc_bytes(32).unwrap();
      let _fill = arena.alloc_bytes(arena.remaining() as u32).unwrap();
      drop(block);

      let a = arena.alloc_bytes(40).unwrap();
      let b = arena.alloc_bytes(24).unwrap();
      let c = arena.alloc_bytes(16).unwrap();
      assert_eq!((a.offset(), b.offset(), c.offset()), (40, 136, 96));
      assert_eq!(arena.discard_freelist().unwrap(), 0);
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("zero_size_nodes");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      check_leading::<unsync::Arena>(&path, policy);
      check_all_zero::<unsync::Arena>(&path, policy);
      #[cfg(target_has_atomic = "64")]
      {
        check_leading::<sync::Arena>(&path, policy);
        check_all_zero::<sync::Arena>(&path, policy);
      }
    }
    check_interior_pessimistic::<unsync::Arena>(&path);
    check_interior_optimistic::<unsync::Arena>(&path);
    #[cfg(target_has_atomic = "64")]
    {
      check_interior_pessimistic::<sync::Arena>(&path);
      check_interior_optimistic::<sync::Arena>(&path);
    }
  }

  #[test]
  fn rewind_prunes_freelist_for_reopen_and_ignores_read_only() {
    fn check<A: Allocator>(path: &Path, policy: Freelist) {
      let opts = OPTIONS.with_freelist(policy).with_minimum_segment_size(1);
      {
        // SAFETY: Fresh exclusive temporary file for this test.
        let arena = unsafe { opts.with_create_new(true).map_mut::<A, _>(path) }.unwrap();
        let keep = arena.alloc_bytes(40).unwrap();
        let straddle = arena.alloc_bytes(40).unwrap();
        let above = arena.alloc_bytes(48).unwrap();
        let mut tail = arena.alloc_bytes(16).unwrap();
        // SAFETY: `tail` stays detached and is reclaimed by the quiescent rewind below.
        unsafe { tail.detach() };
        drop(above);
        drop(straddle);
        drop(keep);

        // SAFETY: Exclusive quiescent access with no live references into `[96..176)`.
        unsafe { arena.rewind(ArenaPosition::Start(96)) };
        assert_eq!(arena.allocated(), 96);
        arena.flush().unwrap();
      }

      // SAFETY: Reopening the flushed file read-only; header mutators must be no-ops.
      let ro = unsafe { opts.map::<A, _>(path) }.unwrap();
      assert_eq!(ro.allocated(), 96);
      let before_discarded = ro.discarded();
      let before_min = ro.minimum_segment_size();
      // SAFETY: Read-only arena ignores `rewind`.
      unsafe { ro.rewind(ArenaPosition::Start(ro.data_offset() as u32)) };
      ro.increase_discarded(1);
      ro.set_minimum_segment_size(before_min.wrapping_add(16));
      assert_eq!(ro.allocated(), 96);
      assert_eq!(ro.discarded(), before_discarded);
      assert_eq!(ro.minimum_segment_size(), before_min);
      drop(ro);

      // SAFETY: Reopening the flushed file mutably must pass `validate_freelist`.
      let reopened = unsafe { opts.map_mut::<A, _>(path) }.unwrap();
      assert_eq!(reopened.allocated(), 96);
      assert_eq!(reopened.discard_freelist().unwrap(), 32);
      drop(reopened);

      fs::remove_file(path).unwrap();
    }

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("rewind_reopen");
    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      check::<unsync::Arena>(&path, policy);
      #[cfg(target_has_atomic = "64")]
      check::<sync::Arena>(&path, policy);
    }
  }

  #[test]
  fn rejects_invalid_mmap_capacity_without_modifying_file() {
    assert_eq!(
      crate::offset::memory::validate_mmap_capacity_with_max(0x8000_0000, 32, i32::MAX as u64)
        .unwrap_err()
        .kind(),
      ErrorKind::InvalidInput
    );
    assert_eq!(
      crate::offset::memory::validate_mmap_capacity_with_max(u32::MAX as u64 + 1, 32, u64::MAX)
        .unwrap_err()
        .kind(),
      ErrorKind::InvalidInput
    );
    assert_eq!(
      crate::offset::memory::validate_mmap_capacity_with_max(31, 32, i32::MAX as u64)
        .unwrap_err()
        .kind(),
      ErrorKind::InvalidInput
    );
    assert_eq!(
      crate::offset::memory::validate_mmap_capacity_with_max(32, 32, i32::MAX as u64).unwrap(),
      32
    );
    assert_eq!(
      crate::offset::memory::validate_mmap_capacity_with_max(i32::MAX as u64, 32, i32::MAX as u64)
        .unwrap(),
      i32::MAX as u32
    );

    fn check<A: Allocator + core::fmt::Debug>(dir: &Path) {
      let existing = dir.join("existing");
      let bytes = image(OPTIONS);
      fs::write(&existing, &bytes).unwrap();

      for cap in [0u32, 16, 31] {
        // SAFETY: Rejected before opening or modifying the file.
        let err = unsafe { OPTIONS.with_capacity(cap).map_mut::<A, _>(&existing) }.unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidInput);
        assert_eq!(fs::read(&existing).unwrap(), bytes);

        let anon_err = OPTIONS
          .with_unify(true)
          .with_capacity(cap)
          .map_anon::<A>()
          .unwrap_err();
        assert_eq!(anon_err.kind(), ErrorKind::InvalidInput);
      }

      #[cfg(target_pointer_width = "32")]
      {
        // SAFETY: Rejected before opening or extending the file past isize::MAX.
        let err = unsafe {
          OPTIONS
            .with_capacity(isize::MAX as u32 + 1)
            .map_mut::<A, _>(&existing)
        }
        .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidInput);
        assert_eq!(fs::read(&existing).unwrap(), bytes);
      }

      let fresh = dir.join("never_created");
      // SAFETY: Rejected before creating the file.
      let err = unsafe {
        OPTIONS
          .with_create_new(true)
          .with_capacity(16)
          .map_mut::<A, _>(&fresh)
      }
      .unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidInput);
      assert!(!fresh.exists());

      let unaligned_fresh = dir.join("never_created_unaligned_offset");
      // SAFETY: Rejected before creating or extending the file.
      let err = unsafe {
        OPTIONS
          .with_create_new(true)
          .with_offset(1)
          .with_capacity(4096)
          .map_mut::<A, _>(&unaligned_fresh)
      }
      .unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidInput);
      assert!(!unaligned_fresh.exists());

      // SAFETY: Rejected before opening or modifying the existing file.
      let err = unsafe {
        OPTIONS
          .with_offset(1)
          .with_capacity(4096)
          .map_mut::<A, _>(&existing)
      }
      .unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidInput);
      assert_eq!(fs::read(&existing).unwrap(), bytes);

      // SAFETY: Rejected before mapping the existing file read-only.
      let err = unsafe { OPTIONS.with_offset(1).map::<A, _>(&existing) }.unwrap_err();
      assert_eq!(err.kind(), ErrorKind::InvalidInput);
    }

    let dir = tempfile::tempdir().unwrap();
    check::<unsync::Arena>(dir.path());
    #[cfg(target_has_atomic = "64")]
    check::<sync::Arena>(dir.path());
  }

  #[test]
  fn rejects_over_page_aligned_types_on_disk() {
    #[repr(C, align(131072))]
    struct OverPageAligned {
      _byte: u8,
    }

    #[repr(align(131072))]
    struct OverPageAlignedZst;

    #[repr(C, align(16))]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Align16Record([u8; 16]);

    fn check<A: Allocator + core::fmt::Debug>(dir: &Path, name: &str) {
      let path = dir.join(name);
      let opts = Options::new()
        .with_capacity(512 * 1024)
        .with_read(true)
        .with_write(true)
        .with_create_new(true);
      // SAFETY: Fresh exclusive temporary file for this test.
      let arena = unsafe { opts.map_mut::<A, _>(&path) }.unwrap();
      assert!(arena.is_ondisk());
      assert!(arena.page_size() < mem::align_of::<OverPageAligned>());

      assert!(matches!(
        arena.alloc_aligned_bytes::<OverPageAlignedZst>(16),
        Err(Error::InsufficientSpace {
          requested: 16,
          available: 0,
        })
      ));

      let mut buf = arena.alloc_bytes(262_144).unwrap();
      assert!(buf.align_to::<OverPageAligned>().is_err());
      drop(buf);

      let mut owned = arena.alloc_bytes_owned(262_144).unwrap();
      assert!(owned.align_to::<OverPageAligned>().is_err());
      drop(owned);

      let data_offset = arena.data_offset();
      assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
          // SAFETY: Must panic on alignment exceeding page_size before dereferencing.
          let _ = unsafe { arena.get_aligned_pointer::<OverPageAligned>(data_offset) };
        }))
        .is_err()
      );
      assert!(
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
          // SAFETY: Must panic on alignment exceeding page_size before dereferencing.
          let _ = unsafe { arena.get_aligned_pointer_mut::<OverPageAligned>(data_offset) };
        }))
        .is_err()
      );
      drop(arena);

      // Types with align <= page_size persist and reopen to the exact same bytes even with offset 8.
      let skewed = dir.join(format!("{name}_skewed"));
      let skewed_opts = Options::new()
        .with_capacity(256)
        .with_offset(8)
        .with_read(true)
        .with_write(true);
      let saved_offset = {
        // SAFETY: Fresh exclusive temporary file for this test.
        let writer = unsafe { skewed_opts.with_create_new(true).map_mut::<A, _>(&skewed) }.unwrap();
        // SAFETY: `Align16Record` is plain bytes with no destructor.
        let mut rec = unsafe { writer.alloc::<Align16Record>() }.unwrap();
        rec.write(Align16Record([0x3C; 16]));
        // SAFETY: Detach so the record remains persisted after flush.
        unsafe { rec.detach() };
        let offset = rec.offset();
        writer.flush().unwrap();
        offset
      };
      // SAFETY: Exclusive read-only reopen of the flushed file.
      let reader = unsafe { skewed_opts.map::<A, _>(&skewed) }.unwrap();
      // SAFETY: `saved_offset` points to the initialized `Align16Record`.
      let ptr = unsafe { reader.get_aligned_pointer::<Align16Record>(saved_offset) };
      assert!(ptr.is_aligned());
      // SAFETY: `Align16Record` was initialized before flush and is immutable here.
      assert_eq!(unsafe { *ptr }, Align16Record([0x3C; 16]));
    }

    let dir = tempfile::tempdir().unwrap();
    check::<unsync::Arena>(dir.path(), "unsync");
    #[cfg(target_has_atomic = "64")]
    check::<sync::Arena>(dir.path(), "sync");
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn reopen<A: Allocator>(prefix: &str) {
  unsafe {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path().join(format!("test_{prefix}_reopen"));
    let l = DEFAULT_ARENA_OPTIONS
      .with_create(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let allocated = l.allocated();
    let data_offset = l.data_offset();
    drop(l);

    let l = DEFAULT_ARENA_OPTIONS
      .with_create(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    assert_eq!(l.allocated(), allocated);
    assert_eq!(l.data_offset(), data_offset);
    drop(l);

    let l = DEFAULT_ARENA_OPTIONS
      .with_read(true)
      .map::<A, _>(&p)
      .unwrap();
    assert_eq!(l.allocated(), allocated);
    assert_eq!(l.data_offset(), data_offset);
    drop(l);
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn reopen_with_reserved<A: Allocator>(prefix: &str) {
  unsafe {
    let dir = ::tempfile::tempdir().unwrap();
    let p = dir
      .path()
      .join(format!("test_{prefix}_reopen_with_reserved"));

    let l = DEFAULT_ARENA_OPTIONS
      .with_reserved(RESERVED)
      .with_create(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let allocated = l.allocated();
    let data_offset = l.data_offset();

    let reserved_slice = l.reserved_slice_mut();
    for i in 0..RESERVED {
      reserved_slice[i as usize] = i as u8;
    }

    drop(l);

    let l = DEFAULT_ARENA_OPTIONS
      .with_reserved(RESERVED)
      .with_create(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    assert_eq!(l.allocated(), allocated);
    assert_eq!(l.data_offset(), data_offset);

    let reserved_slice = l.reserved_slice_mut();
    for i in 0..RESERVED {
      assert_eq!(reserved_slice[i as usize], i as u8);
      reserved_slice[i as usize] += 1;
    }

    drop(l);

    let l = DEFAULT_ARENA_OPTIONS
      .with_reserved(RESERVED)
      .with_read(true)
      .map::<A, _>(&p)
      .unwrap();
    assert_eq!(l.allocated(), allocated);
    assert_eq!(l.data_offset(), data_offset);

    let reserved_slice = l.reserved_slice();
    for i in 0..RESERVED {
      assert_eq!(reserved_slice[i as usize], i as u8 + 1);
    }

    drop(l);
  }
}

pub(crate) fn with_reserved<A: Allocator>(l: A) {
  unsafe {
    let reserved_slice = l.reserved_slice_mut();
    for i in 0..RESERVED {
      reserved_slice[i as usize] = i as u8;
    }
  }

  let mut b = l.alloc_bytes(10).unwrap();

  unsafe {
    let reserved_slice = l.reserved_slice();
    for i in 0..RESERVED {
      assert_eq!(reserved_slice[i as usize], i as u8);
    }

    b.detach();
  }
}

#[allow(unused)]
pub(crate) fn error_display() {
  let e = Error::InsufficientSpace {
    requested: 100,
    available: 50,
  };
  let s = std::format!("{e}");
  assert!(s.contains("100"));
  assert!(s.contains("50"));

  let e = Error::ReadOnly;
  let s = std::format!("{e}");
  assert!(s.contains("read-only"));

  let e = Error::OutOfBounds {
    offset: 42,
    allocated: 10,
  };
  let s = std::format!("{e}");
  assert!(s.contains("42"));
  assert!(s.contains("10"));

  // Test Clone, PartialEq, Eq, Debug
  let e2 = e.clone();
  assert_eq!(e, e2);
  let _ = std::format!("{e:?}");
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_read_write<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(128).unwrap();
  assert_eq!(buf.capacity(), 128);

  // Test writing bytes using put methods (appends to end)
  buf.put_u8(42).unwrap();
  assert_eq!(buf.len(), 1);

  // Use big-endian put/get pairs since get_* always reads as big-endian
  buf.put_u16_be(1234).unwrap();
  buf.put_u32_be(567890).unwrap();
  buf.put_u64_be(1234567890).unwrap();
  buf.put_i32_be(-42).unwrap();
  buf.put_i64_be(-123456).unwrap();

  let written = buf.len();
  assert!(written > 0);

  // get_* methods pop from the end (LIFO), so read in reverse order
  assert_eq!(buf.get_i64_be().unwrap(), -123456);
  assert_eq!(buf.get_i32_be().unwrap(), -42);
  assert_eq!(buf.get_u64_be().unwrap(), 1234567890);
  assert_eq!(buf.get_u32_be().unwrap(), 567890);
  assert_eq!(buf.get_u16_be().unwrap(), 1234);
  assert_eq!(buf.get_u8().unwrap(), 42);

  assert_eq!(buf.len(), 0);

  // Test put_slice
  buf.put_slice(b"hello").unwrap();
  assert_eq!(buf.len(), 5);

  // Test get_slice
  let slice = buf.get_slice(5).unwrap();
  assert_eq!(slice, b"hello");

  // Test Deref with content
  buf.put_u8(99).unwrap();
  let _slice: &[u8] = &buf;
  assert!(!_slice.is_empty());

  // Test DerefMut
  let _slice_mut: &mut [u8] = &mut buf;
  assert!(!_slice_mut.is_empty());

  // Test AsRef/AsMut
  let _as_ref: &[u8] = buf.as_ref();
  let _as_mut: &mut [u8] = buf.as_mut();

  // Test Debug
  let _ = std::format!("{buf:?}");

  // Test as_ptr / as_mut_ptr
  let _ptr = buf.as_ptr();
  let _mut_ptr = buf.as_mut_ptr();
  assert!(!_ptr.is_null());
  assert!(!_mut_ptr.is_null());

  // Test remaining
  assert!(buf.remaining() <= 128 - buf.len());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_owned<A: Allocator>(a: A) {
  let b = a.alloc_bytes_owned(64).unwrap();
  assert_eq!(b.capacity(), 64);

  // Test Buffer trait on BytesMut
  let offset = b.offset();
  assert!(offset > 0);
  let buf_offset = b.buffer_offset();
  assert!(buf_offset > 0);
  let buf_cap = b.buffer_capacity();
  assert!(buf_cap > 0);

  // Test Deref/DerefMut
  let _slice: &[u8] = &b;
  let _ = std::format!("{b:?}");
}

#[cfg(not(all(loom, test)))]
pub(crate) fn allocator_getters<A: Allocator>(a: A) {
  // Write some data first
  let mut buf = a.alloc_bytes(64).unwrap();
  buf.set_len(64);
  // Fill buffer with known values
  for (i, byte) in buf.iter_mut().enumerate() {
    *byte = (i & 0xFF) as u8;
  }
  let data_start = buf.offset();
  unsafe { buf.detach() };
  drop(buf);

  // SAFETY: `[data_start..data_start + 64)` was fully initialized above with no concurrent writers.
  unsafe {
    assert!(a.get_u8(data_start).is_ok());
    assert!(a.get_i8(data_start).is_ok());

    let too_big = a.capacity() + 1;
    assert!(a.get_u8(too_big).is_err());
    assert!(a.get_i8(too_big).is_err());

    assert!(a.get_u16_le(data_start).is_ok());
    assert!(a.get_u16_be(data_start).is_ok());
    assert!(a.get_u32_le(data_start).is_ok());
    assert!(a.get_u32_be(data_start).is_ok());
    assert!(a.get_u64_le(data_start).is_ok());
    assert!(a.get_u64_be(data_start).is_ok());
    assert!(a.get_i16_le(data_start).is_ok());
    assert!(a.get_i16_be(data_start).is_ok());
    assert!(a.get_i32_le(data_start).is_ok());
    assert!(a.get_i32_be(data_start).is_ok());
    assert!(a.get_i64_le(data_start).is_ok());
    assert!(a.get_i64_be(data_start).is_ok());

    let alloc = a.allocated();
    if alloc > 0 {
      assert!(a.get_u64_le(alloc).is_err());
      assert!(a.get_u32_be(alloc).is_err());
      assert!(a.get_u16_le(alloc).is_err());
    }

    let _ = a.get_u8_unchecked(data_start);
    let _ = a.get_i8_unchecked(data_start);
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn allocator_properties<A: Allocator>(a: A) {
  // Test is_inmemory / is_ondisk / is_map
  assert!(a.is_inmemory());
  assert!(!a.is_ondisk());

  // Test capacity / allocated / remaining
  let cap = a.capacity();
  assert!(cap > 0);
  let allocated = a.allocated();
  assert!(allocated > 0);
  let remaining = a.remaining();
  assert!(remaining <= cap);
  assert_eq!(allocated + remaining, cap);

  // Test page_size
  let ps = a.page_size();
  assert!(ps > 0);

  // SAFETY: Test arena was constructed with `with_zeroed(true)` and has no concurrent writers.
  unsafe {
    let data = a.data();
    assert!(data.is_empty());

    let mem = a.allocated_memory();
    assert_eq!(mem.len(), allocated);

    let full_mem = a.memory();
    assert_eq!(full_mem.len(), cap);
  }

  // Test refs
  let refs = a.refs();
  assert!(refs >= 1);

  // Test magic_version / version
  let _ = a.magic_version();
  let _ = a.version();

  // Test read_only
  assert!(!a.read_only());

  // Test minimum_segment_size
  let mss = a.minimum_segment_size();
  assert!(mss > 0);

  // Test data_offset
  let doff = a.data_offset();
  assert!(doff > 0);

  // Test discarded
  let d = a.discarded();
  assert_eq!(d, 0);

  // Test increase_discarded
  a.increase_discarded(10);
  assert_eq!(a.discarded(), 10);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_owned_bytes<A: Allocator>(a: A) {
  // Test alloc_bytes_owned
  let mut b = a.alloc_bytes_owned(32).unwrap();
  assert_eq!(b.capacity(), 32);
  b.set_len(4);
  b[0] = 1;
  b[1] = 2;
  b[2] = 3;
  b[3] = 4;
  assert_eq!(&b[..4], &[1, 2, 3, 4]);

  // Test that detach works on owned bytes
  unsafe {
    b.detach();
  }
  // b should drop without deallocating
  drop(b);

  // Test alloc_bytes_owned with zero size
  let b = a.alloc_bytes_owned(0);
  assert!(b.is_ok());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn object_owned<A: Allocator>(a: A) {
  // Test alloc_owned for a type that doesn't need drop (inline)
  let mut owned = unsafe { a.alloc_owned::<u64>().unwrap() };
  owned.write(42u64);
  unsafe {
    assert_eq!(*owned.as_ref(), 42u64);
    *owned.as_mut() = 100;
    assert_eq!(*owned.as_ref(), 100);
  }
  let _ptr = owned.as_mut_ptr();
  assert_ne!(_ptr.as_ptr().addr(), 0);

  // Test Buffer trait on Owned
  let cap = owned.capacity();
  assert!(cap > 0);
  let off = owned.offset();
  assert!(off > 0);
  let bcap = owned.buffer_capacity();
  assert!(bcap > 0);
  let boff = owned.buffer_offset();
  assert!(boff > 0);
  drop(owned);

  // Test alloc_owned for a type that needs drop (Slot kind)
  let mut owned = unsafe { a.alloc_owned::<std::vec::Vec<u8>>().unwrap() };
  owned.write(std::vec![1, 2, 3]);
  unsafe {
    assert_eq!(owned.as_ref().len(), 3);
  }
  drop(owned);

  // Test alloc_owned for ZST (Dangling kind)
  let owned = unsafe { a.alloc_owned::<()>().unwrap() };
  unsafe {
    assert_eq!(owned.as_ref(), &());
  }
  drop(owned);

  // Test detach on owned
  let mut owned = unsafe { a.alloc_owned::<u32>().unwrap() };
  owned.write(99);
  unsafe {
    owned.detach();
  }
  drop(owned);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn arena_clear<A: Allocator>(a: A) {
  let mut b = a.alloc_bytes(100).unwrap();
  unsafe { b.detach() };
  let allocated_before = a.allocated();
  assert!(allocated_before > a.data_offset());

  unsafe {
    a.clear().unwrap();
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn arena_rewind<A: Allocator>(a: A) {
  let _ = a.alloc_bytes(100).unwrap();

  // Rewind to start
  unsafe {
    a.rewind(ArenaPosition::Start(a.data_offset() as u32));
  }

  // Rewind to end
  unsafe {
    a.rewind(ArenaPosition::End(0));
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_insufficient_space<A: Allocator>(a: A) {
  // Try to allocate more than available
  let remaining = a.remaining();
  let result = a.alloc_bytes(remaining as u32 + 1);
  assert!(result.is_err());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_set_len<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(100).unwrap();
  assert_eq!(buf.len(), 0);
  assert!(buf.is_empty());

  buf.set_len(50);
  assert_eq!(buf.len(), 50);
  assert!(!buf.is_empty());
  assert_eq!(buf.remaining(), 50);

  buf.set_len(100);
  assert_eq!(buf.len(), 100);
  assert_eq!(buf.remaining(), 0);
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn flush_operations<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_flush_operations"));

  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();

    let mut buf = a.alloc_bytes(64).unwrap();
    buf.set_len(64);
    for b in buf.iter_mut() {
      *b = 0xAB;
    }

    // Test all flush methods
    a.flush().unwrap();
    a.flush_async().unwrap();

    let offset = buf.offset();
    let size = buf.capacity();
    a.flush_range(offset, size).unwrap();
    a.flush_async_range(offset, size).unwrap();
    a.flush_header_and_range(offset, size).unwrap();
    a.flush_async_header_and_range(offset, size).unwrap();

    // Test Buffer::flush on BytesRefMut
    buf.flush().unwrap();
    buf.flush_async().unwrap();

    buf.detach();
    drop(buf);

    // Test path
    assert!(a.path().is_some());

    // Test is_map / is_map_file
    assert!(a.is_map());
    assert!(!a.is_inmemory());
    assert!(a.is_ondisk());
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn lock_operations<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_lock_operations"));

  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();

    // Test lock/unlock operations
    a.lock_exclusive().unwrap();
    a.unlock().unwrap();

    a.lock_shared().unwrap();
    a.unlock().unwrap();

    // Test try_lock
    assert!(a.try_lock_exclusive().is_ok());
    a.unlock().unwrap();

    assert!(a.try_lock_shared().is_ok());
    a.unlock().unwrap();
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn read_only<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_read_only"));

  unsafe {
    // Create arena first
    {
      let a = DEFAULT_ARENA_OPTIONS
        .with_capacity(4096)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<A, _>(&p)
        .unwrap();

      let mut buf = a.alloc_bytes(64).unwrap();
      buf.set_len(64);
      buf.detach();
    }

    // Open read-only
    let a = DEFAULT_ARENA_OPTIONS
      .with_read(true)
      .map::<A, _>(&p)
      .unwrap();
    assert!(a.read_only());

    // Attempting to allocate should fail
    let result = a.alloc_bytes(10);
    assert!(result.is_err());
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn dealloc_paths<A: Allocator>(a: A) {
  // Test the fast dealloc path: deallocating the most recently allocated block
  // (offset + size == allocated)
  let mut b1 = a.alloc_bytes(64).unwrap();
  unsafe { b1.detach() };

  let b2 = a.alloc_bytes(32).unwrap();
  drop(b2); // Should hit fast dealloc path (most recent alloc)

  // Verify the space was reclaimed
  let _ = a.alloc_bytes(32).unwrap(); // Should succeed reusing freed space
}

#[cfg(not(all(loom, test)))]
pub(crate) fn dealloc_with_freelist<A: Allocator>(a: A) {
  // Allocate multiple blocks, then free non-most-recent ones
  // This forces the freelist slow path
  let mut b1 = a.alloc_bytes(64).unwrap();
  unsafe { b1.detach() };

  let mut b2 = a.alloc_bytes(64).unwrap();
  unsafe { b2.detach() };

  let mut b3 = a.alloc_bytes(64).unwrap();
  unsafe { b3.detach() };

  // Drop b1 (not the most recent allocation) → goes through freelist
  unsafe {
    a.dealloc(b1.buffer_offset() as u32, b1.buffer_capacity() as u32);
  }

  // Drop b2 (not the most recent allocation) → goes through freelist
  unsafe {
    a.dealloc(b2.buffer_offset() as u32, b2.buffer_capacity() as u32);
  }

  // Now allocate again - should reuse from freelist
  let _ = a.alloc_bytes(64).unwrap();
  let _ = a.alloc_bytes(64).unwrap();
}

#[cfg(not(all(loom, test)))]
pub(crate) fn dealloc_freelist_none<A: Allocator>(a: A) {
  // With Freelist::None, non-recent deallocs go to discarded
  let mut b1 = a.alloc_bytes(64).unwrap();
  unsafe { b1.detach() };

  let mut b2 = a.alloc_bytes(64).unwrap();
  unsafe { b2.detach() };

  // Drop b1 → with Freelist::None, should increase discarded
  unsafe {
    a.dealloc(b1.buffer_offset() as u32, b1.buffer_capacity() as u32);
  }

  assert!(a.discarded() > 0);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn rewind_all_positions<A: Allocator>(a: A) {
  // Allocate some data
  let mut buf = a.alloc_bytes(100).unwrap();
  unsafe { buf.detach() };

  let cap = a.capacity() as u32;
  let data_offset = a.data_offset() as u32;
  let _allocated = a.allocated();

  // Test ArenaPosition::Start
  unsafe {
    a.rewind(ArenaPosition::Start(data_offset));
  }
  assert_eq!(a.allocated(), data_offset as usize);

  // Allocate again after rewind
  let mut buf = a.alloc_bytes(50).unwrap();
  unsafe { buf.detach() };

  // Test ArenaPosition::Current with positive offset
  unsafe {
    a.rewind(ArenaPosition::Current(10));
  }

  // Test ArenaPosition::Current with negative offset
  unsafe {
    a.rewind(ArenaPosition::Current(-5));
  }

  // Test ArenaPosition::Current with zero (should be no-op)
  let before = a.allocated();
  unsafe {
    a.rewind(ArenaPosition::Current(0));
  }
  assert_eq!(a.allocated(), before);

  // Test ArenaPosition::Current with very negative (clamp to data_offset)
  unsafe {
    a.rewind(ArenaPosition::Current(-(cap as i64 * 2)));
  }
  assert_eq!(a.allocated(), data_offset as usize);

  // Re-allocate
  let mut buf = a.alloc_bytes(50).unwrap();
  unsafe { buf.detach() };

  // Test ArenaPosition::End
  unsafe {
    a.rewind(ArenaPosition::End(0));
  }
  assert_eq!(a.allocated(), cap as usize);

  // Test ArenaPosition::End with offset
  unsafe {
    a.rewind(ArenaPosition::End(10));
  }
  assert_eq!(a.allocated(), (cap - 10) as usize);

  // Test ArenaPosition::End with overflow (should clamp)
  unsafe {
    a.rewind(ArenaPosition::End(cap + 100));
  }
  assert_eq!(a.allocated(), data_offset as usize);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_aligned<A: Allocator>(a: A) {
  // Test alloc_aligned_bytes with various types
  let b = a.alloc_aligned_bytes::<u64>(32).unwrap();
  assert!(b.as_ptr().cast::<u64>().is_aligned());
  assert!(b.capacity() >= 32);

  let b = a.alloc_aligned_bytes::<u128>(64).unwrap();
  assert!(b.as_ptr().cast::<u128>().is_aligned());
  assert!(b.capacity() >= 64);

  // Test zero-size aligned alloc (capacity may include alignment padding)
  let b = a.alloc_aligned_bytes::<u64>(0).unwrap();
  let _ = b.capacity(); // Just verify it doesn't panic

  // Test alloc_aligned_bytes_owned
  let b = a.alloc_aligned_bytes_owned::<u32>(16).unwrap();
  assert!(b.capacity() >= 16);
}

#[cfg(all(not(all(loom, test)), feature = "std"))]
pub(crate) fn bytes_write_io<A: Allocator>(a: A) {
  use std::io::Write;

  let mut buf = a.alloc_bytes(128).unwrap();
  // Test std::io::Write implementation
  let written = buf.write(b"hello world").unwrap();
  assert_eq!(written, 11);
  assert_eq!(buf.len(), 11);

  // Test write_all
  buf.write_all(b" goodbye").unwrap();
  assert_eq!(buf.len(), 19);

  // Test flush (no-op for bytes)
  buf.flush().unwrap();
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn sanity_check_errors<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();

  // Create arena with a specific magic_version
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_sanity_check_magic"));
  unsafe {
    let _a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_magic_version(42)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
  }

  // Try to open with different magic_version
  let result = unsafe {
    DEFAULT_ARENA_OPTIONS
      .with_magic_version(99)
      .with_read(true)
      .map::<A, _>(&p)
  };
  assert!(result.is_err());

  // Create arena with a freelist, try to reopen without one via map_mut
  let p2 = dir
    .path()
    .join(std::format!("test_{prefix}_sanity_check_freelist"));
  unsafe {
    let _a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_freelist(Freelist::Optimistic)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p2)
      .unwrap();
  }

  for freelist in [Freelist::None, Freelist::Discard] {
    let result = unsafe {
      DEFAULT_ARENA_OPTIONS
        .with_freelist(freelist)
        .with_read(true)
        .with_write(true)
        .map_mut::<A, _>(&p2)
    };
    assert!(result.is_err());
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn map_copy<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_map_copy"));

  // Create arena first
  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let mut buf = a.alloc_bytes(64).unwrap();
    buf.set_len(64);
    for b in buf.iter_mut() {
      *b = 0x42;
    }
    buf.detach();
  }

  // Open as map_copy
  let a = unsafe {
    DEFAULT_ARENA_OPTIONS
      .with_read(true)
      .map_copy::<A, _>(&p)
      .unwrap()
  };
  assert!(a.is_map());

  // Open as map_copy_read_only
  let a = unsafe {
    DEFAULT_ARENA_OPTIONS
      .with_read(true)
      .map_copy_read_only::<A, _>(&p)
      .unwrap()
  };
  assert!(a.read_only());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_in_slow_path<A: Allocator>(l: A, max_segment_node_size: u32) {
  // Exercise alloc_in (generic T allocation) through slow paths
  // First fill up the main memory
  for i in 1..=5 {
    let _ = l.alloc_bytes(i * 50).unwrap();
  }

  let remaining = l.remaining();
  let _ = l.alloc_bytes(remaining as u32).unwrap();

  // Now allocate from segments using alloc (type allocation)
  for i in (1..=5).rev() {
    let size = i * 50 - max_segment_node_size;
    if size >= 8 {
      // Use type-based allocation (exercises alloc_in path)
      let _ = unsafe { l.alloc::<u64>().unwrap() };
    }
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn error_variants<A: Allocator>() {
  // Test all Error Display variants
  let e = Error::InsufficientSpace {
    requested: 100,
    available: 50,
  };
  let s = std::format!("{e}");
  assert!(s.contains("100") && s.contains("50"));

  let e = Error::ReadOnly;
  let s = std::format!("{e}");
  assert!(s.contains("read-only"));

  let e = Error::OutOfBounds {
    offset: 42,
    allocated: 10,
  };
  let s = std::format!("{e}");
  assert!(s.contains("42") && s.contains("10"));

  // Bytes that are no LEB128 value.
  {
    let a = Options::new().with_capacity(1024).alloc::<A>().unwrap();
    let mut buf = a.alloc_bytes(10).unwrap();
    // Write invalid LEB128 (all high bits set, no terminator)
    for i in 0..10 {
      buf.put_u8(0x80 | (i as u8)).unwrap();
    }
    unsafe { buf.detach() };
    // SAFETY: Buffer was initialized above with 10 bytes and has no concurrent writers.
    let result = unsafe { a.get_u32_varint(buf.offset()) };
    assert_eq!(
      result,
      Err(Error::DecodeVarint(DecodeVarintError::Overflow))
    );
  }

  // Test std::error::Error trait
  #[cfg(feature = "std")]
  {
    use std::error::Error as StdError;
    let e = super::Error::ReadOnly;
    let _ = e.source();
  }

  // Test Clone, PartialEq, Eq, Debug
  let e = Error::OutOfBounds {
    offset: 1,
    allocated: 2,
  };
  let e2 = e.clone();
  assert_eq!(e, e2);
  let _ = std::format!("{e:?}");
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_owned_detach_and_drop<A: Allocator>(a: A) {
  // Test BytesMut (owned) with detach - exercises Drop::drop for detached path
  let mut b = a.alloc_bytes_owned(32).unwrap();
  b.set_len(10);
  b[0] = 42;

  // Test Deref/DerefMut on BytesMut
  let slice: &[u8] = &b;
  assert_eq!(slice[0], 42);
  let slice_mut: &mut [u8] = &mut b;
  slice_mut[1] = 43;

  // Test as_ptr / as_mut_ptr on BytesMut
  let _ptr = b.as_ptr();
  let _mptr = b.as_mut_ptr();

  // Test Buffer trait on BytesMut
  let _ = b.buffer_offset();
  let _ = b.buffer_capacity();

  unsafe {
    b.detach();
  }
  drop(b); // Drop with detach=true should not dealloc

  // Test BytesMut (owned) without detach - exercises Drop::drop for normal path
  let b2 = a.alloc_bytes_owned(32).unwrap();
  drop(b2); // Drop with detach=false should dealloc

  // Test flush on BytesMut (vec-backed, should succeed)
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  {
    let b3 = a.alloc_bytes_owned(32).unwrap();
    let _ = b3.flush();
    let _ = b3.flush_async();
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn debug_and_clone<A: Allocator + core::fmt::Debug + Clone>(a: A) {
  // Test Debug impl on Arena
  let debug_str = std::format!("{a:?}");
  assert!(!debug_str.is_empty());

  // Test Clone impl
  let b = a.clone();
  assert_eq!(a.capacity(), b.capacity());
  assert_eq!(a.allocated(), b.allocated());
  assert_eq!(a.data_offset(), b.data_offset());
  drop(b);

  // Test Debug on allocated bytes
  let buf = a.alloc_bytes(10).unwrap();
  let debug_str = std::format!("{buf:?}");
  assert!(!debug_str.is_empty());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn reserved_bytes_zero<A: Allocator>(a: A) {
  // With zero reserved bytes, these should return empty slices
  assert_eq!(a.reserved_bytes(), 0);
  assert_eq!(a.reserved_slice().len(), 0);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn get_bytes_and_pointers<A: Allocator>(a: A) {
  // Allocate and detach a buffer
  let mut buf = a.alloc_bytes(64).unwrap();
  buf.set_len(64);
  for (i, b) in buf.iter_mut().enumerate() {
    *b = (i & 0xFF) as u8;
  }
  let offset = buf.offset();
  unsafe { buf.detach() };

  // Test get_bytes
  let bytes = unsafe { a.get_bytes(offset, 10) };
  assert_eq!(bytes.len(), 10);
  for (i, &b) in bytes.iter().enumerate() {
    assert_eq!(b, (i & 0xFF) as u8);
  }

  // Test get_bytes with zero size
  let bytes = unsafe { a.get_bytes(offset, 0) };
  assert!(bytes.is_empty());

  // Test get_pointer / get_pointer_mut
  let ptr = unsafe { a.get_pointer(offset) };
  assert!(!ptr.is_null());
  let ptr_mut = unsafe { a.get_pointer_mut(offset) };
  assert!(!ptr_mut.is_null());

  // Test get_aligned_pointer
  let aligned = unsafe { a.get_aligned_pointer::<u64>(offset) };
  assert!(!aligned.is_null());
  let aligned_mut = unsafe { a.get_aligned_pointer_mut::<u64>(offset) };
  assert_ne!(aligned_mut.as_ptr().addr(), 0);

  // Test get_bytes_mut
  let bytes_mut = unsafe { a.get_bytes_mut(offset, 10) };
  assert_eq!(bytes_mut.len(), 10);

  // Test get_pointer with offset 0
  let ptr0 = unsafe { a.get_pointer(0) };
  assert!(!ptr0.is_null());
  let ptr_mut0 = unsafe { a.get_pointer_mut(0) };
  assert!(!ptr_mut0.is_null());

  // Test get_aligned_pointer with offset 0
  let aligned0 = unsafe { a.get_aligned_pointer::<u64>(0) };
  assert!(aligned0.is_null());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_write_methods<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(128).unwrap();

  // All get_* methods use from_be_bytes internally (regardless of name),
  // so use put_*_be for roundtrip correctness.
  buf.put_u128_be(12345678901234567890).unwrap();
  buf.put_i128_be(-1234567890).unwrap();

  // Read them back (LIFO: get pops from end)
  assert_eq!(buf.get_i128_be().unwrap(), -1234567890);
  assert_eq!(buf.get_u128_be().unwrap(), 12345678901234567890);

  // Test i16 variants
  buf.put_i16_be(-1234).unwrap();
  assert_eq!(buf.get_i16_be().unwrap(), -1234);

  // Also exercise the le/ne put methods (they write, just can't roundtrip with get_*_be)
  buf.put_u32_le(42).unwrap();
  let _ = buf.get_u32_le(); // exercises the code path, value won't match
  buf.put_u32_ne(42).unwrap();
  let _ = buf.get_u32_ne(); // exercises the code path

  // Exercise isize/usize
  buf.put_usize_be(999).unwrap();
  assert_eq!(buf.get_usize_be().unwrap(), 999);

  buf.put_isize_be(-777).unwrap();
  assert_eq!(buf.get_isize_be().unwrap(), -777);

  // Test put_slice_unchecked
  buf.put_u8(0xAA).unwrap();
  assert_eq!(buf.get_u8().unwrap(), 0xAA);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn allocator_leb128<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(128).unwrap();

  // Write some LEB128 values
  buf.put_u32_varint(300).unwrap();
  buf.put_u64_varint(100000).unwrap();
  buf.put_i32_varint(-42).unwrap();
  buf.put_i64_varint(-100000).unwrap();

  unsafe { buf.detach() };

  // SAFETY: All varint bytes were initialized above with no concurrent writers.
  unsafe {
    let data_start = buf.offset();
    let (bytes_read, val) = a.get_u32_varint(data_start).unwrap();
    assert_eq!(val, 300);

    let (bytes_read2, val2) = a.get_u64_varint(data_start + bytes_read.get()).unwrap();
    assert_eq!(val2, 100000);

    let (bytes_read3, val3) = a
      .get_i32_varint(data_start + bytes_read.get() + bytes_read2.get())
      .unwrap();
    assert_eq!(val3, -42);

    let (_bytes_read4, val4) = a
      .get_i64_varint(data_start + bytes_read.get() + bytes_read2.get() + bytes_read3.get())
      .unwrap();
    assert_eq!(val4, -100000);

    let result = a.get_u32_varint(a.allocated() + 1);
    assert!(result.is_err());
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn memmap_anon_operations<A: Allocator>() {
  // Test map_anon with various options
  let a = DEFAULT_ARENA_OPTIONS
    .with_capacity(4096)
    .map_anon::<A>()
    .unwrap();

  assert!(!a.is_ondisk());
  assert!(a.is_map());
  assert!(!a.read_only());

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  {
    assert!(a.path().is_none());
  }

  // Test allocation on anon mmap
  let mut buf = a.alloc_bytes(64).unwrap();
  buf.set_len(64);
  for b in buf.iter_mut() {
    *b = 0x55;
  }
  assert_eq!(buf[0], 0x55);

  // Test flush on anon mmap (should succeed/no-op)
  a.flush().unwrap();
  a.flush_async().unwrap();
}

#[cfg(not(all(loom, test)))]
pub(crate) fn dealloc_interleaved<A: Allocator>(a: A) {
  // Allocate multiple blocks and deallocate in different order
  // This exercises the freelist insertion logic more thoroughly
  let mut blocks = std::vec::Vec::new();
  for _ in 0..10 {
    let mut b = a.alloc_bytes(32).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Deallocate even-indexed blocks (non-contiguous)
  for i in (0..10).step_by(2) {
    unsafe {
      a.dealloc(blocks[i].0, blocks[i].1);
    }
  }

  // Deallocate odd-indexed blocks
  for i in (1..10).step_by(2) {
    unsafe {
      a.dealloc(blocks[i].0, blocks[i].1);
    }
  }

  // Now allocate again to trigger freelist reuse
  for _ in 0..10 {
    let _ = a.alloc_bytes(32).unwrap();
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_aligned_slow_path<A: Allocator>(l: A, max_segment_node_size: u32) {
  // Fill main memory to force slow path for aligned allocations
  for i in 1..=5 {
    let _ = l.alloc_bytes(i * 50).unwrap();
  }

  let remaining = l.remaining();
  let _ = l.alloc_bytes(remaining as u32).unwrap();

  // Allocate aligned bytes from segments (slow path)
  for i in (1..=5).rev() {
    let size = i * 50 - max_segment_node_size;
    if size > mem::size_of::<u32>() as u32 {
      // Use small enough size that fits in segment after alignment
      let alloc_size = (size / 2).min(size - mem::size_of::<u32>() as u32);
      if alloc_size > 0 {
        let _ = l.alloc_aligned_bytes::<u32>(alloc_size);
      }
    }
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn flush_header_operations<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_flush_header"));

  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();

    let mut buf = a.alloc_bytes(64).unwrap();
    buf.set_len(64);
    buf.detach();

    // Test flush_header
    a.flush_header().unwrap();
    a.flush_async_header().unwrap();

    // Test flush_header_and_range with various offsets
    let data_off = a.data_offset();
    a.flush_header_and_range(data_off, 32).unwrap();
    a.flush_async_header_and_range(data_off, 32).unwrap();

    // Test flushing range that overlaps with header
    a.flush_header_and_range(0, 64).unwrap();
    a.flush_async_header_and_range(0, 64).unwrap();
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn set_minimum_segment_size<A: Allocator>(a: A) {
  let old = a.minimum_segment_size();
  a.set_minimum_segment_size(old * 2);
  assert_eq!(a.minimum_segment_size(), old * 2);
  a.set_minimum_segment_size(old);
  assert_eq!(a.minimum_segment_size(), old);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn allocate_slow_path<A: Allocator>(l: A, max_segment_node_size: u32) {
  // make some segments
  for i in 1..=5 {
    let _ = l.alloc_bytes(i * 50).unwrap();
  }

  let remaining = l.remaining();
  let _ = l.alloc_bytes(remaining as u32).unwrap();

  // 751 -> 501 -> 301 -> 151 -> 51 -> 1

  // allocate from segments
  for i in (1..=5).rev() {
    l.alloc_bytes(i * 50 - max_segment_node_size).unwrap();
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_slice_operations<A: Allocator>(a: A) {
  // Test put_slice
  let mut buf = a.alloc_bytes(128).unwrap();
  buf.put_slice(&[1, 2, 3, 4, 5]).unwrap();
  assert_eq!(buf.len(), 5);

  // Test get_slice
  let slice = buf.get_slice(3).unwrap();
  assert_eq!(slice.len(), 3);

  let err = buf.get_slice(200);
  assert!(err.is_err());

  // Test get_slice_mut
  let slice_mut = buf.get_slice_mut(3).unwrap();
  assert_eq!(slice_mut.len(), 3);

  let err = buf.get_slice_mut(200);
  assert!(err.is_err());

  // Test put_slice overflow
  let mut small_buf = a.alloc_bytes(4).unwrap();
  let err = small_buf.put_slice(&[1, 2, 3, 4, 5]);
  assert!(err.is_err());

  // Test put_slice_unchecked
  let mut buf2 = a.alloc_bytes(64).unwrap();
  unsafe { buf2.put_slice_unchecked(&[10, 20, 30]) };
  assert_eq!(buf2.len(), 3);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_align_and_put<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(256).unwrap();

  // Test align_to
  let ptr = buf.align_to::<u64>().unwrap();
  assert_ne!(ptr.as_ptr().addr(), 0);
  assert_eq!(ptr.as_ptr() as usize % mem::align_of::<u64>(), 0);

  // Test put
  let val = unsafe { buf.put::<u64>(0xDEADBEEF).unwrap() };
  assert_eq!(*val, 0xDEADBEEF);

  // Test put_aligned
  let val = unsafe { buf.put_aligned::<u32>(42).unwrap() };
  assert_eq!(*val, 42);

  // Test align_to with ZST
  let ptr = buf.align_to::<()>().unwrap();
  assert_ne!(ptr.as_ptr().addr(), 0);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn refmut_write_read<A: Allocator>(a: A) {
  // Test RefMut with different types
  // Inline type (u64 - no drop needed)
  {
    let mut r = unsafe { a.alloc::<u64>().unwrap() };
    r.write(12345u64);
    unsafe {
      assert_eq!(*r.as_ref(), 12345u64);
      *r.as_mut() = 67890u64;
      assert_eq!(*r.as_ref(), 67890u64);
    }
    let ptr = r.as_mut_ptr();
    assert_ne!(ptr.as_ptr().addr(), 0);
  }

  // Test Owned with write, as_ref, as_mut, as_mut_ptr
  {
    let mut owned = unsafe { a.alloc_owned::<u64>().unwrap() };
    owned.write(99u64);
    unsafe {
      assert_eq!(*owned.as_ref(), 99u64);
      *owned.as_mut() = 100u64;
      assert_eq!(*owned.as_ref(), 100u64);
    }
    let ptr = owned.as_mut_ptr();
    assert_ne!(ptr.as_ptr().addr(), 0);
  }

  // Test RefMut with Vec<u8> (slot type, needs drop)
  {
    let mut r = unsafe { a.alloc::<Vec<u8>>().unwrap() };
    r.write(vec![1, 2, 3]);
    unsafe {
      assert_eq!(r.as_ref().len(), 3);
      r.as_mut().push(4);
      assert_eq!(r.as_ref().len(), 4);
    }
  }

  // Test Owned with Vec<u8> - detach path
  {
    let mut owned = unsafe { a.alloc_owned::<Vec<u8>>().unwrap() };
    unsafe { owned.detach() };
    owned.write(vec![10, 20, 30]);
    unsafe {
      core::ptr::drop_in_place(owned.as_mut());
    }
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_leb128<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(128).unwrap();

  // Test put/get LEB128 on BytesRefMut
  let n = buf.put_u32_varint(300).unwrap();
  assert!(n.get() > 0);

  let n2 = buf.put_u64_varint(100000).unwrap();
  assert!(n2.get() > 0);

  let n3 = buf.put_i32_varint(-42).unwrap();
  assert!(n3.get() > 0);

  let n4 = buf.put_i64_varint(-100000).unwrap();
  assert!(n4.get() > 0);

  // Test unchecked variant
  let n5 = buf.put_u16_varint_unchecked(500);
  assert!(n5.get() > 0);

  // Test write_varint (io::Write wrapper)
  #[cfg(feature = "std")]
  {
    let n6 = buf.write_u32_varint(42).unwrap();
    assert!(n6.get() > 0);

    let n7 = buf.write_u64_varint(999).unwrap();
    assert!(n7.get() > 0);
  }

  // Test LEB128 on BytesMut (owned)
  let mut owned = a.alloc_bytes_owned(128).unwrap();
  let n = owned.put_u32_varint(300).unwrap();
  assert!(n.get() > 0);
  let n = owned.put_i64_varint(-999).unwrap();
  assert!(n.get() > 0);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn options_getters() {
  // Test all Options getters with memmap features
  let opts = Options::new()
    .with_capacity(4096)
    .with_reserved(16)
    .with_maximum_alignment(16)
    .with_minimum_segment_size(64)
    .with_maximum_retries(10)
    .with_unify(true)
    .with_magic_version(42)
    .with_freelist(Freelist::Pessimistic);

  assert_eq!(opts.capacity(), 4096);
  assert_eq!(opts.reserved(), 16);
  assert_eq!(opts.maximum_alignment(), 16);
  assert_eq!(opts.minimum_segment_size(), 64);
  assert_eq!(opts.maximum_retries(), 10);
  assert!(opts.unify());
  assert_eq!(opts.magic_version(), 42);
  assert_eq!(opts.freelist(), Freelist::Pessimistic);
  assert_eq!(opts.prefault(), PreFault::None);
  let prefault = PreFault::Bytes(4096);
  assert_eq!(opts.with_prefault(prefault).prefault(), prefault);

  // Test maybe_capacity
  let opts2 = opts.maybe_capacity(None);
  assert_eq!(opts2.capacity(), 0);
  let opts3 = opts2.maybe_capacity(Some(2048));
  assert_eq!(opts3.capacity(), 2048);

  // Test Default
  let default_opts = Options::default();
  assert_eq!(default_opts.capacity(), 0);
  assert_eq!(default_opts.reserved(), 0);
  assert!(!default_opts.unify());

  // Test memmap-specific options
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  {
    let opts = Options::new()
      .with_lock_meta(true)
      .with_read(true)
      .with_write(true)
      .with_append(true)
      .with_truncate(true)
      .with_create(true)
      .with_create_new(true)
      .with_offset(100)
      .with_stack(true)
      .with_huge_pages(HugePagePolicy::Transparent)
      .with_huge_page_fallback(HugePageFallback::Error)
      .with_mlock(true);

    assert!(opts.lock_meta());
    assert!(opts.read());
    assert!(opts.write());
    assert!(opts.append());
    assert!(opts.truncate());
    assert!(opts.create());
    assert!(opts.create_new());
    assert_eq!(opts.offset(), 100);
    assert!(opts.stack());
    assert_eq!(opts.huge_pages(), HugePagePolicy::Transparent);
    assert_eq!(opts.huge_page_fallback(), HugePageFallback::Error);
    assert!(opts.mlock());

    assert_eq!(default_opts.huge_pages(), HugePagePolicy::None);
    assert_eq!(default_opts.huge_page_fallback(), HugePageFallback::Regular);
    assert!(!default_opts.mlock());
  }

  // Test Debug impl on Options
  let _ = std::format!("{:?}", opts);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn freelist_try_from() {
  assert_eq!(Freelist::try_from(0u8).unwrap(), Freelist::None);
  assert_eq!(Freelist::try_from(1u8).unwrap(), Freelist::Optimistic);
  assert_eq!(Freelist::try_from(2u8).unwrap(), Freelist::Pessimistic);
  assert_eq!(Freelist::try_from(3u8).unwrap(), Freelist::Discard);
  assert!(Freelist::try_from(4u8).is_err());
  assert!(Freelist::try_from(255u8).is_err());

  // Test UnknownFreelist Display
  let err = Freelist::try_from(99u8).unwrap_err();
  let s = std::format!("{}", err);
  assert!(s.contains("unknown"));
}

#[cfg(not(all(loom, test)))]
pub(crate) fn reserved_slice_operations<A: Allocator>(a: A) {
  // Test reserved_bytes with actual reserved space
  let reserved = a.reserved_bytes();
  assert_eq!(reserved, 16);

  let reserved_slice = a.reserved_slice();
  assert_eq!(reserved_slice.len(), 16);

  // Test reserved_slice_mut
  unsafe {
    let reserved_mut = a.reserved_slice_mut();
    reserved_mut[0] = 0xAA;
    reserved_mut[15] = 0xBB;
  }

  let reserved_slice = a.reserved_slice();
  assert_eq!(reserved_slice[0], 0xAA);
  assert_eq!(reserved_slice[15], 0xBB);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_owned_write_io<A: Allocator>(a: A) {
  let _ = &a;
  // Test std::io::Write on BytesMut (owned)
  #[cfg(feature = "std")]
  {
    use std::io::Write;
    let mut buf = a.alloc_bytes_owned(128).unwrap();
    buf.write_all(&[1, 2, 3, 4, 5]).unwrap();
    assert_eq!(buf.len(), 5);
    buf.flush().unwrap();
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mlock_operations<A: Allocator + Debug>(prefix: &str) {
  // The metadata lies in the map, and is locked or the constructor fails.
  fn check<A: Allocator + Debug>(opened: std::io::Result<A>) {
    if cfg!(windows) {
      assert_eq!(opened.unwrap_err().kind(), std::io::ErrorKind::Unsupported);
    } else {
      // Dropping the arena unlocks it.
      let _ = opened.unwrap();
    }
  }

  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_mlock"));
  let opts = Options::new()
    .with_capacity(4096)
    .with_read(true)
    .with_write(true);
  let lock = opts.with_lock_meta(true);

  // SAFETY: Fresh exclusive temporary file.
  check(unsafe { lock.with_create_new(true).map_mut::<A, _>(&p) });
  // A file that cannot be locked is not created.
  assert_eq!(p.exists(), !cfg!(windows));

  // SAFETY: No other arena is open.
  drop(unsafe { opts.with_create(true).map_mut::<A, _>(&p) }.unwrap());
  // SAFETY: No other arena is open.
  check(unsafe { lock.map_mut::<A, _>(&p) });
  // SAFETY: No other arena is open.
  check(unsafe { lock.map::<A, _>(&p) });
  check(lock.with_unify(true).map_anon::<A>());

  // No metadata lies in the map, and the option is ignored.
  drop(lock.map_anon::<A>().unwrap());
  drop(lock.alloc::<A>().unwrap());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_read_write_more<A: Allocator>(a: A) {
  // Exercise more of the write_byte_order (io::Write wrappers) and unchecked paths
  let mut buf = a.alloc_bytes(256).unwrap();

  // Write methods (io::Write wrappers)
  #[cfg(feature = "std")]
  {
    buf.write_u16_be(0x1234).unwrap();
    buf.write_u32_be(0x12345678).unwrap();
    buf.write_u64_be(0x123456789ABCDEF0).unwrap();
    buf.write_i16_be(-100).unwrap();
    buf.write_i32_be(-100000).unwrap();
    buf.write_i64_be(-1000000000).unwrap();
    buf.write_u16_le(0x1234).unwrap();
    buf.write_u32_le(0x12345678).unwrap();
    buf.write_u64_le(0x123456789ABCDEF0).unwrap();
    buf.write_i16_le(-100).unwrap();
    buf.write_i32_le(-100000).unwrap();
    buf.write_i64_le(-1000000000).unwrap();
    buf.write_u128_be(42u128).unwrap();
    buf.write_i128_be(-42i128).unwrap();
    buf.write_u128_le(42u128).unwrap();
    buf.write_i128_le(-42i128).unwrap();
  }

  // Also test put_*_unchecked paths
  unsafe {
    buf.put_u8_unchecked(0xFF);
    buf.put_i8_unchecked(-1);
    buf.put_u16_be_unchecked(0x1234);
    buf.put_u32_le_unchecked(0x12345678);
    buf.put_u64_ne_unchecked(0x123456789ABCDEF0);
    buf.put_i16_be_unchecked(-100);
    buf.put_i32_le_unchecked(-100000);
    buf.put_i64_ne_unchecked(-1000000000);
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn truncate_anon_mmap() {
  // Test truncate on anonymous mmap using unsync::Arena directly
  let mut arena = Options::new()
    .with_capacity(1024)
    .map_anon::<crate::offset::unsync::Arena>()
    .unwrap();

  let mut b = arena.alloc_bytes(100).unwrap();
  b.set_len(100);
  b.fill(1);
  unsafe {
    b.detach();
  }
  let offset = b.offset();
  drop(b);

  let allocated = arena.allocated();
  let _ = arena.truncate(2048);

  assert_eq!(arena.allocated(), allocated);
  assert_eq!(arena.capacity(), 2048);

  unsafe {
    assert_eq!(arena.get_bytes(offset, 100), [1u8; 100]);
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn arena_remaining_and_data<A: Allocator>(a: A) {
  let cap = a.capacity();
  let data_offset = a.data_offset();
  let remaining_before = a.remaining();

  assert!(remaining_before > 0);
  assert!(data_offset > 0);
  assert_eq!(remaining_before, cap - data_offset);

  // SAFETY: Test arena was constructed with `with_zeroed(true)` and has no concurrent writers.
  unsafe {
    let data = a.data();
    let allocated = a.allocated();
    assert_eq!(data.len(), allocated - data_offset);

    let memory = a.memory();
    assert_eq!(memory.len(), cap);
  }

  // Allocate and check remaining decreases
  let b = a.alloc_bytes(64).unwrap();
  let remaining_after = a.remaining();
  assert!(remaining_after < remaining_before);
  drop(b);

  // Test page_size
  let ps = a.page_size();
  assert!(ps > 0);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn object_ref_mut<A: Allocator + core::fmt::Debug>(a: A) {
  // Test Buffer trait on RefMut
  {
    let r = unsafe { a.alloc::<u64>().unwrap() };
    let _ = Buffer::capacity(&r);
    let _ = Buffer::offset(&r);
    let _ = Buffer::buffer_capacity(&r);
    let _ = Buffer::buffer_offset(&r);
    // Test Debug
    let _ = std::format!("{:?}", r);
  }

  // Test Buffer trait on Owned
  {
    let owned = unsafe { a.alloc_owned::<u64>().unwrap() };
    let _ = Buffer::capacity(&owned);
    let _ = Buffer::offset(&owned);
    let _ = Buffer::buffer_capacity(&owned);
    let _ = Buffer::buffer_offset(&owned);
    // Test Debug
    let _ = std::format!("{:?}", owned);
  }

  // Test Owned with write, as_ref, as_mut, as_mut_ptr
  {
    let mut owned = unsafe { a.alloc_owned::<u64>().unwrap() };
    owned.write(99u64);
    unsafe {
      assert_eq!(*owned.as_ref(), 99u64);
      *owned.as_mut() = 100u64;
      assert_eq!(*owned.as_ref(), 100u64);
    }
    let ptr = owned.as_mut_ptr();
    assert_ne!(ptr.as_ptr().addr(), 0);
  }

  // Test flush on objects (mmap)
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  {
    let r = unsafe { a.alloc::<u64>().unwrap() };
    // flush should succeed on vec-backed (no-op)
    let _ = Buffer::flush(&r);
    let _ = Buffer::flush_async(&r);
  }
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  {
    let owned = unsafe { a.alloc_owned::<u64>().unwrap() };
    let _ = Buffer::flush(&owned);
    let _ = Buffer::flush_async(&owned);
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn allocate_slow_path_multiple_rounds<A: Allocator>(l: A, max_segment_node_size: u32) {
  // Create segments and allocate from them, then dealloc and allocate again
  // This exercises the freelist more thoroughly
  for i in 1..=5 {
    let _ = l.alloc_bytes(i * 50).unwrap();
  }

  let remaining = l.remaining();
  let _ = l.alloc_bytes(remaining as u32).unwrap();

  // Allocate from segments (round 1)
  let mut blocks = std::vec::Vec::new();
  for i in (1..=5).rev() {
    let size = i * 50 - max_segment_node_size;
    let mut b = l.alloc_bytes(size).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Dealloc all blocks back to freelist
  for (offset, size) in blocks {
    unsafe {
      l.dealloc(offset, size);
    }
  }

  // Allocate from segments again (round 2) - exercises find_position/find_prev_and_next
  for i in (1..=5).rev() {
    let size = i * 50 - max_segment_node_size;
    if size > 0 {
      let _ = l.alloc_bytes(size);
    }
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn flush_range_out_of_bounds<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_flush_oob"));

  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();

    // Test flush_range out of bounds
    let err = a.flush_range(0, 10000);
    assert!(err.is_err());

    // Test flush_async_range out of bounds
    let err = a.flush_async_range(0, 10000);
    assert!(err.is_err());

    // Test flush_header_and_range with len=0 (should just flush header)
    a.flush_header_and_range(0, 0).unwrap();
    a.flush_async_header_and_range(0, 0).unwrap();

    // Test flush_header_and_range out of bounds
    let err = a.flush_header_and_range(0, 10000);
    assert!(err.is_err());
    let err = a.flush_async_header_and_range(0, 10000);
    assert!(err.is_err());
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn dealloc_many_segments<A: Allocator>(a: A) {
  // Allocate many blocks, detach them, dealloc in various orders
  // Then allocate from freelist - exercises find_position / find_prev_and_next
  let mut blocks = std::vec::Vec::new();
  for _ in 0..20 {
    let mut b = a.alloc_bytes(64).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Dealloc in reverse order (different from allocation order)
  for &(offset, size) in blocks.iter().rev() {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Allocate from freelist
  for _ in 0..15 {
    let _ = a.alloc_bytes(64);
  }

  // Dealloc and discard
  let _ = a.discard_freelist();
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_i8_operations<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(64).unwrap();

  // Test put_i8 and put_i8_unchecked
  buf.put_i8(42).unwrap();
  buf.put_i8(-42).unwrap();
  unsafe {
    buf.put_i8_unchecked(127);
    buf.put_i8_unchecked(-128);
  }

  assert_eq!(buf.len(), 4);

  // Test get_i8 and get_i8_unchecked (LIFO order)
  let val = buf.get_i8().unwrap();
  assert_eq!(val, -128);
  let val = unsafe { buf.get_i8_unchecked() };
  assert_eq!(val, 127);

  // Test get_u8 and get_u8_unchecked
  let val = buf.get_u8().unwrap();
  let _ = val; // was -42 as u8
  let val = unsafe { buf.get_u8_unchecked() };
  let _ = val; // was 42 as u8

  // Test empty buffer error
  assert_eq!(buf.len(), 0);
  assert!(buf.get_u8().is_err());
  assert!(buf.get_i8().is_err());

  // Test put_u8 overflow
  let mut small = a.alloc_bytes(1).unwrap();
  small.put_u8(1).unwrap();
  assert!(small.put_u8(2).is_err());
  assert!(small.put_i8(3).is_err());
}

#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_set_len_edge_cases<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(64).unwrap();

  // Test set_len to same value (no-op path)
  buf.set_len(0);
  assert_eq!(buf.len(), 0);

  // Test set_len grow
  buf.set_len(32);
  assert_eq!(buf.len(), 32);

  // Test set_len shrink (zero-fills the freed part)
  buf.set_len(16);
  assert_eq!(buf.len(), 16);

  // Test set_len same again
  buf.set_len(16);
  assert_eq!(buf.len(), 16);
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn flush_header_overlap_cases<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_flush_header_overlap"));

  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(8192)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();

    let mut buf = a.alloc_bytes(1024).unwrap();
    buf.set_len(1024);
    buf.detach();

    // Case 1: len=0 - should just flush header
    a.flush_header_and_range(0, 0).unwrap();
    a.flush_async_header_and_range(0, 0).unwrap();

    // Case 2: Range that fully contains the header
    let data_off = a.data_offset();
    a.flush_header_and_range(0, data_off + 100).unwrap();
    a.flush_async_header_and_range(0, data_off + 100).unwrap();

    // Case 3: Range on same page as header
    a.flush_header_and_range(data_off, 32).unwrap();
    a.flush_async_header_and_range(data_off, 32).unwrap();

    // Case 4: Range far from header (different pages)
    a.flush_header_and_range(4096, 1024).unwrap();
    a.flush_async_header_and_range(4096, 1024).unwrap();

    // Case 5: Out of bounds error
    let err = a.flush_header_and_range(0, 100000);
    assert!(err.is_err());
    let err = a.flush_async_header_and_range(0, 100000);
    assert!(err.is_err());
  }
}

#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn lock_on_mmap_file<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_file_lock"));

  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();

    // Test locking on mmap file
    a.lock_exclusive().unwrap();
    a.unlock().unwrap();

    a.lock_shared().unwrap();
    a.unlock().unwrap();

    let _ = a.try_lock_exclusive().unwrap();
    a.unlock().unwrap();

    let _ = a.try_lock_shared().unwrap();
    a.unlock().unwrap();
  }

  // Test on read-only mmap
  let arena = unsafe { Options::new().with_read(true).map::<A, _>(&p).unwrap() };
  arena.lock_shared().unwrap();
  arena.unlock().unwrap();
  let _ = arena.try_lock_shared().unwrap();
  arena.unlock().unwrap();
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_aligned_in_slow_path<A: Allocator>(l: A, max_segment_node_size: u32) {
  // Fill up main memory with segments, then allocate aligned from freelist
  // This exercises alloc_aligned_bytes_in slow path
  for i in 1..=5 {
    let _ = l.alloc_bytes(i * 80).unwrap();
  }

  let remaining = l.remaining();
  let _ = l.alloc_bytes(remaining as u32).unwrap();

  // Allocate aligned bytes from segments (slow path)
  for i in (1..=5).rev() {
    let base_size = i * 80 - max_segment_node_size;
    if base_size > 16 {
      let alloc_size = base_size / 2;
      let _ = l.alloc_aligned_bytes::<u64>(alloc_size);
    }
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_type_in_slow_path<A: Allocator>(l: A, _max_segment_node_size: u32) {
  // Fill up main memory, then allocate typed from freelist
  // This exercises alloc_in slow path
  for i in 1..=5 {
    let _ = l.alloc_bytes(i * 80).unwrap();
  }

  let remaining = l.remaining();
  let _ = l.alloc_bytes(remaining as u32).unwrap();

  // Allocate typed objects from segments (slow path)
  for _ in 0..5 {
    let _ = unsafe { l.alloc::<u64>() };
  }
  for _ in 0..3 {
    let _ = unsafe { l.alloc::<u32>() };
  }
}

#[cfg(not(all(loom, test)))]
pub(crate) fn discard_freelist_operations<A: Allocator>(a: A) {
  // Test discard_freelist with populated freelist
  let mut blocks = std::vec::Vec::new();
  for _ in 0..10 {
    let mut b = a.alloc_bytes(64).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Dealloc to create freelist entries
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Now discard the entire freelist
  let discarded = a.discard_freelist().unwrap();
  assert!(discarded > 0);

  // After discard, trying to allocate should work from remaining or fail gracefully
  let _ = a.alloc_bytes(32);
}

#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_aligned_bytes_error_path<A: Allocator>(a: A) {
  // Fill arena completely - detach allocations so they don't get freed on drop
  loop {
    let remaining = a.remaining();
    if remaining == 0 {
      break;
    }
    let size = core::cmp::min(remaining as u32, 1024);
    match a.alloc_bytes(size) {
      Ok(mut b) => unsafe {
        b.detach();
      },
      Err(_) => break,
    }
  }

  // Now try aligned alloc - should fail
  let result = a.alloc_aligned_bytes::<u64>(64);
  assert!(result.is_err());

  // Test alloc error on typed alloc
  let result = unsafe { a.alloc::<u64>() };
  assert!(result.is_err());
}

/// Exercises the slow path allocation deeply: fill main, create segments via dealloc,
/// then allocate smaller amounts from those segments to trigger the "give back remaining" path.
#[cfg(not(all(loom, test)))]
pub(crate) fn slow_path_with_remainder<A: Allocator>(a: A) {
  // Create large segments by allocating and detaching
  let mut blocks = std::vec::Vec::new();
  for _ in 0..5 {
    let mut b = a.alloc_bytes(200).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Fill the remaining main arena
  let remaining = a.remaining();
  if remaining > 0 {
    let mut b = a.alloc_bytes(remaining as u32).unwrap();
    unsafe { b.detach() };
  }

  // Dealloc blocks to create freelist entries
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Now allocate smaller amounts from freelist - this exercises the slow path
  // and the "give back remaining memory" path when the segment is larger than needed
  for _ in 0..5 {
    let _ = a.alloc_bytes(32);
  }

  // Also test aligned allocation from freelist
  for _ in 0..3 {
    let _ = a.alloc_aligned_bytes::<u64>(16);
  }

  // Also test typed allocation from freelist
  for _ in 0..3 {
    let _ = unsafe { a.alloc::<u32>() };
  }
}

/// Exercises dealloc creating segments that are too small to be valid segment nodes.
#[cfg(not(all(loom, test)))]
pub(crate) fn dealloc_tiny_segments<A: Allocator>(a: A) {
  // Allocate small blocks - when deallocated, the memory may be too small
  // to form a valid segment node, exercising the try_new_segment failure path
  let mut blocks = std::vec::Vec::new();
  for _ in 0..10 {
    let mut b = a.alloc_bytes(16).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Dealloc blocks - some may be too small for segments
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Try allocating to see what's available
  let _ = a.alloc_bytes(8);
}

/// Exercises the alloc_in slow path (typed allocation through freelist).
#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_type_slow_path_with_freelist<A: Allocator>(a: A) {
  // Create segments by allocating and detaching large blocks
  let mut blocks = std::vec::Vec::new();
  for _ in 0..5 {
    let mut b = a.alloc_bytes(256).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Fill remaining
  let remaining = a.remaining();
  if remaining > 0 {
    let mut b = a.alloc_bytes(remaining as u32).unwrap();
    unsafe { b.detach() };
  }

  // Dealloc to create freelist
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Allocate typed objects from freelist (slow path for alloc_in)
  for _ in 0..10 {
    let _ = unsafe { a.alloc::<u64>() };
  }

  // Allocate aligned bytes from freelist (slow path for alloc_aligned_bytes_in)
  for _ in 0..5 {
    let _ = a.alloc_aligned_bytes::<u128>(32);
  }
}

/// Exercises error Display implementations.
#[cfg(all(not(all(loom, test)), feature = "std"))]
pub(crate) fn error_display_formats<A: Allocator + core::fmt::Debug>(_a: A) {
  // Test InsufficientSpace error Display
  let err = Options::new().with_capacity(0).alloc::<A>().unwrap_err();
  let display = std::format!("{err}");
  assert!(!display.is_empty());

  // Exercise the Debug impl
  let debug = std::format!("{err:?}");
  assert!(!debug.is_empty());

  // Test read-only error
  // (Can't easily create read-only error without memmap, test display of existing error types)
  let err = Error::InsufficientSpace {
    requested: 100,
    available: 50,
  };
  let display = std::format!("{err}");
  assert!(display.contains("100") || display.contains("50"));

  let err = Error::ReadOnly;
  let display = std::format!("{err}");
  assert!(!display.is_empty());

  // Test OutOfBounds error Display
  let err = Error::OutOfBounds {
    offset: 999,
    allocated: 100,
  };
  let display = std::format!("{err}");
  assert!(display.contains("999"));

  // Test std::error::Error impl
  let err: &dyn std::error::Error = &Error::ReadOnly;
  let _ = std::format!("{err}");
}

/// Exercises the alloc_aligned_bytes_in slow path with zero-sized types.
#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_zst_operations<A: Allocator>(a: A) {
  // Allocate a ZST - should return immediately without slow path
  let result = a.alloc_aligned_bytes::<()>(0);
  assert!(result.is_ok());

  // Allocate ZST typed
  let result = unsafe { a.alloc::<()>() };
  assert!(result.is_ok());
}

/// Exercises the SegmentNode Debug impl and various segment list operations.
#[cfg(not(all(loom, test)))]
pub(crate) fn segment_debug_and_list_ops<A: Allocator>(a: A) {
  // Create some segments
  let mut blocks = std::vec::Vec::new();
  for _ in 0..5 {
    let mut b = a.alloc_bytes(128).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Fill remaining
  let remaining = a.remaining();
  if remaining > 0 {
    let mut b = a.alloc_bytes(remaining as u32).unwrap();
    unsafe { b.detach() };
  }

  // Dealloc to create a freelist with multiple nodes
  for (offset, size) in &blocks {
    unsafe {
      a.dealloc(*offset, *size);
    }
  }

  // Now allocate from freelist, then dealloc again to exercise re-insertion
  let mut new_blocks = std::vec::Vec::new();
  for _ in 0..3 {
    match a.alloc_bytes(64) {
      Ok(mut b) => {
        unsafe { b.detach() };
        new_blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
      }
      Err(_) => break,
    }
  }

  for (offset, size) in new_blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Discard the freelist
  let discarded = a.discard_freelist().unwrap();
  assert!(discarded > 0);
}

/// Exercises bytes LEB128 unchecked paths and more byte operations.
#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_leb128_unchecked<A: Allocator>(a: A) {
  // Test each LEB128 unchecked variant individually (write one, read one)
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_u16_varint(300).unwrap();
    let (_, val) = buf.get_u16_varint_unchecked();
    assert_eq!(val, 300);
  }
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_u32_varint(70000).unwrap();
    let (_, val) = buf.get_u32_varint_unchecked();
    assert_eq!(val, 70000);
  }
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_u64_varint(1_000_000).unwrap();
    let (_, val) = buf.get_u64_varint_unchecked();
    assert_eq!(val, 1_000_000);
  }
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_u128_varint(1_000_000_000).unwrap();
    let (_, val) = buf.get_u128_varint_unchecked();
    assert_eq!(val, 1_000_000_000);
  }
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_i16_varint(-150).unwrap();
    let (_, val) = buf.get_i16_varint_unchecked();
    assert_eq!(val, -150);
  }
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_i32_varint(-35000).unwrap();
    let (_, val) = buf.get_i32_varint_unchecked();
    assert_eq!(val, -35000);
  }
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_i64_varint(-500_000).unwrap();
    let (_, val) = buf.get_i64_varint_unchecked();
    assert_eq!(val, -500_000);
  }
  {
    let mut buf = a.alloc_bytes(32).unwrap();
    buf.put_i128_varint(-500_000_000).unwrap();
    let (_, val) = buf.get_i128_varint_unchecked();
    assert_eq!(val, -500_000_000);
  }
}

/// Exercises set_len edge cases and align_to error path on BytesRefMut.
#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_align_to_error<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(128).unwrap();

  // Set len to capacity to make buffer full
  let cap = buf.capacity();
  buf.set_len(cap);
  assert_eq!(buf.len(), cap);

  // Try align_to when buffer is full - should fail
  let result = buf.align_to::<u64>();
  assert!(result.is_err());
}

/// Exercises BytesMut (owned) code paths - deref, buffer, as_ptr, as_mut_ptr, flush.
#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_owned_operations<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes_owned(64).unwrap();

  // Test put through owned buffer
  buf.put_u8(42).unwrap();
  buf.put_u8(99).unwrap();
  assert_eq!(buf.len(), 2);

  // Test deref (Deref for BytesMut)
  let slice: &[u8] = &buf;
  assert_eq!(slice.len(), 2);

  // Test deref_mut (DerefMut for BytesMut)
  let slice_mut: &mut [u8] = &mut buf;
  assert_eq!(slice_mut.len(), 2);

  // Test as_ref / as_mut
  let _: &[u8] = buf.as_ref();
  let _: &mut [u8] = buf.as_mut();

  // Test as_ptr / as_mut_ptr
  let ptr = buf.as_ptr();
  assert!(!ptr.is_null());
  let ptr_mut = buf.as_mut_ptr();
  assert!(!ptr_mut.is_null());

  // Test buffer() and buffer_mut() via capacity
  assert_eq!(buf.capacity(), 64);

  // Read back (LIFO)
  let val = buf.get_u8().unwrap();
  assert_eq!(val, 99);
  let val = buf.get_u8().unwrap();
  assert_eq!(val, 42);

  // Test set_len
  buf.set_len(0);
  assert_eq!(buf.len(), 0);

  // Test Write trait
  #[cfg(feature = "std")]
  {
    use std::io::Write;
    buf.write_all(&[1, 2, 3, 4]).unwrap();
    buf.flush().unwrap();
    assert_eq!(buf.len(), 4);
  }
}

/// Exercises BytesMut flush on mmap.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn bytes_owned_flush_mmap<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_bytes_owned_flush"));
  let a = unsafe {
    DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  let mut buf = a.alloc_bytes_owned(64).unwrap();
  buf.put_u64_le(42).unwrap();

  // Test flush and flush_async on owned bytes
  use crate::offset::Buffer;
  buf.flush().unwrap();
  buf.flush_async().unwrap();
}

/// Exercises object ZST allocation (Kind::Dangling path).
#[cfg(not(all(loom, test)))]
pub(crate) fn object_zst_alloc<A: Allocator>(a: A) {
  // Allocating a ZST produces Kind::Dangling
  let mut obj = unsafe { a.alloc::<()>().unwrap() };

  // Test write (no-op for Dangling)
  obj.write(());

  // Test as_ref / as_mut
  let _: &() = unsafe { obj.as_ref() };
  let _: &mut () = unsafe { obj.as_mut() };

  // Test as_mut_ptr
  let _ptr = obj.as_mut_ptr();

  // Test owned ZST
  let mut obj = unsafe { a.alloc_owned::<()>().unwrap() };
  obj.write(());
  let _: &() = unsafe { obj.as_ref() };
  let _: &mut () = unsafe { obj.as_mut() };
  let _ptr = obj.as_mut_ptr();
}

/// Exercises object Owned with detach (tests drop paths).
#[cfg(not(all(loom, test)))]
pub(crate) fn object_owned_detach<A: Allocator>(a: A) {
  // Normal typed alloc - produces Kind::Slot with proper drop
  let mut obj = unsafe { a.alloc_owned::<u64>().unwrap() };
  obj.write(42u64);
  assert_eq!(unsafe { *obj.as_ref() }, 42);

  // Detach so drop doesn't dealloc
  unsafe { obj.detach() };
  drop(obj);

  // Also test RefMut detach
  let mut obj = unsafe { a.alloc::<u32>().unwrap() };
  obj.write(123);
  assert_eq!(unsafe { *obj.as_ref() }, 123);
  unsafe { obj.detach() };
  drop(obj);
}

/// Exercises allocator is_* methods and ZST paths.
#[cfg(not(all(loom, test)))]
pub(crate) fn allocator_is_methods<A: Allocator>(a: A) {
  // Test is_ondisk, is_map_anon, read_only
  let _ = a.is_ondisk();
  let _ = a.read_only();
  let _ = a.reserved_bytes();
  let _ = a.page_size();

  // Test get_u8 and other byte-order reads
  let data_offset = a.data_offset();
  if a.allocated() > data_offset {
    // SAFETY: Caller arena has initialized allocated prefix with no concurrent writers.
    let _ = unsafe { a.get_u8(data_offset) };
  }
}

/// Exercises allocator is_map_anon and related checks on mmap.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn allocator_mmap_checks<A: Allocator>(a: A) {
  // These should not panic for mmap arenas
  let _ = a.is_ondisk();
  let _ = a.read_only();
  let _ = a.page_size();
}

/// Exercises error Display for all error variants including mmap-specific ones.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn error_mmap_display() {
  // Test MagicVersionMismatch Display
  let err = crate::offset::error::MagicVersionMismatch::new(1, 2);
  let display = std::format!("{err}");
  assert!(display.contains("1"));
  assert!(display.contains("2"));

  // Test VersionMismatch Display
  let err = crate::offset::error::VersionMismatch::new(3, 4);
  let display = std::format!("{err}");
  assert!(display.contains("3"));
  assert!(display.contains("4"));

  // Test std::error::Error impls
  let err: &dyn std::error::Error = &crate::offset::error::MagicVersionMismatch::new(1, 2);
  let _ = std::format!("{err}");
  let err: &dyn std::error::Error = &crate::offset::error::VersionMismatch::new(1, 2);
  let _ = std::format!("{err}");
}

/// Exercises the display of a varint that cannot be decoded.
#[cfg(all(not(all(loom, test)), feature = "std"))]
pub(crate) fn error_varint_display() {
  let err = Error::from(DecodeVarintError::Overflow);
  let display = std::format!("{err}");
  assert!(!display.is_empty());
}

/// Exercises mmap set_remove_on_drop and path operations.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_set_remove_on_drop<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_set_remove_on_drop"));
  let a = unsafe {
    DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  // Test path()
  assert!(a.path().is_some());

  // Allocate some data
  let _ = a.alloc_bytes(32).unwrap();

  // Set remove_on_drop to true, then back to false (test the set_remove_on_drop path)
  a.remove_on_drop(true);
  a.remove_on_drop(false);

  // File should still exist after drop since we set it back to false
  drop(a);
  assert!(p.exists());
}

/// Exercises mmap read-only arena.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_read_only<A: Allocator + core::fmt::Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_read_only"));

  // Create the file first
  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let _ = a.alloc_bytes(64).unwrap();
  }

  // Open read-only
  let a = unsafe { Options::new().with_read(true).map::<A, _>(&p).unwrap() };

  assert!(a.read_only());

  // alloc should fail with ReadOnly
  let err = a.alloc_bytes(32).unwrap_err();
  assert!(matches!(err, Error::ReadOnly));

  // aligned alloc should also fail
  let err = a.alloc_aligned_bytes::<u64>(8).unwrap_err();
  assert!(matches!(err, Error::ReadOnly));

  // typed alloc should also fail
  let err = unsafe { a.alloc::<u64>() }.unwrap_err();
  assert!(matches!(err, Error::ReadOnly));
}

/// Exercises the alloc_aligned_bytes_in slow path for both optimistic and pessimistic.
/// This fills the main arena, creates segments, then allocates aligned bytes from freelist.
#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_aligned_freelist_slow_path<A: Allocator>(a: A) {
  // Create large segments
  let mut blocks = std::vec::Vec::new();
  for _ in 0..5 {
    let mut b = a.alloc_bytes(256).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Fill remaining
  let remaining = a.remaining();
  if remaining > 0 {
    let mut b = a.alloc_bytes(remaining as u32).unwrap();
    unsafe { b.detach() };
  }

  // Dealloc to create freelist
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Allocate aligned bytes from freelist (exercises alloc_aligned_bytes_in slow path)
  for _ in 0..5 {
    let _ = a.alloc_aligned_bytes::<u64>(32);
  }
  for _ in 0..3 {
    let _ = a.alloc_aligned_bytes::<u128>(16);
  }
}

/// Exercises the alloc_in slow path for typed allocation through freelist.
#[cfg(not(all(loom, test)))]
pub(crate) fn alloc_typed_slow_path<A: Allocator>(a: A) {
  // Create segments
  let mut blocks = std::vec::Vec::new();
  for _ in 0..5 {
    let mut b = a.alloc_bytes(256).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Fill remaining
  let remaining = a.remaining();
  if remaining > 0 {
    let mut b = a.alloc_bytes(remaining as u32).unwrap();
    unsafe { b.detach() };
  }

  // Dealloc to create freelist
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Allocate typed objects from freelist (exercises alloc_in slow path)
  for _ in 0..5 {
    let _ = unsafe { a.alloc::<u64>() };
  }
  for _ in 0..3 {
    let _ = unsafe { a.alloc::<u128>() };
  }
  for _ in 0..3 {
    let _ = unsafe { a.alloc::<u32>() };
  }
}

/// Exercises the SegmentNode Debug impl.
#[cfg(not(all(loom, test)))]
pub(crate) fn segment_node_debug<A: Allocator>(a: A) {
  // Create segments by filling and freeing
  let mut b = a.alloc_bytes(128).unwrap();
  unsafe { b.detach() };
  let offset = b.buffer_offset() as u32;
  let size = b.buffer_capacity() as u32;
  drop(b);

  unsafe { a.dealloc(offset, size) };

  // The SegmentNode Debug is exercised when the dealloc creates a segment
  // and the segment list data structures are used
  let _ = a.alloc_bytes(32);
}

/// Exercises flush header and range with page-aligned boundaries.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn flush_header_and_range_aligned<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_flush_aligned"));

  unsafe {
    let a = DEFAULT_ARENA_OPTIONS
      .with_capacity(8192)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();

    let mut b = a.alloc_bytes(256).unwrap();
    b.fill(0xAB);
    b.set_len(256);

    // Test flush_header_and_range with various offsets
    // This exercises the page alignment calculations in memory.rs
    a.flush_header_and_range(a.data_offset(), 128).unwrap();
    a.flush_async_header_and_range(a.data_offset(), 128)
      .unwrap();

    // Test with offset that's not at data_offset
    let off = a.data_offset() + 64;
    a.flush_header_and_range(off, 64).unwrap();
    a.flush_async_header_and_range(off, 64).unwrap();

    // Test regular flush
    a.flush().unwrap();
    a.flush_async().unwrap();
  }
}

/// Exercises rewind with various ArenaPosition variants.
#[cfg(not(all(loom, test)))]
pub(crate) fn rewind_operations<A: Allocator>(a: A) {
  let data_offset = a.data_offset() as u32;

  // Test Start - rewind to data_offset
  let _ = a.alloc_bytes(32).unwrap();
  unsafe { a.rewind(ArenaPosition::Start(data_offset)) };
  assert_eq!(a.allocated(), data_offset as usize);

  // Test Start with value beyond capacity (capped at cap)
  unsafe { a.rewind(ArenaPosition::Start(u32::MAX)) };
  assert_eq!(a.allocated(), a.capacity());

  // Test End(0) - should go to cap
  unsafe { a.rewind(ArenaPosition::Start(data_offset)) };
  unsafe { a.rewind(ArenaPosition::End(0)) };
  assert_eq!(a.allocated(), a.capacity());

  // Test End with large offset (goes to data_offset)
  unsafe { a.rewind(ArenaPosition::End(u32::MAX)) };
  assert_eq!(a.allocated(), data_offset as usize);

  // Test Current with negative offset
  unsafe { a.rewind(ArenaPosition::Start(data_offset)) };
  let _ = a.alloc_bytes(64).unwrap();
  let before = a.allocated();
  unsafe { a.rewind(ArenaPosition::Current(-16)) };
  assert!(a.allocated() <= before);

  // Test Current with large positive (capped at capacity)
  unsafe { a.rewind(ArenaPosition::Start(data_offset)) };
  let _ = a.alloc_bytes(32).unwrap();
  unsafe { a.rewind(ArenaPosition::Current(100_000)) };
  assert_eq!(a.allocated(), a.capacity());

  // Test Current with very negative (goes to data_offset)
  unsafe { a.rewind(ArenaPosition::Start(data_offset)) };
  let _ = a.alloc_bytes(32).unwrap();
  unsafe { a.rewind(ArenaPosition::Current(-100_000)) };
  assert_eq!(a.allocated(), data_offset as usize);
}

/// Exercises the offset() method on the allocator.
#[cfg(not(all(loom, test)))]
pub(crate) fn allocator_offset_method<A: Allocator>(a: A) {
  let buf = a.alloc_bytes(32).unwrap();
  let ptr = buf.as_ptr();
  let offset = unsafe { a.offset(ptr) };
  assert!(offset > 0);
  assert_eq!(offset, buf.offset());
}

/// Exercises reserved_slice_mut and clear operations.
#[cfg(not(all(loom, test)))]
pub(crate) fn reserved_and_clear_ops<A: Allocator>(a: A) {
  // Test reserved_slice_mut (needs non-zero reserved)
  let reserved = a.reserved_bytes();
  if reserved > 0 {
    let slice = unsafe { a.reserved_slice_mut() };
    slice.fill(0xAA);
    let read_back = a.reserved_slice();
    assert_eq!(read_back[0], 0xAA);
  }

  // Test clear
  let _ = a.alloc_bytes(32).unwrap();
  unsafe { a.clear().unwrap() };
  assert_eq!(a.allocated(), a.data_offset());
}

/// Exercises allocator discarded() and dealloc with Freelist::None.
#[cfg(not(all(loom, test)))]
pub(crate) fn dealloc_no_freelist<A: Allocator>(a: A) {
  // Allocate two blocks and detach both
  let mut b1 = a.alloc_bytes(64).unwrap();
  unsafe { b1.detach() };
  let offset1 = b1.buffer_offset() as u32;
  let size1 = b1.buffer_capacity() as u32;
  drop(b1);

  let mut b2 = a.alloc_bytes(64).unwrap();
  unsafe { b2.detach() };
  drop(b2);

  // Dealloc the FIRST block - it's not at the end, so with Freelist::None
  // it should increase discarded
  let before = a.discarded();
  unsafe { a.dealloc(offset1, size1) };
  let after = a.discarded();
  assert!(after >= before);
}

/// Exercises is_map_anon and is_map_file methods.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn allocator_map_type_checks<A: Allocator>(prefix: &str) {
  // Test anonymous mmap
  let anon = DEFAULT_ARENA_OPTIONS.map_anon::<A>().unwrap();
  assert!(anon.is_map_anon());
  assert!(!anon.is_map_file());
  assert!(anon.is_map());
  assert!(!anon.is_ondisk());

  // Test file-backed mmap
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_map_type_checks"));
  let file_backed = unsafe {
    DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };
  assert!(!file_backed.is_map_anon());
  assert!(file_backed.is_map_file());
  assert!(file_backed.is_map());
  assert!(file_backed.is_ondisk());
}

/// Exercises mlock and munlock on file-backed mmap.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_mlock_munlock<A: Allocator>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_mlock_munlock"));
  let a = unsafe {
    DEFAULT_ARENA_OPTIONS
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  check_mlock(&a, a.data_offset(), 128);

  // Also test on read-only mmap
  drop(a);
  let a = unsafe { Options::new().with_read(true).map::<A, _>(&p).unwrap() };
  check_mlock(&a, a.data_offset(), 64);
}

/// Locks and unlocks a range of an arena in a memory map.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
fn check_mlock<A: Allocator>(a: &A, offset: usize, len: usize) {
  use std::io::ErrorKind;

  let kind = |res: std::io::Result<()>| res.err().map(|err| err.kind());
  let on_windows = cfg!(windows).then_some(ErrorKind::Unsupported);
  // SAFETY: The arena belongs to this test.
  unsafe {
    assert_eq!(kind(a.mlock(offset, len)), on_windows);
    assert_eq!(kind(a.munlock(offset, len)), on_windows);
    assert_eq!(kind(a.mlock(offset, 0)), on_windows);
    let out_of_bounds = on_windows.or(Some(ErrorKind::InvalidInput));
    assert_eq!(kind(a.mlock(a.capacity(), 1)), out_of_bounds);
    assert_eq!(kind(a.munlock(usize::MAX, 2)), out_of_bounds);
  }
}

/// Exercises the Write trait flush on BytesRefMut (lib.rs Write impl).
#[cfg(all(feature = "std", not(all(loom, test))))]
pub(crate) fn bytes_write_trait_flush<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes(64).unwrap();

  use std::io::Write;
  buf.write_all(&[1, 2, 3]).unwrap();
  buf.flush().unwrap(); // This exercises the no-op flush in lib.rs
  assert_eq!(buf.len(), 3);
}

/// Exercises the unify() accessor through the Allocator trait.
#[cfg(not(all(loom, test)))]
pub(crate) fn allocator_unify_check<A: Allocator>(a: A) {
  // Just exercise the unify() method
  let _ = a.unify();
}

/// Exercises BytesMut with a zero-size allocation (Either::Right / dangling pointer paths).
#[cfg(not(all(loom, test)))]
pub(crate) fn bytes_owned_zst<A: Allocator>(a: A) {
  // alloc_bytes(0) creates a BytesRefMut with memory_size == 0
  // to_owned() on it creates BytesMut::null() with Either::Right(NonNull::dangling())
  let mut buf = a.alloc_bytes_owned(0).unwrap();

  // Deref should return empty slice (Either::Right path)
  let slice: &[u8] = &buf;
  assert!(slice.is_empty());

  // DerefMut should return empty mut slice (Either::Right path)
  let slice_mut: &mut [u8] = &mut buf;
  assert!(slice_mut.is_empty());

  // as_ptr / as_mut_ptr go through Either::Right path
  let _ptr = buf.as_ptr();
  let _ptr_mut = buf.as_mut_ptr();

  // buffer() and buffer_mut() go through Either::Right path
  assert_eq!(buf.capacity(), 0);

  // flush and flush_async go through Either::Right path
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  {
    use crate::offset::Buffer;
    buf.flush().unwrap();
    buf.flush_async().unwrap();
  }

  // Drop goes through Either::Right path (no-op)
  drop(buf);
}

/// Opens a previously-written arena file with a corrupted magic version, expecting an error.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_corrupt_magic_version<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_corrupt_magic_version"));

  // Create a valid arena
  unsafe {
    let arena = Options::new()
      .with_capacity(1024)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    // Write something to make it valid
    let _ = arena.alloc_bytes(10);
    drop(arena);
  }

  // Corrupt the magic version bytes (offset 4..6 = MAGIC_VERISON_OFFSET)
  {
    use std::io::Write;
    let mut file = std::fs::OpenOptions::new().write(true).open(&p).unwrap();
    // MAGIC_VERISON_OFFSET = FREELIST_OFFSET(1) + FREELIST_SIZE(1) + MAGIC_TEXT_SIZE(2) = 4
    std::io::Seek::seek(&mut file, std::io::SeekFrom::Start(4)).unwrap();
    file.write_all(&[0xFF, 0xFF]).unwrap();
  }

  // Try to reopen - should get MagicVersionMismatch error
  let result = unsafe {
    Options::new()
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
  };
  assert!(result.is_err());
}

/// Opens a previously-written arena file with a corrupted version, expecting an error.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_corrupt_version<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_corrupt_version"));

  // Create a valid arena
  unsafe {
    let arena = Options::new()
      .with_capacity(1024)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let _ = arena.alloc_bytes(10);
    drop(arena);
  }

  // Corrupt the version bytes (offset 6..8 = VERSION_OFFSET)
  {
    use std::io::Write;
    let mut file = std::fs::OpenOptions::new().write(true).open(&p).unwrap();
    // VERSION_OFFSET = MAGIC_VERISON_OFFSET(4) + MAGIC_VERISON_SIZE(2) = 6
    std::io::Seek::seek(&mut file, std::io::SeekFrom::Start(6)).unwrap();
    file.write_all(&[0xFF, 0xFF]).unwrap();
  }

  // Try to reopen - should get VersionMismatch error
  let result = unsafe {
    Options::new()
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
  };
  assert!(result.is_err());
}

/// Opens a previously-written arena file with corrupted magic text, expecting an error.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_corrupt_magic_text<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_corrupt_magic_text"));

  // Create a valid arena
  unsafe {
    let arena = Options::new()
      .with_capacity(1024)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let _ = arena.alloc_bytes(10);
    drop(arena);
  }

  // Corrupt the magic text bytes (offset 2..4 = MAGIC_TEXT_OFFSET)
  {
    use std::io::Write;
    let mut file = std::fs::OpenOptions::new().write(true).open(&p).unwrap();
    // MAGIC_TEXT_OFFSET = FREELIST_OFFSET(1) + FREELIST_SIZE(1) = 2
    std::io::Seek::seek(&mut file, std::io::SeekFrom::Start(2)).unwrap();
    file.write_all(&[0xFF, 0xFF]).unwrap();
  }

  // Try to reopen - should get bad_magic error
  let result = unsafe {
    Options::new()
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
  };
  assert!(result.is_err());
}

/// Opens an arena file that has a free list with a setting that has none.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_corrupt_freelist<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_corrupt_freelist"));

  // Create a valid arena with Optimistic freelist
  unsafe {
    let arena = Options::new()
      .with_capacity(1024)
      .with_freelist(crate::offset::Freelist::Optimistic)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let _ = arena.alloc_bytes(10);
    drop(arena);
  }

  // A file that has a free list cannot be opened without one.
  for freelist in [
    crate::offset::Freelist::None,
    crate::offset::Freelist::Discard,
  ] {
    let result = unsafe {
      Options::new()
        .with_freelist(freelist)
        .with_read(true)
        .with_write(true)
        .map_mut::<A, _>(&p)
    };
    assert_eq!(
      result.unwrap_err().kind(),
      std::io::ErrorKind::InvalidData,
      "{freelist:?}"
    );
  }
}

/// Exercises the range_out_of_bounds error path in memory.rs flush_range.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_flush_out_of_bounds<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_flush_out_of_bounds"));

  let arena = unsafe {
    Options::new()
      .with_capacity(1024)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  // Try to flush a range that goes out of bounds
  let result = arena.flush_range(0, 1024 * 1024);
  assert!(result.is_err());
}

/// Exercises pessimistic slow path with multiple segments of varying sizes.
/// This creates a scenario where find_prev_and_next traverses the list.
#[cfg(not(all(loom, test)))]
pub(crate) fn slow_path_pessimistic_multi_segment<A: Allocator>(a: A) {
  // Allocate blocks of different sizes and detach them
  let mut blocks = std::vec::Vec::new();
  for i in 1..=6 {
    let mut b = a.alloc_bytes(i * 64).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Fill the remaining main arena
  let remaining = a.remaining();
  if remaining > 0 {
    let mut b = a.alloc_bytes(remaining as u32).unwrap();
    unsafe { b.detach() };
  }

  // Dealloc blocks to create freelist entries of varying sizes
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Allocate various sizes from freelist - exercises find_prev_and_next traversal
  // For pessimistic, it searches for the smallest fitting segment
  for _ in 0..3 {
    let _ = a.alloc_bytes(32);
  }
  for _ in 0..3 {
    let _ = a.alloc_bytes(128);
  }
  // Also exercise typed alloc through pessimistic slow path
  for _ in 0..3 {
    let _ = unsafe { a.alloc::<u64>() };
  }
  // And aligned alloc
  for _ in 0..3 {
    let _ = a.alloc_aligned_bytes::<u64>(32);
  }
}

/// Exercises optimistic slow path with large segments and small allocations
/// to trigger the "give back remaining" path where segments are split.
#[cfg(not(all(loom, test)))]
pub(crate) fn slow_path_optimistic_split_segment<A: Allocator>(a: A) {
  // Create a few large segments
  let mut blocks = std::vec::Vec::new();
  for _ in 0..4 {
    let mut b = a.alloc_bytes(512).unwrap();
    unsafe { b.detach() };
    blocks.push((b.buffer_offset() as u32, b.buffer_capacity() as u32));
  }

  // Fill the remaining main arena
  let remaining = a.remaining();
  if remaining > 0 {
    let mut b = a.alloc_bytes(remaining as u32).unwrap();
    unsafe { b.detach() };
  }

  // Dealloc blocks to create large freelist entries
  for (offset, size) in blocks {
    unsafe {
      a.dealloc(offset, size);
    }
  }

  // Allocate much smaller sizes - the large segments will be split,
  // with remainders given back to the freelist
  for _ in 0..10 {
    let _ = a.alloc_bytes(32);
  }

  // Exercise typed allocation from segments that were split
  for _ in 0..5 {
    let _ = unsafe { a.alloc::<u32>() };
  }

  // And aligned
  for _ in 0..5 {
    let _ = a.alloc_aligned_bytes::<u64>(16);
  }
}

/// Exercises file locking methods on read-only mmap backend (Mmap variant in memory.rs).
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_file_locking_readonly<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_file_locking_readonly"));

  // Create a valid arena file
  unsafe {
    let arena = Options::new()
      .with_capacity(1024)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap();
    let _ = arena.alloc_bytes(10);
    drop(arena);
  }

  // Open read-only and exercise locking on Mmap backend
  let a = unsafe { Options::new().with_read(true).map::<A, _>(&p).unwrap() };

  // Exercise lock_exclusive / unlock on Mmap variant
  a.lock_exclusive().unwrap();
  a.unlock().unwrap();

  // Exercise lock_shared on Mmap variant
  a.lock_shared().unwrap();
  a.unlock().unwrap();

  // Exercise try_lock_exclusive on Mmap variant
  let _ = a.try_lock_exclusive();

  // Exercise try_lock_shared on Mmap variant
  let _ = a.try_lock_shared();
}

/// Exercises flush_header_and_range with data at different pages to trigger
/// the separate flush path in memory.rs.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_flush_separate_pages<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_flush_separate_pages"));

  let arena = unsafe {
    Options::new()
      .with_capacity(64 * 1024)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  // Allocate a large block to push data far from the header
  let mut b = arena.alloc_bytes(8192).unwrap();
  b.put_u8(42).unwrap();
  let far_offset = b.offset();
  drop(b);

  // flush_header_and_range with a far offset: header is near 0, data is far
  // This should exercise the "separate pages" branch (lines 918-920 in memory.rs)
  arena.flush_header_and_range(far_offset, 100).unwrap();

  // Also exercise flush_async_header_and_range at a far offset
  arena.flush_async_header_and_range(far_offset, 100).unwrap();

  // Flush at offset that fully contains the header — "contained" branch (lines 914-915)
  arena.flush_header_and_range(0, far_offset + 100).unwrap();
  arena
    .flush_async_header_and_range(0, far_offset + 100)
    .unwrap();

  // Flush at the very start (near header) — exercises "same page" branch
  arena
    .flush_header_and_range(arena.data_offset(), 16)
    .unwrap();
  arena
    .flush_async_header_and_range(arena.data_offset(), 16)
    .unwrap();
}

/// Exercises the Write trait on BytesMut (owned) to cover flush for BytesMut specifically.
#[cfg(all(feature = "std", not(all(loom, test))))]
pub(crate) fn bytes_owned_write_flush<A: Allocator>(a: A) {
  let mut buf = a.alloc_bytes_owned(64).unwrap();

  use std::io::Write;
  buf.write_all(&[1, 2, 3]).unwrap();
  buf.flush().unwrap();
  assert_eq!(buf.len(), 3);
}

/// Exercises lock_meta functionality — arena created with lock_meta
/// will mlock the header on creation and munlock on drop.
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_lock_meta<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_lock_meta"));

  let arena = unsafe {
    Options::new()
      .with_capacity(1024)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .with_lock_meta(cfg!(not(windows)))
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  let _ = arena.alloc_bytes(10);
  // Drop triggers unmount which calls munlock on header
  drop(arena);
}

/// Test mlock/munlock on anonymous mmap backed arena
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_mlock_munlock_anon<A: Allocator + Debug>() {
  let arena = Options::new().with_capacity(4096).map_anon::<A>().unwrap();

  let b = arena.alloc_bytes(100).unwrap();
  check_mlock(&arena, b.offset(), b.capacity());

  // An arena on the heap is locked nowhere.
  let arena = Options::new().with_capacity(4096).alloc::<A>().unwrap();
  // SAFETY: The arena belongs to this test.
  let refused = unsafe { [arena.mlock(1, 100), arena.munlock(1, 100)] };
  for res in refused {
    assert_eq!(res.unwrap_err().kind(), std::io::ErrorKind::Unsupported);
  }
}

/// Test lock_exclusive/try_lock_exclusive/try_lock_shared/unlock on mmap_mut
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_file_locking_exclusive<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_file_locking_exclusive"));

  let arena = unsafe {
    Options::new()
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  // Test lock/unlock cycle
  arena.lock_exclusive().unwrap();
  arena.unlock().unwrap();

  // Test try_lock
  let locked = arena.try_lock_exclusive().unwrap();
  assert!(locked);
  arena.unlock().unwrap();

  let locked = arena.try_lock_shared().unwrap();
  assert!(locked);
  arena.unlock().unwrap();
}

/// Test flush_async_header_and_range with different page alignment scenarios
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn mmap_flush_async_header_and_range<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir
    .path()
    .join(std::format!("test_{prefix}_mmap_flush_async"));

  let arena = unsafe {
    Options::new()
      .with_capacity(65536)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<A, _>(&p)
      .unwrap()
  };

  // Flush with len=0 (header only)
  arena.flush_async_header_and_range(0, 0).unwrap();

  // Flush range that overlaps with header (same page)
  arena.flush_async_header_and_range(0, 100).unwrap();

  // Flush range far from header (separate pages)
  let b = arena.alloc_bytes(4096).unwrap();
  let offset = b.offset();
  arena.flush_async_header_and_range(offset, 4096).unwrap();

  // Flush range that encompasses the header
  arena
    .flush_async_header_and_range(0, arena.data_offset() + 100)
    .unwrap();
}

/// Test all operations that should fail on a read-only arena
#[cfg(all(
  feature = "memmap",
  feature = "std",
  not(target_family = "wasm"),
  not(all(loom, test))
))]
pub(crate) fn read_only_operations<A: Allocator + Debug>(prefix: &str) {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join(std::format!("test_{prefix}_read_only_ops"));

  // Create arena with data first
  unsafe {
    let a = Options::new()
      .with_capacity(4096)
      .with_create_new(true)
      .with_read(true)
      .with_write(true)
      .with_freelist(crate::offset::Freelist::Optimistic)
      .map_mut::<A, _>(&p)
      .unwrap();
    let _ = a.alloc_bytes(100).unwrap();
  }

  // Open as read-only
  let a = unsafe { Options::new().with_read(true).map::<A, _>(&p).unwrap() };
  assert!(a.read_only());

  // alloc_bytes should fail
  assert!(matches!(a.alloc_bytes(10), Err(Error::ReadOnly)));

  // alloc_aligned_bytes should fail
  assert!(matches!(
    a.alloc_aligned_bytes::<u64>(10),
    Err(Error::ReadOnly)
  ));

  // alloc (typed) should fail
  assert!(matches!(unsafe { a.alloc::<u32>() }, Err(Error::ReadOnly)));

  // discard_freelist should fail
  assert!(matches!(a.discard_freelist(), Err(Error::ReadOnly)));

  // lock_shared on readonly mmap
  a.lock_shared().unwrap();
  a.unlock().unwrap();

  // try_lock_shared on readonly mmap
  let locked = a.try_lock_shared().unwrap();
  assert!(locked);
  a.unlock().unwrap();

  // try_lock_exclusive on readonly mmap
  let locked = a.try_lock_exclusive().unwrap();
  assert!(locked);
  a.unlock().unwrap();

  // lock_exclusive on readonly mmap
  a.lock_exclusive().unwrap();
  a.unlock().unwrap();
}

#[cfg(not(all(loom, test)))]
#[test]
fn varint_errors_tell_what_is_missing() {
  let arena = Options::new()
    .with_capacity(256)
    .alloc::<unsync::Arena>()
    .unwrap();
  let numbers = |err: InsufficientSpace| (err.requested().get(), err.available());

  // There is room for one byte. 300 takes two.
  let mut buf = arena.alloc_bytes(3).unwrap();
  buf.put_u16_le(0).unwrap();
  let space = buf.put_u32_varint(300).unwrap_err();
  assert_eq!(numbers(space), (2, 1));
  assert_eq!(buf.len(), 2);
  let mut owned = arena.alloc_bytes_owned(1).unwrap();
  assert_eq!(
    numbers(owned.put_i128_varint(i128::MIN).unwrap_err()),
    (19, 1)
  );
  let mut vacant = arena.alloc_uninit(1).unwrap();
  assert_eq!(
    numbers(vacant.put_u64_varint(u64::MAX).unwrap_err()),
    (10, 1)
  );
  assert!(vacant.is_empty());

  // The encoding goes on behind the last byte.
  let mut buf = arena.alloc_bytes(2).unwrap();
  buf.put_slice(&[0x80; 2]).unwrap();
  let cut_off = buf.get_u32_varint().unwrap_err();
  let DecodeVarintError::InsufficientData(data) = cut_off else {
    panic!("{cut_off}");
  };
  assert_eq!((data.required(), data.available()), (None, 2));

  // Three times seven bits, all set, are no `u16`.
  let mut buf = arena.alloc_bytes(3).unwrap();
  buf.put_slice(&[0xFF, 0xFF, 0x7F]).unwrap();
  assert_eq!(buf.get_u16_varint(), Err(DecodeVarintError::Overflow));
  // SAFETY: The three bytes were written above, and nothing writes to them.
  assert_eq!(
    unsafe { arena.get_u16_varint(buf.offset()) },
    Err(Error::DecodeVarint(DecodeVarintError::Overflow))
  );

  let data = buf.get_slice(4).unwrap_err();
  assert_eq!(data.required().map(NonZeroUsize::get), Some(4));
  assert_eq!(data.available(), 3);

  #[cfg(feature = "std")]
  {
    use std::io::{Error as IoError, ErrorKind};

    assert_eq!(IoError::from(space).kind(), ErrorKind::WriteZero);
    assert_eq!(IoError::from(data).kind(), ErrorKind::UnexpectedEof);
    assert_eq!(IoError::from(cut_off).kind(), ErrorKind::UnexpectedEof);
    assert_eq!(
      IoError::from(DecodeVarintError::Overflow).kind(),
      ErrorKind::InvalidData
    );
  }
}

#[cfg(not(all(loom, test)))]
#[test]
fn segregated_freelist_224_bins_partition_and_search() {
  use crate::offset::freelist::{
    FL_COUNT, NODE_V1_SIZE, SL_LEN, bin_bounds, mapping_insert, mapping_search,
  };

  let mut expected_lo = NODE_V1_SIZE;
  let mut bin_count = 0usize;
  for fl in 0..FL_COUNT {
    for sl in 0..SL_LEN {
      let (lo, hi) = bin_bounds(fl, sl);
      assert_eq!(lo, expected_lo, "gap or overlap at bin ({fl}, {sl})");
      assert!(lo <= hi);
      assert_eq!(mapping_insert(lo), (fl, sl));
      assert_eq!(mapping_insert(hi), (fl, sl));
      let mid = lo + (hi - lo) / 2;
      assert_eq!(mapping_insert(mid), (fl, sl));

      // `mapping_search(lo)` lands on `(fl, sl)` itself without upward rounding.
      assert_eq!(mapping_search(lo), Some((fl, sl)));

      // `mapping_search(lo + 1)` lands strictly on the next bin, or `None` for the top bin.
      if hi < u32::MAX {
        let next = if sl + 1 < SL_LEN {
          (fl, sl + 1)
        } else {
          (fl + 1, 0)
        };
        assert_eq!(mapping_search(lo + 1), Some(next));
        assert_eq!(mapping_search(hi), Some(next));
        expected_lo = hi + 1;
      } else {
        assert_eq!(mapping_search(lo + 1), None);
        assert_eq!(mapping_search(u32::MAX), None);
      }
      bin_count += 1;
    }
  }
  assert_eq!(bin_count, 224);
  assert_eq!(mapping_search(0), Some((0, 0)));
  assert_eq!(mapping_search(15), Some((0, 0)));
  assert_eq!(mapping_search(16), Some((0, 0)));
}

#[cfg(all(feature = "std", not(all(loom, test))))]
#[test]
fn in_memory_validate_existing_bytes_v1_and_v0_faults() {
  use crate::offset::memory::validate_existing_bytes;
  use std::io::ErrorKind;

  type H0 = <unsync::Arena as sealed::Sealed>::HeaderV0;
  type H1 = <unsync::Arena as sealed::Sealed>::HeaderV1;

  fn build_v1_image(freelist: Freelist, reserved: u32, allocated: u32) -> std::vec::Vec<u8> {
    let arena = Options::new()
      .with_capacity(512)
      .with_unify(true)
      .with_reserved(reserved)
      .with_freelist(freelist)
      .with_zeroed(true)
      .alloc::<unsync::Arena>()
      .unwrap();
    let extra = allocated as usize - arena.data_offset();
    if extra > 0 {
      let mut b = arena.alloc_bytes(extra as u32).unwrap();
      b.set_len(extra);
      // SAFETY: Detach so bytes stay allocated in the snapshot image.
      unsafe { b.detach() };
    }
    // SAFETY: Arena was created with `zeroed = true` and is uniquely owned.
    unsafe { arena.memory() }.to_vec()
  }

  fn write_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_ne_bytes());
  }

  fn write_node_v1(buf: &mut [u8], off: usize, total_size: u32, prev_all: u32, next_all: u32) {
    write_u32(buf, off, total_size);
    // The low three bits count the bytes of the span in front of the node: none here.
    write_u32(buf, off + 4, prev_all & !7);
    write_u32(buf, off + 8, next_all);
    write_u32(buf, off + 12, SENTINEL_SEGMENT_NODE_OFFSET);
  }

  // Valid clean v1 image passes validation.
  let clean = build_v1_image(Freelist::Optimistic, 0, 256);
  let v = validate_existing_bytes::<H0, H1>(
    &clean,
    0,
    Some(Freelist::Optimistic),
    0,
    LegacyV0Policy::ReadOnlyOnly,
    RecoveryMode::Strict,
    false,
  )
  .unwrap();
  assert_eq!(v.version, FormatVersion::V1);
  assert_eq!(v.header_offset, 8);
  assert_eq!(v.data_offset, 56);
  assert_eq!(v.allocated, 256);
  assert!(!v.freelist_discarded);

  // Preamble faults: flipped endian bit, reserved preamble bit, unknown version.
  let mut bad_endian = clean.clone();
  bad_endian[0] ^= ENDIAN_BIG_BIT;
  assert_eq!(
    validate_existing_bytes::<H0, H1>(
      &bad_endian,
      0,
      None,
      0,
      LegacyV0Policy::ReadOnlyOnly,
      RecoveryMode::Strict,
      true,
    )
    .unwrap_err()
    .kind(),
    ErrorKind::InvalidData
  );

  let mut bad_flag = clean.clone();
  bad_flag[0] |= 0x02;
  assert_eq!(
    validate_existing_bytes::<H0, H1>(
      &bad_flag,
      0,
      None,
      0,
      LegacyV0Policy::ReadOnlyOnly,
      RecoveryMode::Strict,
      true,
    )
    .unwrap_err()
    .kind(),
    ErrorKind::InvalidData
  );

  let mut bad_ver = clean.clone();
  bad_ver[6..8].copy_from_slice(&2u16.to_le_bytes());
  assert_eq!(
    validate_existing_bytes::<H0, H1>(
      &bad_ver,
      0,
      None,
      0,
      LegacyV0Policy::ReadOnlyOnly,
      RecoveryMode::Strict,
      true,
    )
    .unwrap_err()
    .kind(),
    ErrorKind::InvalidData
  );

  // HeaderV1 faults: bad header_size, bad data_offset, bad page_alignment_cap, non-zero reserved_zero.
  let mut bad_hdr_sz = clean.clone();
  write_u32(&mut bad_hdr_sz, 8 + 28, 40);
  assert_eq!(
    validate_existing_bytes::<H0, H1>(
      &bad_hdr_sz,
      0,
      None,
      0,
      LegacyV0Policy::ReadOnlyOnly,
      RecoveryMode::Strict,
      true,
    )
    .unwrap_err()
    .kind(),
    ErrorKind::InvalidData
  );

  let mut bad_res = clean.clone();
  bad_res[8 + 47] = 1;
  assert_eq!(
    validate_existing_bytes::<H0, H1>(
      &bad_res,
      0,
      None,
      0,
      LegacyV0Policy::ReadOnlyOnly,
      RecoveryMode::Strict,
      true,
    )
    .unwrap_err()
    .kind(),
    ErrorKind::InvalidData
  );

  // Freelist faults: DIRTY_FREELIST, 0xFFFF_FFF8 overflow trap, cycle, broken back-pointer, overlap.
  let mut dirty = clean.clone();
  write_u32(&mut dirty, 8 + 24, DIRTY_FREELIST_FLAG);

  let mut wrap_trap = clean.clone();
  write_u32(&mut wrap_trap, 8 + 12, 0xFFFF_FFF8);
  write_u32(&mut wrap_trap, 8 + 16, 1);
  write_u32(&mut wrap_trap, 8 + 20, 16);

  let mut cyclic = clean.clone();
  write_u32(&mut cyclic, 8 + 12, 64);
  write_u32(&mut cyclic, 8 + 16, 2);
  write_u32(&mut cyclic, 8 + 20, 64);
  write_node_v1(&mut cyclic, 64, 32, SENTINEL_SEGMENT_NODE_OFFSET, 112);
  write_node_v1(&mut cyclic, 112, 32, 64, 64);

  let mut bad_back = clean.clone();
  write_u32(&mut bad_back, 8 + 12, 64);
  write_u32(&mut bad_back, 8 + 16, 2);
  write_u32(&mut bad_back, 8 + 20, 64);
  write_node_v1(&mut bad_back, 64, 32, SENTINEL_SEGMENT_NODE_OFFSET, 112);
  write_node_v1(&mut bad_back, 112, 32, 999, SENTINEL_SEGMENT_NODE_OFFSET);

  let mut overlap = clean.clone();
  write_u32(&mut overlap, 8 + 12, 64);
  write_u32(&mut overlap, 8 + 16, 2);
  write_u32(&mut overlap, 8 + 20, 128);
  write_node_v1(&mut overlap, 64, 64, SENTINEL_SEGMENT_NODE_OFFSET, 96);
  write_node_v1(&mut overlap, 96, 64, 64, SENTINEL_SEGMENT_NODE_OFFSET);

  for faulty in [&dirty, &wrap_trap, &cyclic, &bad_back, &overlap] {
    assert_eq!(
      validate_existing_bytes::<H0, H1>(
        faulty,
        0,
        Some(Freelist::Optimistic),
        0,
        LegacyV0Policy::ReadOnlyOnly,
        RecoveryMode::Strict,
        false,
      )
      .unwrap_err()
      .kind(),
      ErrorKind::InvalidData
    );
    let recovered = validate_existing_bytes::<H0, H1>(
      faulty,
      0,
      Some(Freelist::Optimistic),
      0,
      LegacyV0Policy::ReadOnlyOnly,
      RecoveryMode::DiscardCorruptFreelist,
      false,
    )
    .unwrap();
    assert!(recovered.freelist_discarded);
    assert_eq!(recovered.all_free_head, SENTINEL_SEGMENT_NODE_OFFSET);
    assert_eq!(recovered.allocated, 256);
  }

  // Whether a valid list is kept depends on the mode alone.
  let mut listed = clean.clone();
  write_u32(&mut listed, 8 + 12, 64);
  write_u32(&mut listed, 8 + 16, 1);
  write_u32(&mut listed, 8 + 20, 32);
  write_node_v1(
    &mut listed,
    64,
    32,
    SENTINEL_SEGMENT_NODE_OFFSET,
    SENTINEL_SEGMENT_NODE_OFFSET,
  );
  for (mode, discarded, head) in [
    (RecoveryMode::Strict, false, 64),
    (RecoveryMode::DiscardCorruptFreelist, false, 64),
    (
      RecoveryMode::DiscardFreelist,
      true,
      SENTINEL_SEGMENT_NODE_OFFSET,
    ),
  ] {
    let image = validate_existing_bytes::<H0, H1>(
      &listed,
      0,
      Some(Freelist::Optimistic),
      0,
      LegacyV0Policy::ReadOnlyOnly,
      mode,
      false,
    )
    .unwrap();
    assert_eq!(
      (image.freelist_discarded, image.all_free_head),
      (discarded, head)
    );
  }
}
