# Migrating from 0.6 to 0.7

The previous releases were `rarena-allocator 0.6.0` and `rarena 0.4.0`. In `0.7.0`, both crates share one version number, the main types lie flat at the crate root, and the library has two orthogonal surfaces:

- **`arena`** (enabled by default): arenas in memory (`Arena`, `LocalArena`) that implement `core::alloc::Allocator` for `Vec`, `Box`, and other allocator-aware collections.
- **`segment`** (opt-in): everything that existed in `0.6.0` / `0.4.0` — lock-free and single-threaded offset-addressed segments (`Segment`, `LocalSegment`), including file-backed persistence.

In 0.6, `sync::Arena` was what is `Segment` now, and `unsync::Arena` is `LocalSegment`. `rarena` 0.4 had everything in its module `allocator`; now it has the same names at its root as `rarena-allocator`. If you are upgrading an existing `0.6.0` / `0.4.0` caller, work through the sections below in order.

---

## 1. Type names, feature flags, and module paths

What 0.6 had is now behind the feature `segment`, which is not on by default. `memmap` does not turn on `std` any more, and it needs `segment`; enable each feature explicitly.

| 0.6 | 0.7 |
|---|---|
| `sync::Arena` | `Segment` (root and `segment::Segment`) |
| `unsync::Arena` | `LocalSegment` (root and `segment::LocalSegment`) |
| `Options` | `SegmentOptions` (root and `segment::SegmentOptions`) |
| `Allocator` | `segment::AnySegment` |
| `ArenaPosition` | `segment::Position` |

**Before (0.6):**

```toml
[dependencies]
rarena-allocator = { version = "0.6", features = ["memmap"] }
```

```rust
use rarena_allocator::{Allocator, Options, sync::Arena};
```

**After (0.7):**

```toml
[dependencies]
rarena-allocator = { version = "0.7", default-features = false, features = ["std", "segment", "memmap"] }
```

```rust
use rarena_allocator::{Segment, SegmentOptions, segment::AnySegment};
```

For `no_std` with `alloc`, use `default-features = false, features = ["alloc", "segment"]`.

With `tracing`, the events carry module paths under `rarena_allocator::segment::…` instead of `rarena_allocator::sync` and `rarena_allocator::unsync`, so update any filter that names them.

Minimum supported Rust version is now **Rust 1.100** (edition 2024).

---

## 2. Lifetime parameter on `Segment` and `LocalSegment`

Both `Segment<'a>` and `LocalSegment<'a>` now carry a lifetime `'a` naming how long their backing memory lives.

- All constructors from 0.6 (`SegmentOptions::alloc`, `map_anon`, `map_mut`, `map`, `map_copy`, `map_copy_read_only`) own their backing memory and return `Segment<'static>` / `LocalSegment<'static>`.
- New `SegmentOptions::in_slice` borrows a `&'a mut [MaybeUninit<u8>]` and returns `Segment<'a>` / `LocalSegment<'a>`.
- Type aliases, struct fields, and function signatures must name the lifetime:

**Before (0.6):**

```rust
struct Store {
    arena: sync::Arena,
}
```

**After (0.7):**

```rust
struct Store {
    segment: Segment<'static>,
}
```

Turbofish calls such as `opts.alloc::<Segment>()` continue to work where the lifetime is inferred as `'static`, or you can write `opts.alloc::<Segment<'static>>()`.

---

## 3. On-disk file format v1 and opening 0.4–0.6 files

New file-backed segments use **format v1** (a 48-byte header instead of 24 bytes, enabling `O(1)` size-class freelists and opening under either freelist policy).

- **Reading existing v0 files (0.4–0.6):** opens automatically for reading (`map`, `map_copy_read_only`).
- **Writing to existing v0 files:** refused by default so older images are not modified silently. Opt in explicitly with `LegacyV0Policy::ReadWriteCompat`:

```rust
use rarena_allocator::{Segment, SegmentOptions, segment::LegacyV0Policy};

let segment = unsafe {
    SegmentOptions::new()
        .with_read(true)
        .with_write(true)
        .with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)
        .map_mut::<Segment<'static>, _>("existing_v0.db")?
};
```

- **Creating new files in v0 format** (for downgrade compatibility): set `SegmentOptions::with_format_version(FormatVersion::V0)`.
- **Untrusted files:** pass `SegmentOptions::with_recovery_mode(RecoveryMode::DiscardFreelist)` to ignore a stored freelist instead of trusting its offsets.
- **Explicit flush-and-close:** prefer `segment.close()?` over relying on `Drop`, because `Drop` cannot return I/O errors.

---

## 4. Uninitialized vs zeroed allocations

`alloc_bytes` and `alloc_aligned_bytes` no longer zero-fill their memory by default.

| 0.6 call | 0.7 equivalent (zeroed) | 0.7 fast path (uninitialized) |
|---|---|---|
| `arena.alloc_bytes(n)` | `segment.alloc_bytes_zeroed(n)` (or `SegmentOptions::with_zeroed(true)`) | `segment.alloc_uninit(n)` + `put_slice` + `commit()` |
| `arena.alloc_aligned_bytes::<T>(n)` | `segment.alloc_aligned_bytes_zeroed::<T>(n)` | `segment.alloc_uninit_aligned(n, align)` + `commit()` |

---

## 5. `unsafe` raw readers and safe `ReadOnlyView`

On a writable `AnySegment`, `memory`, `data`, `allocated_memory`, `checksum`, and all `get_*` methods are now `unsafe`, because another handle or thread may concurrently mutate the same bytes.

- If you hold a read-only segment (for example from `SegmentOptions::map` or `map_copy_read_only`, or after sealing writes), call `segment.as_read_only()?` to obtain a `ReadOnlyView`, which exposes safe `memory()`, `data()`, `get_bytes(...)`, `get_aligned_bytes(...)`, `get_pointer(...)`, and `checksum(...)` methods.
- On a writable segment where you guarantee no concurrent write overlaps the read range, wrap the read in an `unsafe` block and document the invariant.

---

## 6. Checksums, freelist defaults, and `dealloc`

- **`checksum`:** now takes any `core::hash::BuildHasher`. The re-export of `dbutils::checksum` has been removed.
- **Default freelist policy:** changed from `Freelist::Optimistic` to `Freelist::Pessimistic` (best-fit) to prevent fragmentation under steady replacement. Set `.with_freelist(Freelist::Optimistic)` explicitly if you want the old policy.
- **`AnySegment::dealloc`:** now returns `true` when bytes are accounted as discarded as well as when reinserted into the freelist.
- **`Buffer` trait:** now sealed.

---

## 7. Removed APIs and renamed options/errors

| 0.6 API | 0.7 replacement |
|---|---|
| `Options::{map,map_mut,map_copy,map_copy_read_only}_with_path_builder` | Build the `PathBuf` first and pass it to `SegmentOptions::{map,map_mut,map_copy,map_copy_read_only}`. The `either` re-export is removed. |
| `varing` error types in public signatures | Crate-owned `InsufficientData`, `InsufficientSpace`, `DecodeVarintError`; `Error::DecodeVarintError` -> `Error::DecodeVarint(DecodeVarintError)`. |
| `Options::with_huge(Some(21))` | `SegmentOptions::with_huge_pages(HugePagePolicy::Explicit2MiB)` (or `HugePagePolicy::Transparent` / `ExplicitShift(n)`). Use `with_huge_page_fallback(HugePageFallback::Error)` to fail instead of falling back to regular pages. |
| `Options::with_populate(true)` | `SegmentOptions::with_prefault(PreFault::All)` |
| `mlock` / `munlock` silent no-op on Windows or heap arenas | Returns `Err` with `ErrorKind::Unsupported` (or `ErrorKind::QuotaExceeded` if `RLIMIT_MEMLOCK` refuses the lock). On Windows, `with_lock_meta(true)` fails when mapping a file. |
| `unsync::Arena::truncate` ending the process when there is no memory for an arena on the heap | With `memmap`, `LocalSegment::truncate` returns the error. `LocalSegment::try_truncate` is new, works with every set of features, and returns `Error::OutOfMemory`, `Error::Io` or `Error::InsufficientSpace`. |

---

## 8. Adopting the new `arena` allocators (optional)

If you previously used `0.6` only as an in-memory allocator for Rust values, `0.7.0` adds root-exported `Arena` / `LocalArena` types (`HybridArena`, `LocalHybridArena`, `LocalTlsfArena`, `LocalEpochArena`, and custom `arena::Config` types) implementing `core::alloc::Allocator` directly for `Vec::new_in`, `Box::new_in`, and stack slices via `LocalArena::try_from_slice`. See the examples in [`rarena/examples/`](rarena/examples/).
