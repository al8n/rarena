# 0.7.0 (UNRELEASED)

The last releases are 0.6.0 of `rarena-allocator` and 0.4.0 of `rarena`. All that they had is in the module
`offset` now.

`offset`, BREAKING CHANGES

- The module stands behind the feature `offset`, which is not on by default. `sync::Arena` is
  `offset::sync::Arena`, and so on. `memmap` needs `offset` and `std`, and turns neither of them on.
- The oldest compiler is Rust 1.100.
- A new file has format v1. Its header has 48 bytes instead of 24, so its data begins 24 bytes later. A
  file of 0.4 to 0.6 still opens, but only for reading, unless
  `with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)` is set. It keeps its format, and
  `with_format_version(FormatVersion::V0)` makes a new file in it.
- `alloc_bytes` and `alloc_aligned_bytes` do not fill their bytes with zeros any more. `alloc_bytes_zeroed`
  does, and so do all of them with `Options::with_zeroed(true)`.
- `memory`, `data`, `allocated_memory`, `checksum` and all `get_*` of an `Allocator` are `unsafe`, because
  somebody else can write to the same bytes meanwhile. The view that `as_read_only` gives of a read-only
  arena has them as safe functions.
- `checksum` takes a `core::hash::BuildHasher`. The re-export of `dbutils::checksum` is gone.
- The default free list policy is `Freelist::Pessimistic` (best fit). It was `Freelist::Optimistic`.
- `Allocator::dealloc` returns `true` for bytes that it has counted as discarded.
- `Buffer` is sealed.
- `Options::{map, map_mut, map_copy, map_copy_read_only}_with_path_builder` are gone, and so is the
  re-export of `either`. Build the path first.
- No type of `varing` is left in the interface. `InsufficientData` and `InsufficientSpace` are types
  of this crate, `put_*_varint` returns the latter, and `get_*_varint` of a buffer returns the new
  `DecodeVarintError`. `Error::DecodeVarintError` is now `Error::DecodeVarint(DecodeVarintError)`.
- `mlock` and `munlock` fail with `ErrorKind::Unsupported` on Windows and for an arena on the heap,
  where they returned `Ok` and did nothing. On Windows, `with_lock_meta(true)` makes a constructor
  fail that maps a file.
- `Options::with_huge(Some(21))` is now `with_huge_pages(HugePagePolicy::Explicit2MiB)`, and any
  other exponent from 12 to 31 `HugePagePolicy::ExplicitShift`. The capacity becomes a multiple of
  the page. Without such pages the arena gets regular ones, unless
  `with_huge_page_fallback(HugePageFallback::Error)` is set.
- `Options::with_populate(true)` is now `with_prefault(PreFault::All)`.
- `mlock` fails with `ErrorKind::QuotaExceeded` if the system refuses the lock.
- `Error::OutOfMemory` and `Error::Io`. `unsync::Arena::try_truncate` returned
  `Error::InsufficientSpace` for every error of the system.

`offset`, FEATURES

- `alloc_uninit` reserves memory that nobody has written to, and `commit` hands it out. `alloc_contiguous`
  reserves room for several values at once.
- `SubBump` takes a chunk of an arena for one thread, which then allocates from it without an atomic
  operation.
- With format v1, the free spans are in lists by size, so finding one is `O(1)`.
- `Options::with_huge_pages(HugePagePolicy::Transparent)`: on Linux, an anonymous arena begins at a
  huge page and gets them wherever the system has one, without any setup. `Allocator::huge_pages`
  tells what an arena got.
- `Options::with_prefault` brings the pages of an arena into RAM beforehand. `Options::with_mlock`
  locks the whole arena there. If the system refuses the lock, the constructors and
  `unsync::Arena::truncate` return an error with the limit in its text.
- `Allocator::close` writes the arena to its file and reports the error that dropping it cannot.
- `RecoveryMode::DiscardFreelist` ignores the free list that a file stores, valid or not. Use it for
  a file that is not trusted: a valid list can name bytes that are still in use.
- `SubBump::arena` and `SubBumpOwned::arena`.

`offset`, FIXES

- An anonymous arena over huge pages gives its pages back when it is dropped or grows. They stayed
  taken until the process ended if the capacity was not a multiple of the page.
- A constructor that fails removes the file that it has created. So no other process may open the path
  before the constructor has returned.
- Without memory for an arena on the heap, `Options::alloc`, `try_truncate` and, with `memmap`,
  `truncate` return an error. They ended the process.
- An arena that keeps replacing its objects no longer decays into free spans that are too small for
  any request. Free neighbours are joined before an allocation fails, and a freed span loses none of
  its bytes.
- A v1 file opens under either list policy, whichever it was made with.
- The order of writes that `Allocator` documents survives a loss of power.
- A loss of power while a file is created no longer leaves one that is refused for ever. The header
  of a new arena is on disk when the constructor returns. With `with_create(true)` and a capacity, a
  file that has nothing but zeros where the arena goes is treated as a new one.

`mem` is new, no release had it before. What has changed in it is for those who have used it from the
repository.

`mem`, BREAKING CHANGES

- An arena has one type parameter, its `Config`: `LocalArena<'_, C>` and `SyncArena<'_, C>`. The
  combinations of engines, from `Slab` to `Hybrid`, are configurations with the default of everything
  else, and `LocalHybridArena<'_>` and the 13 names like it are arenas with these. A type that
  implements `Config` replaces all other parameters and what stood behind them:
  - `ON_EXHAUSTED`: `OomPolicy`, `ReturnError` and `FallbackGlobal`.
  - `SIZE_CLASSES`: `SizeClassTable`, `DefaultSlabClasses`, `GeometricClasses`, `GeometricClasses32`, and
    the parameter for the largest slot.
  - `SLOT_TRACKER`: `FreeTracker`, `IntrusiveFreelist` and `BitmapTracker`.
  - `GRANULE_SHIFT`, `EPOCH_TAIL_REUSE` and `EPOCH_AUTO_RESET`: the parameters for the size of a page and
    for the two switches of the epoch engine.
  - `type Metrics`: `MetricsPolicy`.
- The TLSF profiles are `FullTlsf` and `CompactTlsf` on every target, and a parameter of the engines:
  `Hybrid<CompactTlsf>`.
- `Rc` and `Arc` of an arena replace `LocalHandle`, `SyncHandle` and their aliases. `EpochView` replaces
  the handles and the references to the epoch engine.
- `thread_local_arena!` replaces `define_tls_arena!`, and names a configuration instead of a backend. Its
  handles have `init`, `with`, `epoch` and `try_destroy`. `with` leads to all other methods.
- The control methods return their value, and no `Result`. The errors that are left are `InitError`,
  `Busy` with the number of live blocks and the arena, and `DestroyError` for a thread-local handle.
  `InitError` names the option that is wrong, and has the number of the system's error.
- `PoolStats` has the names of the new `Footprint`. `reserved_bytes`, `usable_bytes`, `metadata_bytes` and
  `descriptor_bytes` were `raw_reserved_bytes`, `usable_window_bytes`, `metadata_reserved_bytes` and
  `internal_meta_active_bytes`, and `longest_free_run` was `largest_free_span_granules`. `data_bytes` and
  `granules`, which were `user_data_bytes` and `total_data_granules`, do not count the descriptors any
  more. The tracing event has the same names.
- `Options::validate`, the 16 functions like it and `TlsfOptions::validate_composite_span` are gone.
  `footprint` of an arena type makes the checks of its constructor.
- `with_mlock(true)` locks the whole region. With `PreFault::Bytes`, it locked only that part.
- Every enum of the options and errors is `#[non_exhaustive]`. A name that is wrong in serialized
  options is an error, and one that is missing has its default.
- `SyncStats::stalled_queues_observed` and the field `sync_stalled_queues_observed` of the tracing
  event are gone. A free from another thread can be recycled as soon as it has returned, whatever
  other threads are in the middle of.
- `EpochOptions::initial_chunks` is no reserve any more. An arena gives an empty chunk back if it can
  serve a request only with that memory.
- `ArenaStats::retained_region_frees` and `retained_fallback_frees`,
  `DiagnosticsSnapshot::reentry_rejected_events`, and their fields in the tracing events are gone.
  Nothing is retained or rejected any more, see below.

`mem`, FEATURES

- `static_arena!` makes a type without a size that stands for one shared arena in a `static`.
- `footprint` tells how much memory an arena takes, before there is one.
- `Options::strict` is for an arena whose memory is there and locked before the constructor returns. From
  then on, it asks neither the system nor the global allocator for memory.
- `reset` empties a whole arena, with every block that was forgotten.
- `base`, `bounds` and `contains` tell where the memory of an arena is, and whether a block is from it.
- `try_destroy` for the local arenas. It returns an arena that still has a live block. Dropping such an
  arena loses its memory.
- `losses()`: the regions that this process has lost in that way, their bytes, and the frees through a
  thread-local handle that had no arena.
- `ArenaStats::fallback_live_bytes`, `TlsfStats::short_spans`, `EpochStats::short_chunks` and
  `DiagnosticsSnapshot::ignored_frees`, which counts the frees of pointers that the arena does not know.

`mem`, FIXES

- An arena with a pool refused sizes from 8 KiB to 1 MiB once it had no free run of 4 MiB, although it
  could be almost empty. With the default options, a shared arena refused the 16th thread. Now a TLSF
  span or an epoch chunk is only as long as it has to be if the pool has no longer run, and a block that
  fits into no span gets granules of its own.
- A local arena empties its caches before it refuses a request. An arena without a live block could
  refuse half of its capacity.
- With `FallbackGlobal`, a global allocator may itself use the local arena that calls it, at any time. A
  free that came at such a moment was dropped, and its block was lost. Only a request that the arena
  would have to pass on to the global allocator again is refused.
- A shared arena could refuse a block although the same thread had just freed enough, if another thread
  was looking for free memory at that moment.
- A thread that finds every shard of a shared arena taken no longer looks for one at each allocation.
- A shared arena with `FallbackGlobal` that is full no longer looks through all its shards at each
  allocation.
- `allocate_zeroed` of a huge block kept all other threads out of the pool while it wrote the zeros.
- Each engine takes the memory for its descriptors when the arena is made: 64 bytes for each granule. An
  engine that was used late took it from the middle of the free memory, and split it for ever.
- On Linux, an arena with `HugePagePolicy::Transparent` begins at a huge page if it is long enough for
  one. It could begin anywhere, and got one huge page less by that.
- `with_zero_on_free(true)` did not erase a block of the global allocator that grew or shrank: its old
  bytes stayed in the memory that went back. Now such a block always moves, and its old place is
  overwritten before it is freed. No release had this fault.
- `with_mlock(true)` no longer fails for explicit huge pages beyond the limit for locked memory. They
  stay in RAM without a lock, and no limit counts them.

# 0.1.2 (January 6th, 2022)

FEATURES


