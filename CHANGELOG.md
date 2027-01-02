# Unreleased

`arena`

- Size per-thread shared drawers by slot size (`max(64, min(256, 16 KiB / size))`, still capped at 64 KiB per class), raising small-class burst capacity while leaving classes of 256 bytes and above unchanged. With the 36 default classes, drawer table memory (`Footprint::heap_bytes`) changes from 14.2 KiB to 29.8 KiB per shard, and maximum cached bytes per thread from 1,161 KiB to 1,265 KiB.
- Size `LocalArena` slab drawers by slot size (`max(64, min(256, 16 KiB / size))`, still capped at half a page per class and 1/64th of the arena), matching the shared-drawer sizing for small classes.

# 0.7.0 (January 2nd, 2027)

The last releases are 0.6.0 of `rarena-allocator` and 0.4.0 of `rarena`. In 0.6, `sync::Arena` was
what is `Segment` now (and `unsync::Arena` is `LocalSegment`); the main types now lie flat at the
crate root, with supporting items in `arena` and `segment`. For step-by-step upgrade instructions
see [`MIGRATING.md`](MIGRATING.md). Runnable examples for `Vec`/`Box` in an arena, a stack-array
arena without a heap, and file persistence across close/reopen live in `rarena/examples/`:

| 0.6 | From 0.7.0 on | What it is |
|---|---|---|
| | **`Arena`** | an allocator (`core::alloc::Allocator`) for `Vec`, `Box` and the like, shared by threads |
| | **`LocalArena`** | the same for one thread |
| `sync::Arena` | **`Segment`** | one block of memory that keeps data and finds it again by its position; it can lie on the heap, in a map, in a file that is opened again, or in a slice of the caller |
| `unsync::Arena` | **`LocalSegment`** | the same for one thread |
| `Options` | **`SegmentOptions`** | how a segment is made; **`ArenaOptions`** is the same for an arena |

`segment`, BREAKING CHANGES

- What 0.6 had stands behind the feature `segment`, which is not on by default. `sync::Arena` is `Segment`
  (and `segment::Segment`), `unsync::Arena` is `LocalSegment`, `Allocator` is `segment::AnySegment`, `Options` is
  `SegmentOptions`, and `ArenaPosition` is `segment::Position`. `memmap` needs `segment` and `std`, and turns neither
  of them on.
- `Segment` and `LocalSegment` have a lifetime, which is how long their memory is there. Every
  constructor of 0.6 gives a `Segment<'static>`: write that as the type of a field, or as what a function
  returns. `alloc::<Segment>()` goes on as it is.
- The oldest compiler is Rust 1.100.
- A new file has format v1. Its header has 48 bytes instead of 24, so its data begins 24 bytes later. A
  file of 0.4 to 0.6 still opens, but only for reading, unless
  `with_legacy_v0_policy(LegacyV0Policy::ReadWriteCompat)` is set. It keeps its format, and
  `with_format_version(FormatVersion::V0)` makes a new file in it.
- `alloc_bytes` and `alloc_aligned_bytes` do not fill their bytes with zeros any more. `alloc_bytes_zeroed`
  does, and so do all of them with `SegmentOptions::with_zeroed(true)`.
- `memory`, `data`, `allocated_memory`, `checksum` and all `get_*` of an `AnySegment` are `unsafe`, because
  somebody else can write to the same bytes meanwhile. The view that `as_read_only` gives of a read-only
  arena has them as safe functions.
- `checksum` takes a `core::hash::BuildHasher`. The re-export of `dbutils::checksum` is gone.
- The default free list policy is `Freelist::Pessimistic` (best fit). It was `Freelist::Optimistic`.
- `AnySegment::dealloc` returns `true` for bytes that it has counted as discarded.
- `Buffer` is sealed.
- `SegmentOptions::{map, map_mut, map_copy, map_copy_read_only}_with_path_builder` are gone, and so is the
  re-export of `either`. Build the path first.
- No type of `varing` is left in the interface. `InsufficientData` and `InsufficientSpace` are types
  of this crate, `put_*_varint` returns the latter, and `get_*_varint` of a buffer returns the new
  `DecodeVarintError`. `Error::DecodeVarintError` is now `Error::DecodeVarint(DecodeVarintError)`.
- `mlock` and `munlock` fail with `ErrorKind::Unsupported` on Windows and for an arena on the heap,
  where they returned `Ok` and did nothing. On Windows, `with_lock_meta(true)` makes a constructor
  fail that maps a file.
- `SegmentOptions::with_huge(Some(21))` is now `with_huge_pages(HugePagePolicy::Explicit2MiB)`, and any
  other exponent from 12 to 31 `HugePagePolicy::ExplicitShift`. The capacity becomes a multiple of
  the page. Without such pages the arena gets regular ones, unless
  `with_huge_page_fallback(HugePageFallback::Error)` is set.
- `SegmentOptions::with_populate(true)` is now `with_prefault(PreFault::All)`.
- `mlock` fails with `ErrorKind::QuotaExceeded` if the system refuses the lock.
- `Error` has two more kinds, `OutOfMemory` and `Io`.
- With `tracing`, the events carry module paths under `rarena_allocator::segment::…`, so a filter that names
  `rarena_allocator::sync` or `rarena_allocator::unsync` has to be changed.

`segment`, FEATURES

- `alloc_uninit` reserves memory that nobody has written to, and `commit` hands it out. `alloc_contiguous`
  reserves room for several values at once.
- `SubBump` takes a chunk of an arena for one thread, which then allocates from it without an atomic
  operation.
- `SegmentOptions::in_slice` makes an arena in memory of yours: in an array on the stack, in a part of a `Vec`, or
  in a block of another arena. It borrows the slice until its last handle is gone, and
  `LocalSegment::truncate` can give it more or less of the slice.
- With format v1, the free spans are in lists by size, so finding one is `O(1)`.
- `SegmentOptions::with_huge_pages(HugePagePolicy::Transparent)`: on Linux, an anonymous arena begins at a
  huge page and gets them wherever the system has one, without any setup. `AnySegment::huge_pages`
  tells what an arena got.
- `SegmentOptions::with_prefault` brings the pages of an arena into RAM beforehand. `SegmentOptions::with_mlock`
  locks the whole arena there. If the system refuses the lock, the constructors and
  `LocalSegment::truncate` return an error with the limit in its text.
- `AnySegment::close` writes the arena to its file and reports the error that dropping it cannot.
- `RecoveryMode::DiscardFreelist` ignores the free list that a file stores, valid or not. Use it for
  a file that is not trusted: a valid list can name bytes that are still in use.
- `SubBump::arena` and `SubBumpOwned::arena`.

`segment`, FIXES

- An anonymous arena over huge pages gives its pages back when it is dropped or grows. They stayed
  taken until the process ended if the capacity was not a multiple of the page.
- A constructor that fails removes the file that it has created. So no other process may open the path
  before the constructor has returned.
- `SegmentOptions::map` and `map_copy_read_only` open a file for reading alone, so nobody needs the right to
  write to it. `with_append(false)` and `with_truncate(false)` do not turn on `with_write` any more.
- Without memory for an arena on the heap, `SegmentOptions::alloc` and, with `memmap`, `LocalSegment::truncate`
  return an error. They ended the process. `LocalSegment::try_truncate` is new, and returns an error with every set
  of features.
- An arena that keeps replacing its objects no longer decays into free spans that are too small for
  any request. Free neighbours are joined before an allocation fails, and a freed span loses none of
  its bytes.
- A v1 file opens under either list policy, whichever it was made with.
- The order of writes that `AnySegment` documents survives a loss of power.
- A loss of power while a file is created no longer leaves one that is refused for ever. The header
  of a new arena is on disk when the constructor returns. With `with_create(true)` and a capacity, a
  file that has nothing but zeros where the arena goes is treated as a new one.

`arena`, NEW

Arenas in memory that implement `core::alloc::Allocator`: a `Box`, a `Vec` and every other collection that
takes an allocator can live in one. The feature `arena` is on by default.

- `LocalArena` is for one thread, and threads share an `Arena`. Either takes one region of memory from the
  system, from the global allocator or from you, and hands out blocks from nothing else. Without `std` and
  `alloc`, a `LocalArena` works on a slice.
- There are three engines: `Slab` for small objects of a few sizes, `Tlsf` for blocks of any size, and `Epoch`
  for blocks that go at about the same time. An arena has one, two or all three of them over the same memory,
  and each of the seven combinations has a name, `LocalHybridArena` for example.
- An arena keeps the small blocks that were freed last at hand and gives them out again first. In an `Arena`
  each thread has its own, so most of its blocks take no lock, and those of other threads go back to them many at
  a time. A thread gives its blocks back to their pages before the arena refuses it anything, and `SlabStats`
  counts them.
- An `Arena` can refuse a block although memory is free, because another thread that sleeps keeps what it has
  at hand. All threads together have at most an eighth of the arena there. With
  `SyncOptions::with_thread_cache(false)` and with `ArenaOptions::strict` they have nothing. Then each block takes a
  lock, and a small one two to seven times as long.
- An arena takes back what it keeps without need before it refuses a block. Then it looks at everything that is
  free, every run of granules and every block in the TLSF spans of the caller, for a place at the alignment that
  was asked for. A block that grows and finds none can still stay where it is, also one from the shard of
  another thread. One that becomes shorter needs no other place, so `Vec::shrink_to_fit` works in a full arena.
- A type of yours that implements `Config` fixes the rest at compile time: size classes, the length of a
  granule, metrics, and whether a full arena asks the global allocator.
- `ArenaOptions` say how an arena is made: capacity, huge pages, pages that are in RAM beforehand, `mlock`, memory
  that is overwritten when it is freed, and the limits of each engine. `ArenaOptions::strict` is for an arena whose
  memory is there and locked before the constructor returns. From then on, it asks neither the system nor the
  global allocator for memory.
- `footprint` tells how much memory an arena takes, before there is one. It finds every mistake in the options
  that the constructor finds.
- `&`, `Rc` and `Arc` of an arena are allocators too. `thread_local_arena!` and `static_arena!` make types
  without a size that stand for an arena. `EpochView` leads to the epoch engine alone.
- `reset` empties an arena with every block that was forgotten. `try_destroy` returns an arena that still has a
  live block. Dropping such an arena loses its memory, and `losses` counts it.
- `stats`, `take_diagnostics` and `purge` tell what an arena holds and give memory back. With the features
  `tracing` and `serde`, the numbers are events or can be serialized.

# 0.1.2 (January 6th, 2022)

FEATURES


