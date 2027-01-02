<div align="center">
<h1>rarena-allocator</h1>
</div>
<div align="center">

Arenas in memory that are allocators, and lock-free arenas that can live in a file.

[<img alt="github" src="https://img.shields.io/badge/github-al8n/rarena--allocator-8da0cb?style=for-the-badge&logo=Github" height="22">][Github-url]
<img alt="LoC" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fgist.githubusercontent.com%2Fal8n%2F327b2a8aef9003246e45c6e47fe63937%2Fraw%2Frarena-allocator" height="22">
[<img alt="Build" src="https://img.shields.io/github/actions/workflow/status/al8n/rarena/ci.yml?logo=Github-Actions&style=for-the-badge" height="22">][CI-url]
[<img alt="codecov" src="https://img.shields.io/codecov/c/gh/al8n/rarena?style=for-the-badge&token=6R3QFWRWHL&logo=codecov" height="22">][codecov-url]

[<img alt="docs.rs" src="https://img.shields.io/badge/docs.rs-rarena--allocator-66c2a5?style=for-the-badge&labelColor=555555&logo=data:image/svg+xml;base64,PHN2ZyByb2xlPSJpbWciIHhtbG5zPSJodHRwOi8vd3d3LnczLm9yZy8yMDAwL3N2ZyIgdmlld0JveD0iMCAwIDUxMiA1MTIiPjxwYXRoIGZpbGw9IiNmNWY1ZjUiIGQ9Ik00ODguNiAyNTAuMkwzOTIgMjE0VjEwNS41YzAtMTUtOS4zLTI4LjQtMjMuNC0zMy43bC0xMDAtMzcuNWMtOC4xLTMuMS0xNy4xLTMuMS0yNS4zIDBsLTEwMCAzNy41Yy0xNC4xIDUuMy0yMy40IDE4LjctMjMuNCAzMy43VjIxNGwtOTYuNiAzNi4yQzkuMyAyNTUuNSAwIDI2OC45IDAgMjgzLjlWMzk0YzAgMTMuNiA3LjcgMjYuMSAxOS45IDMyLjJsMTAwIDUwYzEwLjEgNS4xIDIyLjEgNS4xIDMyLjIgMGwxMDMuOS01MiAxMDMuOSA1MmMxMC4xIDUuMSAyMi4xIDUuMSAzMi4yIDBsMTAwLTUwYzEyLjItNi4xIDE5LjktMTguNiAxOS45LTMyLjJWMjgzLjljMC0xNS05LjMtMjguNC0yMy40LTMzLjd6TTM1OCAyMTQuOGwtODUgMzEuOXYtNjguMmw4NS0zN3Y3My4zek0xNTQgMTA0LjFsMTAyLTM4LjIgMTAyIDM4LjJ2LjZsLTEwMiA0MS40LTEwMi00MS40di0uNnptODQgMjkxLjFsLTg1IDQyLjV2LTc5LjFsODUtMzguOHY3NS40em0wLTExMmwtMTAyIDQxLjQtMTAyLTQxLjR2LS42bDEwMi0zOC4yIDEwMiAzOC4ydi42em0yNDAgMTEybC04NSA0Mi41di03OS4xbDg1LTM4Ljh2NzUuNHptMC0xMTJsLTEwMiA0MS40LTEwMi00MS40di0uNmwxMDItMzguMiAxMDIgMzguMnYuNnoiPjwvcGF0aD48L3N2Zz4K" height="20">][doc-url]
[<img alt="crates.io" src="https://img.shields.io/crates/v/rarena-allocator?style=for-the-badge&logo=data:image/svg+xml;base64,PD94bWwgdmVyc2lvbj0iMS4wIiBlbmNvZGluZz0iaXNvLTg4NTktMSI/Pg0KPCEtLSBHZW5lcmF0b3I6IEFkb2JlIElsbHVzdHJhdG9yIDE5LjAuMCwgU1ZHIEV4cG9ydCBQbHVnLUluIC4gU1ZHIFZlcnNpb246IDYuMDAgQnVpbGQgMCkgIC0tPg0KPHN2ZyB2ZXJzaW9uPSIxLjEiIGlkPSJMYXllcl8xIiB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHhtbG5zOnhsaW5rPSJodHRwOi8vd3d3LnczLm9yZy8xOTk5L3hsaW5rIiB4PSIwcHgiIHk9IjBweCINCgkgdmlld0JveD0iMCAwIDUxMiA1MTIiIHhtbDpzcGFjZT0icHJlc2VydmUiPg0KPGc+DQoJPGc+DQoJCTxwYXRoIGQ9Ik0yNTYsMEwzMS41MjgsMTEyLjIzNnYyODcuNTI4TDI1Niw1MTJsMjI0LjQ3Mi0xMTIuMjM2VjExMi4yMzZMMjU2LDB6IE0yMzQuMjc3LDQ1Mi41NjRMNzQuOTc0LDM3Mi45MTNWMTYwLjgxDQoJCQlsMTU5LjMwMyw3OS42NTFWNDUyLjU2NHogTTEwMS44MjYsMTI1LjY2MkwyNTYsNDguNTc2bDE1NC4xNzQsNzcuMDg3TDI1NiwyMDIuNzQ5TDEwMS44MjYsMTI1LjY2MnogTTQzNy4wMjYsMzcyLjkxMw0KCQkJbC0xNTkuMzAzLDc5LjY1MVYyNDAuNDYxbDE1OS4zMDMtNzkuNjUxVjM3Mi45MTN6IiBmaWxsPSIjRkZGIi8+DQoJPC9nPg0KPC9nPg0KPGc+DQo8L2c+DQo8Zz4NCjwvZz4NCjxnPg0KPC9nPg0KPGc+DQo8L2c+DQo8Zz4NCjwvZz4NCjxnPg0KPC9nPg0KPGc+DQo8L2c+DQo8Zz4NCjwvZz4NCjxnPg0KPC9nPg0KPGc+DQo8L2c+DQo8Zz4NCjwvZz4NCjxnPg0KPC9nPg0KPGc+DQo8L2c+DQo8Zz4NCjwvZz4NCjxnPg0KPC9nPg0KPC9zdmc+DQo=" height="22">][crates-url]
[<img alt="crates.io" src="https://img.shields.io/crates/d/rarena-allocator?color=critical&logo=data:image/svg+xml;base64,PD94bWwgdmVyc2lvbj0iMS4wIiBzdGFuZGFsb25lPSJubyI/PjwhRE9DVFlQRSBzdmcgUFVCTElDICItLy9XM0MvL0RURCBTVkcgMS4xLy9FTiIgImh0dHA6Ly93d3cudzMub3JnL0dyYXBoaWNzL1NWRy8xLjEvRFREL3N2ZzExLmR0ZCI+PHN2ZyB0PSIxNjQ1MTE3MzMyOTU5IiBjbGFzcz0iaWNvbiIgdmlld0JveD0iMCAwIDEwMjQgMTAyNCIgdmVyc2lvbj0iMS4xIiB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHAtaWQ9IjM0MjEiIGRhdGEtc3BtLWFuY2hvci1pZD0iYTMxM3guNzc4MTA2OS4wLmkzIiB3aWR0aD0iNDgiIGhlaWdodD0iNDgiIHhtbG5zOnhsaW5rPSJodHRwOi8vd3d3LnczLm9yZy8xOTk5L3hsaW5rIj48ZGVmcz48c3R5bGUgdHlwZT0idGV4dC9jc3MiPjwvc3R5bGU+PC9kZWZzPjxwYXRoIGQ9Ik00NjkuMzEyIDU3MC4yNHYtMjU2aDg1LjM3NnYyNTZoMTI4TDUxMiA3NTYuMjg4IDM0MS4zMTIgNTcwLjI0aDEyOHpNMTAyNCA2NDAuMTI4QzEwMjQgNzgyLjkxMiA5MTkuODcyIDg5NiA3ODcuNjQ4IDg5NmgtNTEyQzEyMy45MDQgODk2IDAgNzYxLjYgMCA1OTcuNTA0IDAgNDUxLjk2OCA5NC42NTYgMzMxLjUyIDIyNi40MzIgMzAyLjk3NiAyODQuMTYgMTk1LjQ1NiAzOTEuODA4IDEyOCA1MTIgMTI4YzE1Mi4zMiAwIDI4Mi4xMTIgMTA4LjQxNiAzMjMuMzkyIDI2MS4xMkM5NDEuODg4IDQxMy40NCAxMDI0IDUxOS4wNCAxMDI0IDY0MC4xOTJ6IG0tMjU5LjItMjA1LjMxMmMtMjQuNDQ4LTEyOS4wMjQtMTI4Ljg5Ni0yMjIuNzItMjUyLjgtMjIyLjcyLTk3LjI4IDAtMTgzLjA0IDU3LjM0NC0yMjQuNjQgMTQ3LjQ1NmwtOS4yOCAyMC4yMjQtMjAuOTI4IDIuOTQ0Yy0xMDMuMzYgMTQuNC0xNzguMzY4IDEwNC4zMi0xNzguMzY4IDIxNC43MiAwIDExNy45NTIgODguODMyIDIxNC40IDE5Ni45MjggMjE0LjRoNTEyYzg4LjMyIDAgMTU3LjUwNC03NS4xMzYgMTU3LjUwNC0xNzEuNzEyIDAtODguMDY0LTY1LjkyLTE2NC45MjgtMTQ0Ljk2LTE3MS43NzZsLTI5LjUwNC0yLjU2LTUuODg4LTMwLjk3NnoiIGZpbGw9IiNmZmZmZmYiIHAtaWQ9IjM0MjIiIGRhdGEtc3BtLWFuY2hvci1pZD0iYTMxM3guNzc4MTA2OS4wLmkwIiBjbGFzcz0iIj48L3BhdGg+PC9zdmc+&style=for-the-badge" height="22">][crates-url]
<img alt="license" src="https://img.shields.io/badge/License-Apache%202.0/MIT-blue.svg?style=for-the-badge&fontColor=white&logoColor=f5c076&logo=data:image/svg+xml;base64,PCFET0NUWVBFIHN2ZyBQVUJMSUMgIi0vL1czQy8vRFREIFNWRyAxLjEvL0VOIiAiaHR0cDovL3d3dy53My5vcmcvR3JhcGhpY3MvU1ZHLzEuMS9EVEQvc3ZnMTEuZHRkIj4KDTwhLS0gVXBsb2FkZWQgdG86IFNWRyBSZXBvLCB3d3cuc3ZncmVwby5jb20sIFRyYW5zZm9ybWVkIGJ5OiBTVkcgUmVwbyBNaXhlciBUb29scyAtLT4KPHN2ZyBmaWxsPSIjZmZmZmZmIiBoZWlnaHQ9IjgwMHB4IiB3aWR0aD0iODAwcHgiIHZlcnNpb249IjEuMSIgaWQ9IkNhcGFfMSIgeG1sbnM9Imh0dHA6Ly93d3cudzMub3JnLzIwMDAvc3ZnIiB4bWxuczp4bGluaz0iaHR0cDovL3d3dy53My5vcmcvMTk5OS94bGluayIgdmlld0JveD0iMCAwIDI3Ni43MTUgMjc2LjcxNSIgeG1sOnNwYWNlPSJwcmVzZXJ2ZSIgc3Ryb2tlPSIjZmZmZmZmIj4KDTxnIGlkPSJTVkdSZXBvX2JnQ2FycmllciIgc3Ryb2tlLXdpZHRoPSIwIi8+Cg08ZyBpZD0iU1ZHUmVwb190cmFjZXJDYXJyaWVyIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiLz4KDTxnIGlkPSJTVkdSZXBvX2ljb25DYXJyaWVyIj4gPGc+IDxwYXRoIGQ9Ik0xMzguMzU3LDBDNjIuMDY2LDAsMCw2Mi4wNjYsMCwxMzguMzU3czYyLjA2NiwxMzguMzU3LDEzOC4zNTcsMTM4LjM1N3MxMzguMzU3LTYyLjA2NiwxMzguMzU3LTEzOC4zNTcgUzIxNC42NDgsMCwxMzguMzU3LDB6IE0xMzguMzU3LDI1OC43MTVDNzEuOTkyLDI1OC43MTUsMTgsMjA0LjcyMywxOCwxMzguMzU3UzcxLjk5MiwxOCwxMzguMzU3LDE4IHMxMjAuMzU3LDUzLjk5MiwxMjAuMzU3LDEyMC4zNTdTMjA0LjcyMywyNTguNzE1LDEzOC4zNTcsMjU4LjcxNXoiLz4gPHBhdGggZD0iTTE5NC43OTgsMTYwLjkwM2MtNC4xODgtMi42NzctOS43NTMtMS40NTQtMTIuNDMyLDIuNzMyYy04LjY5NCwxMy41OTMtMjMuNTAzLDIxLjcwOC0zOS42MTQsMjEuNzA4IGMtMjUuOTA4LDAtNDYuOTg1LTIxLjA3OC00Ni45ODUtNDYuOTg2czIxLjA3Ny00Ni45ODYsNDYuOTg1LTQ2Ljk4NmMxNS42MzMsMCwzMC4yLDcuNzQ3LDM4Ljk2OCwyMC43MjMgYzIuNzgyLDQuMTE3LDguMzc1LDUuMjAxLDEyLjQ5NiwyLjQxOGM0LjExOC0yLjc4Miw1LjIwMS04LjM3NywyLjQxOC0xMi40OTZjLTEyLjExOC0xNy45MzctMzIuMjYyLTI4LjY0NS01My44ODItMjguNjQ1IGMtMzUuODMzLDAtNjQuOTg1LDI5LjE1Mi02NC45ODUsNjQuOTg2czI5LjE1Miw2NC45ODYsNjQuOTg1LDY0Ljk4NmMyMi4yODEsMCw0Mi43NTktMTEuMjE4LDU0Ljc3OC0zMC4wMDkgQzIwMC4yMDgsMTY5LjE0NywxOTguOTg1LDE2My41ODIsMTk0Ljc5OCwxNjAuOTAzeiIvPiA8L2c+IDwvZz4KDTwvc3ZnPg==" height="22">

</div>

## Introduction

`rarena-allocator` has arenas for two purposes, each behind a feature of its own:

- **`arena`** (on by default): arenas in memory that implement `core::alloc::Allocator`. A `Box`, a `Vec` and every other collection that takes an allocator can live in one.
- **`segment`**: lock-free arenas whose blocks have an offset instead of an address. The memory can be a mapped file, which can be opened again after a restart.

## `arena`: Arenas That Are Allocators

`LocalArena` is for one thread, and threads share an `Arena`. Both take one region of memory from the system, from the global allocator or from you, and hand out blocks from nothing else.

```rust
use std::sync::Arc;
use rarena_allocator::{ArenaOptions, HybridArena, LocalHybridArena};

// 64 MiB of address space. The system gives RAM only for what is used.
let arena = LocalHybridArena::try_new(ArenaOptions::new()).unwrap();
let mut names = Vec::new_in(&arena);
names.push("in the arena");

// An `Arc` of an arena is an allocator too, so its blocks can go to other threads.
let shared = Arc::new(HybridArena::try_new(ArenaOptions::new()).unwrap());
let page = Box::new_in([0u8; 4096], shared.clone());
std::thread::spawn(move || drop(page)).join().unwrap();
assert_eq!(shared.stats().region_live_allocs(), 0);
```

An arena has up to three engines over the same memory. The seven combinations are types, and each has an alias for either arena, such as `LocalSlabArena` and `TlsfEpochArena`:

| Engine  | Good for                                                                        |
|---------|---------------------------------------------------------------------------------|
| `Slab`  | Small objects of a few sizes, up to 8 KiB by default                            |
| `Tlsf`  | Blocks of any size, each of which is freed on its own                           |
| `Epoch` | Blocks that go at about the same time. `arena.epoch()` is the way to this engine |

- **Blocks at hand**: a `LocalArena` keeps up to 64 freed blocks of each size class (or up to 256 within 16 KiB for smaller classes, still at most half a page and a 64th of the arena), and the next allocations of the class take them. They go back to their pages before the arena refuses anything, and `SlabStats` counts them. In an `Arena` each thread has its own (up to 64 blocks and 64 KiB per class, or up to 256 blocks within 16 KiB for smaller classes), so most of its blocks take no lock, and those of other threads go back to them many at a time. There, **a block can be refused although memory is free**: a thread that sleeps keeps what it has at hand. `SyncOptions::thread_cache` tells more, and turns it off.
- **`Config`** is where a type of yours fixes the size classes, the length of a granule, the metrics, and whether a full arena asks the global allocator.
- **`ArenaOptions`** say the rest when an arena is made: capacity, huge pages, `mlock`, and the limits of each engine. `ArenaOptions::strict` is for an arena that never waits for memory later, and `footprint` tells beforehand how much memory one takes.
- **`thread_local_arena!`** and **`static_arena!`** make an allocator without a size, for collections that should not carry a pointer.
- **Without `std` and `alloc`**, a `LocalArena` works on a slice of yours.

## `segment`: Arenas Whose Blocks Have an Offset

### Key Features

- **Lock-free allocation**: New blocks come from the end of the arena by an atomic operation. Only the free list has a guard, which one thread holds at a time
- **Memory from anywhere**: The heap, the system, a file, or a slice of yours
- **Reuse**: Freed segments are kept in lists by size, so that finding one is `O(1)`, and neighbours are joined before an allocation fails
- **Persistence**: File-backed arenas can be reopened and recovered
- **`no_std` support**: Works without the standard library (with the `alloc` feature)
- **Thoroughly tested**: Validated with [miri](https://github.com/rust-lang/miri), [loom](https://github.com/tokio-rs/loom), and sanitizers

### Arena Types

- **`Segment`** -- Thread-safe, can be shared across threads (`Send + Sync`). Uses atomic operations for lock-free allocation.
- **`LocalSegment`** -- Single-threaded, lower overhead. Not `Send` or `Sync`.

Both implement the `AnySegment` trait, which provides methods for allocating bytes, typed values, and aligned memory, as well as reading/writing integers in various byte orders and LEB128 varint encoding.

### Quick Start

```rust
use rarena_allocator::{Segment, SegmentOptions, segment::AnySegment};

// Create a thread-safe arena with 1MB capacity
let arena = SegmentOptions::new()
    .with_capacity(1024 * 1024)
    .alloc::<Segment>()
    .unwrap();

// Allocate bytes from the arena
let mut bytes = arena.alloc_bytes(256).unwrap();
bytes.fill(42);

// Clone is cheap -- arenas are reference-counted
let arena2 = arena.clone();
std::thread::spawn(move || {
    let _ = arena2.alloc_bytes(128).unwrap();
});
```

### Where an Arena Lies

| Memory     | Constructor                                                    | What it is                                                                                |
|------------|----------------------------------------------------------------|-------------------------------------------------------------------------------------------|
| The heap   | `SegmentOptions::alloc`                                               | One block of the global allocator                                                         |
| The system | `SegmentOptions::map_anon`                                            | An anonymous memory map. It can have huge pages and be locked in RAM                      |
| A file     | `SegmentOptions::map_mut`, `map`, `map_copy` and `map_copy_read_only` | A map of the file, which can be opened again after a restart                              |
| Yours      | `SegmentOptions::in_slice`                                            | A slice that the arena borrows: an array, a part of a `Vec`, or a block of another arena  |

An array on the stack, for example:

```rust
use std::mem::MaybeUninit;
use rarena_allocator::{Segment, SegmentOptions, segment::AnySegment};

let mut memory = [MaybeUninit::<u8>::uninit(); 4096];
let arena = SegmentOptions::new().in_slice::<Segment>(&mut memory).unwrap();

// The threads of a scope share it like any other.
std::thread::scope(|scope| {
    let arena = arena.clone();
    scope.spawn(move || {
        let mut bytes = arena.alloc_bytes(5).unwrap();
        bytes.put_slice(b"hello").unwrap();
    });
});
drop(arena);

// The array is yours again.
memory[0].write(1);
```

**The type of an arena says how long its memory is there.** One with memory of its own is an `Segment<'static>`, and that is what to write as the type of a field. One in a slice is an `Segment<'a>`. The compiler holds the slice until the last handle is gone: every clone, and every buffer that has one.

### File-backed Arena (Persistence)

```rust,ignore
use rarena_allocator::{Segment, SegmentOptions, segment::AnySegment};

// Create a file-backed arena
let arena = unsafe {
    SegmentOptions::new()
        .with_capacity(1024 * 1024)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<Segment, _>("my_arena.db")
        .unwrap()
};

let mut record = arena.alloc_uninit(5).unwrap();
record.put_slice(b"hello").unwrap();
let offset = record.commit().offset() as usize;

// Write everything to the file. Dropping the arena does that too, but cannot report an error.
arena.close().unwrap();

// Reopen later to recover the data
let arena = unsafe {
    SegmentOptions::new()
        .with_read(true)
        .with_write(true)
        .map_mut::<Segment, _>("my_arena.db")
        .unwrap()
};
assert_eq!(unsafe { arena.get_bytes(offset, 5) }, b"hello");
```

### Freelist Strategies

The allocation policy first tries the main (bump) allocator, which is increase-only and very fast. When the main memory is exhausted, the arena falls back to a freelist of previously deallocated segments. Before an allocation fails, free segments that touch each other are joined, and the arena tries once more.

1. **None**

   Freelist disabled. Once main memory is consumed, no further allocation is possible.

2. **Optimistic**

   Takes the largest free segment. This splits the largest one for every request, so an arena that keeps replacing its objects soon has no large segment left. Use it when little is freed.

   ```text
   freelist: 100 -> 96 -> 50

   alloc(20): pop head (100), return 20, reinsert remaining 80
   result:   96 -> 80 -> 50
   ```

3. **Pessimistic** (the default)

   Takes the smallest free segment that fits (best-fit).

   ```text
   freelist: 42 -> 84 -> 100

   alloc(50): find first fit (84), return 50, reinsert remaining 34
   result:   34 -> 42 -> 100
   ```

Remaining segments are reinserted only if they are larger than `SegmentOptions::minimum_segment_size()`.

### Memory Layout

- **Pure layout** -- Used on the heap, in an anonymous mmap and in a slice. Cannot be recovered across restarts.

  ```text
  +---------------------------+--------+
  |          1 byte           | ...... |
  +---------------------------+--------+
  | reserved (null pointer)   |  data  |
  +---------------------------+--------+
  ```

- **Unify layout** -- Used for file-backed persistence. Enabled via `SegmentOptions::with_unify(true)`.

  ```text
  +---------------------------+-----------+----------+-----------+---------+----------+--------+
  |          1 byte           |  1 byte   | 2 bytes  |  2 bytes  | 2 bytes | 48 bytes | ...... |
  +---------------------------+-----------+----------+-----------+---------+----------+--------+
  | reserved (null pointer)   | freelist  |  magic   | ext. ver. | version |  header  |  data  |
  +---------------------------+-----------+----------+-----------+---------+----------+--------+
  ```

## Installation

```toml
[dependencies]
rarena-allocator = "0.7"
```

### Feature Flags

| Feature          | Default | Description                                                                      |
|------------------|---------|----------------------------------------------------------------------------------|
| `std`            | Yes     | Standard library support (independent capability tier)                           |
| `alloc`          | No      | `no_std` with `alloc` crate (independent capability tier)                        |
| `arena`            | Yes     | Arenas in memory that implement `core::alloc::Allocator`                         |
| `segment`         | No      | Lock-free arenas whose blocks have an offset                                     |
| `memmap`         | No      | File-backed and anonymous memory-mapped arenas (requires `std` + `segment`)       |
| `allocator_api2` | No      | Optional `allocator-api2` trait integration on `segment` arenas                   |
| `serde`          | No      | Serialization for `arena` options, statistics, and diagnostics snapshots           |
| `tracing`        | No      | Caller-driven `tracing` snapshot export (`tracing::emit_*`)                      |

- `no_std` setup (`core` only, external slice backing):

  ```toml
  [dependencies]
  rarena-allocator = { version = "0.7", default-features = false, features = ["arena"] }
  ```

- `segment` with `std` and memory-mapped files:

  ```toml
  [dependencies]
  rarena-allocator = { version = "0.7", features = ["segment", "memmap"] }
  ```

## Examples and Migration

Runnable examples (`vec_and_box`, `plain_array`, `file_reopen`) live in [`rarena/examples/`](https://github.com/al8n/rarena/tree/main/rarena/examples).

Upgrading from `0.6.0`? See [`MIGRATING.md`](https://github.com/al8n/rarena/blob/main/MIGRATING.md).

## Benchmarks

### `arena`: Blocks That Are Used Again

One thread frees blocks and allocates others. The numbers are the time that a `LocalHybridArena` with the default options takes, divided by the time of another allocator, so 0.50 is half of it. They are the least and the greatest of 22 runners of GitHub: 17 with six kinds of processors in the first two columns, and five with an EPYC 9V74 in the last two.

| Row            | What it does                                                          | mimalloc 3   | jemalloc     | mimalloc 3, EPYC 9V74 | jemalloc, EPYC 9V74 |
|----------------|-----------------------------------------------------------------------|--------------|--------------|-----------------------|---------------------|
| `own-512`      | replaces random blocks in a table of 512, 16 bytes to 4 KiB each      | 0.41 to 0.52 | 0.65 to 0.78 | 0.51 to 0.54          | 0.70 to 0.78        |
| `own-4096`     | the same with a table of 4,096                                        | 0.38 to 0.53 | 0.59 to 0.89 | 0.51 to 0.53          | 0.66 to 0.82        |
| `small-4096`   | the same with 8 to 32 bytes for each block                            | 0.83 to 0.88 | 0.76 to 0.87 | 0.91 to 0.97          | 0.87 to 0.96        |
| `queue-1024`   | replaces the oldest one of 1,024 blocks, 16 bytes to 4 KiB each       | 0.38 to 0.47 | 0.61 to 0.77 | 0.47 to 0.48          | 0.67 to 1.12        |
| `burst-32`     | allocates 32 such blocks, then frees them, the last one first         | 0.26 to 0.36 | 0.63 to 0.79 | 0.32 to 0.42          | 0.73 to 1.09        |
| `burst-1000`   | the same with 1,000 blocks, the first one first                       | 0.47 to 0.55 | 0.34 to 0.90 | 0.56 to 0.58          | 0.36 to 0.38        |
| `deep-10000`   | the same with 10,000 blocks, 16 to 512 bytes each, the last one first | 0.79 to 0.87 | 0.35 to 0.44 | 1.29 to 1.47          | 0.59 to 0.66        |
| `fifo-10000`   | the same, the first one first                                         | 0.75 to 0.87 | 0.33 to 0.44 | 0.99 to 1.24          | 0.47 to 0.65        |
| `random-10000` | the same in a random order                                            | 0.87 to 0.99 | 0.38 to 0.61 | 1.24 to 1.34          | 0.55 to 0.64        |
| all nine       | geometric mean                                                        | 0.53 to 0.62 | 0.52 to 0.67 | 0.70 to 0.75          | 0.63 to 0.70        |

**On an AMD EPYC 9V74 the rows with 10,000 blocks are slower than with mimalloc 3.** So this processor has columns of its own, from five of the runners. The time of one and the same program also changes there from process to process, by up to 40%.

The benchmark is [`w7_reuse`](https://github.com/al8n/rarena/blob/main/rarena-allocator/benches/w7_reuse.rs), and the CI repeats it for every pull request.

### `arena`: Threads That Share an Arena

The same with threads that share one `HybridArena` with the default options. The numbers are the least and the greatest of 24 runners of GitHub: twelve with an EPYC or a Xeon, and twelve with a Neoverse N2 or V3.

| Row | Threads | What each thread does | mimalloc 3, x86-64 | jemalloc, x86-64 | mimalloc 3, AArch64 | jemalloc, AArch64 |
|---|---|---|---|---|---|---|
| `own-512` | 1, 2 and 4 | replaces random blocks in a table of 512, 16 bytes to 4 KiB each | 0.45 to 0.67 | 0.66 to 0.76 | 0.47 to 0.56 | 0.77 to 0.81 |
| `own-512` | 16 | the same on four processors | 0.49 to 0.75 | 0.55 to 0.84 | 0.13 to 0.18 | 0.28 to 0.46 |
| `own-4096` | 1, 2 and 4 | the same with a table of 4,096 | 0.54 to 0.81 | 0.66 to 0.78 | 0.54 to 0.76 | 0.72 to 0.89 |
| `small-4096` | 1 and 4 | the same with 8 to 32 bytes for each block | 0.83 to 1.06 | 0.82 to 0.90 | 1.28 to 1.37 | 0.92 to 0.98 |
| `pass-512` | 2 and 4 | `own-512`, but every fourth block goes to the next thread, which frees it | 0.64 to 0.74 | 0.86 to 0.99 | 0.52 to 0.60 | 0.95 to 1.01 |
| `pass-4096` | 2 and 4 | `own-4096` in the same way | 0.65 to 0.79 | 0.83 to 1.02 | 0.54 to 0.66 | 0.96 to 1.04 |
| `smallpass-4096` | 2 | `small-4096` in the same way | 0.73 to 0.83 | 0.91 to 0.99 | 0.69 to 0.76 | 0.97 to 1.06 |
| `burst-32` | 1 and 4 | allocates 32 blocks, 16 bytes to 4 KiB each, then frees them, the last one first | 0.36 to 0.55 | 0.64 to 0.87 | 0.38 to 0.49 | 0.78 to 0.82 |
| `burst-1000` | 1 and 4 | the same with 1,000 blocks, the first one first | 0.41 to 0.59 | 0.26 to 0.31 | 0.34 to 0.48 | 0.73 to 0.78 |
| `deep-10000` | 1 and 4 | the same with 10,000 blocks, 16 to 512 bytes each, the last one first | 0.90 to 1.45 | 0.44 to 0.57 | 1.12 to 1.51 | 0.52 to 0.61 |
| `fifo-10000` | 1 | the same, the first one first | 1.13 to 1.42 | 0.42 to 0.52 | 1.19 to 1.47 | 0.52 to 0.57 |
| `random-10000` | 1 | the same in a random order | 1.71 to 2.04 | 0.65 to 0.75 | 1.39 to 2.11 | 0.77 to 0.81 |
| `workers` | 2 | one thread allocates, the other one frees, and has allocated something before | 0.40 to 0.56 | 0.27 to 0.40 | 0.41 to 0.45 | 0.98 to 1.08 |
| `handover` | 2 | the same, but the other one has never allocated anything | 0.40 to 0.56 | 0.27 to 0.40 | 0.40 to 0.46 | 0.98 to 1.08 |
| `ring` | 3 | each thread allocates for the next one, and frees what comes from the one before | 0.45 to 0.59 | 0.66 to 0.93 | 0.37 to 0.51 | 0.90 to 0.98 |
| `short` | 2 | one thread allocates, and a hundred others, one after the other, free 10 blocks each and end | 0.94 to 0.98 | 0.94 to 1.00 | 0.97 to 0.98 | 0.98 to 1.01 |
| `crowd` | 81 | one thread allocates, and 80 others only free; the arena has 64 shards | 0.92 to 1.22 | 0.72 to 0.82 | 1.17 to 1.26 | 1.25 to 1.66 |
| `turns-512` | 1 | uses two arenas in turn, with `own-512` in each | 0.81 to 1.00 | 1.13 to 1.24 | 1.05 to 1.27 | 1.59 to 1.72 |
| all 28 |  | geometric mean | 0.68 to 0.76 | 0.64 to 0.70 | 0.64 to 0.67 | 0.83 to 0.86 |

**These rows are slower than with another allocator:**

- **Bursts of 10,000 blocks,** against mimalloc 3. A thread keeps at most 64 blocks of a size class at hand (or up to 256 within 16 KiB for smaller classes), so most of these come from their pages.
- **`small-4096` on AArch64,** against mimalloc 3.
- **`crowd`** on AArch64, and on a Xeon against mimalloc 3. Threads that only free get shards until half of them are taken, which is enough for 31 of the 80. The others keep nothing at hand, and send each block home alone.
- **`workers` and `handover` on AArch64,** against jemalloc on some machines.
- **`turns-512`.** A thread remembers its shard in the arena that it used last, and looks for it when it comes to another one.

Without blocks at hand, which is how `ArenaOptions::strict` begins, freeing a small block and allocating another one takes two to seven times as long. The benchmark is [`w8_threads`](https://github.com/al8n/rarena/blob/main/rarena-allocator/benches/w8_threads.rs), and the CI repeats it for every pull request.

### `segment`: Allocate and Fill

Each benchmark allocates 1000 chunks per iteration. Mutex-based allocators use a simple bump allocator behind a lock for a fair comparison. Results collected on Apple M-series, `cargo bench`.

#### Why the Comparison Matters

With a `Mutex<Vec<u8>>`, the lock must be held during both allocation **and** use of the buffer -- other threads are blocked the entire time. With the arena, allocation is a brief lock-free CAS; the returned buffer is then owned by the caller and can be read/written without blocking anyone.

```text
Mutex<Vec<u8>>:   [--- lock: bump offset + fill buffer ---]  ← other threads blocked
Segment:          [CAS] [--- fill buffer (no lock) ---]      ← other threads proceed
```

#### Alloc + Fill Buffer (1000 iterations)

Each iteration allocates a buffer, then fills it with data.
- **Arena**: fills the buffer after the CAS completes -- no lock held, other threads allocate concurrently.
- **Mutex**: fills the buffer while holding the lock -- other threads are blocked.

##### Single-Thread (1t)

| Alloc Size | `Segment` | `std::sync::Mutex` | `parking_lot::Mutex` |
|----------:|-------------:|------------------:|--------------------:|
| 32 B | **6.38 µs** | 10.41 µs | 7.75 µs |
| 512 B | **7.25 µs** | 16.47 µs | 11.95 µs |
| 4096 B | **7.85 µs** | 78.04 µs | 76.30 µs |

The arena wins across the board single-threaded. Its allocation time is constant regardless of buffer size (the CAS only touches a pointer), while mutexes pay for the fill under lock. With `Freelist::None`, dropped buffers are a no-op (pure bump allocator), eliminating deallocation overhead.

##### 2 Threads

| Alloc Size | `Segment` | `std::sync::Mutex` | `parking_lot::Mutex` |
|----------:|-------------:|------------------:|--------------------:|
| 32 B | 34.60 µs | 42.54 µs | **34.60 µs** |
| 512 B | **31.03 µs** | 114.82 µs | 77.09 µs |
| 4096 B | **39.89 µs** | 181.95 µs | 143.09 µs |

At 2 threads with 4096 B buffers, the arena is **4.6x faster** than `std::sync::Mutex` and **3.6x faster** than `parking_lot::Mutex`.

##### 4 Threads

| Alloc Size | `Segment` | `std::sync::Mutex` | `parking_lot::Mutex` |
|----------:|-------------:|------------------:|--------------------:|
| 32 B | 11.05 ms | 277.01 µs | **112.23 µs** |
| 512 B | 10.02 ms | 366.63 µs | **212.57 µs** |
| 4096 B | 7.54 ms | 1.35 ms | **282.89 µs** |

##### 8 Threads

| Alloc Size | `Segment` | `std::sync::Mutex` | `parking_lot::Mutex` |
|----------:|-------------:|------------------:|--------------------:|
| 32 B | 7.61 ms | 285.57 µs | **190.30 µs** |
| 512 B | 6.45 ms | 535.97 µs | **225.30 µs** |
| 4096 B | 5.74 ms | 2.85 ms | **561.77 µs** |

##### 50 Threads

| Alloc Size | `Segment` | `std::sync::Mutex` | `parking_lot::Mutex` |
|----------:|-------------:|------------------:|--------------------:|
| 32 B | 28.38 ms | 2.42 ms | **1.03 ms** |
| 512 B | 32.85 ms | 2.58 ms | **1.30 ms** |
| 4096 B | 28.90 ms | 8.00 ms | **2.32 ms** |

##### 100 Threads

| Alloc Size | `Segment` | `std::sync::Mutex` | `parking_lot::Mutex` |
|----------:|-------------:|------------------:|--------------------:|
| 32 B | 57.80 ms | **1.98 ms** | 1.73 ms |
| 512 B | 50.06 ms | 8.68 ms | **2.81 ms** |
| 4096 B | 45.92 ms | 15.51 ms | **6.77 ms** |

> **Note on high contention**: Under extreme contention (4+ threads), the lock-free CAS retry loop wastes more work than mutex-based serialization. Each failed CAS attempt is a wasted cycle, and with N threads the expected retries per success is O(N). The arena's strength at high thread counts is not raw allocation throughput, but that **callers can work on their buffers without blocking others** -- a benefit not captured by this micro-benchmark.

## Safety

This crate contains `unsafe` code. The core allocation and concurrency logic is tested with:

- **[miri](https://github.com/rust-lang/miri)** -- Detects undefined behavior
- **[loom](https://github.com/tokio-rs/loom)** -- Model-checks concurrent operations
- **Sanitizers** (ThreadSanitizer, AddressSanitizer) -- Detects data races and memory errors

Please use it at your own risk.

#### License

`rarena-allocator` is under the terms of both the MIT license and the
Apache License (Version 2.0).

See [LICENSE-APACHE](../LICENSE-APACHE), [LICENSE-MIT](../LICENSE-MIT) for details.

Copyright (c) 2026 Al Liu.

[Github-url]: https://github.com/al8n/rarena/
[CI-url]: https://github.com/al8n/rarena/actions/workflows/ci.yml
[doc-url]: https://docs.rs/rarena-allocator
[crates-url]: https://crates.io/crates/rarena-allocator
[codecov-url]: https://app.codecov.io/gh/al8n/rarena/
