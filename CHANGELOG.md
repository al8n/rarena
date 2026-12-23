# UNRELEASED

`offset`, BREAKING CHANGES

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
- An anonymous arena over huge pages (`with_huge`) has a capacity of whole pages. `with_huge` takes
  the exponents from 12 to 31. `None` stands for ordinary pages, and `Some(0)`, which stood for the
  default size of the system, is refused.
- `Error::OutOfMemory` and `Error::Io`. `unsync::Arena::try_truncate` returned
  `Error::InsufficientSpace` for every error of the system.

`offset`, FEATURES

- `Allocator::close` writes the arena to its file and reports the error that dropping it cannot.
- `RecoveryMode::DiscardFreelist` ignores the free list that a file stores, valid or not. Use it for
  a file that is not trusted: a valid list can name bytes that are still in use.
- `SubBump::arena` and `SubBumpOwned::arena`.

`offset`, FIXES

- An anonymous arena over huge pages gives its pages back when it is dropped or grows. They stayed
  taken until the process ended if the capacity was not a multiple of the page.
- Without memory for an arena on the heap, `Options::alloc`, `truncate` and `try_truncate` return an
  error. They ended the process.
- An arena that keeps replacing its objects no longer decays into free spans that are too small for
  any request. Free neighbours are joined before an allocation fails, and a freed span loses none of
  its bytes.
- A v1 file opens under either list policy, whichever it was made with.
- The order of writes that `Allocator` documents survives a loss of power.
- A loss of power while a file is created no longer leaves one that is refused for ever. The header
  of a new arena is on disk when the constructor returns. With `with_create(true)` and a capacity, a
  file that has nothing but zeros where the arena goes is treated as a new one.

# 0.1.2 (January 6th, 2022)

FEATURES


