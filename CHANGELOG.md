# UNRELEASED

`offset`, BREAKING CHANGES

- The default free list policy is `Freelist::Pessimistic` (best fit). It was `Freelist::Optimistic`.
- `Allocator::dealloc` returns `true` for bytes that it has counted as discarded.
- `Buffer` is sealed.
- `Options::{map, map_mut, map_copy, map_copy_read_only}_with_path_builder` are gone, and so is the
  re-export of `either`. Build the path first.

`offset`, FEATURES

- `SubBump::arena` and `SubBumpOwned::arena`.

`offset`, FIXES

- An arena that keeps replacing its objects no longer decays into free spans that are too small for
  any request. Free neighbours are joined before an allocation fails, and a freed span loses none of
  its bytes.
- A v1 file opens under either list policy, whichever it was made with.
- The order of writes that `Allocator` documents survives a loss of power.

# 0.1.2 (January 6th, 2022)

FEATURES


