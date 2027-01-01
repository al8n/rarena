//! An arena in a borrowed slice lives no longer than the slice.

use core::mem::MaybeUninit;
use rarena_allocator::arena::{InitError, LocalHybridArena, ArenaOptions, HybridArena};

fn local(buf: &mut [MaybeUninit<u8>]) -> Result<LocalHybridArena<'static>, InitError> {
  LocalHybridArena::try_from_slice(buf, ArenaOptions::new())
}

fn shared(buf: &mut [MaybeUninit<u8>]) -> Result<HybridArena<'static>, InitError> {
  HybridArena::try_from_slice(buf, ArenaOptions::new())
}

fn main() {}
