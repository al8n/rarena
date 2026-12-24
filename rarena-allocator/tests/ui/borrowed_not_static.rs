//! An arena in a borrowed slice lives no longer than the slice.

use core::mem::MaybeUninit;
use rarena_allocator::mem::{InitError, LocalHybridArena, Options, SyncHybridArena};

fn local(buf: &mut [MaybeUninit<u8>]) -> Result<LocalHybridArena<'static>, InitError> {
  LocalHybridArena::try_from_slice(buf, Options::new())
}

fn shared(buf: &mut [MaybeUninit<u8>]) -> Result<SyncHybridArena<'static>, InitError> {
  SyncHybridArena::try_from_slice(buf, Options::new())
}

fn main() {}
