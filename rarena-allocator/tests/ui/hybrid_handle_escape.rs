use core::mem::MaybeUninit;
use rarena_allocator::mem::{LocalHybridArena, LocalHybridEpochHandle, LocalHybridHandle, Options};

fn escape_primary() -> LocalHybridHandle<'static> {
  let mut buf = [MaybeUninit::<u8>::uninit(); 4096];
  let arena = LocalHybridArena::try_from_slice(&mut buf, Options::new()).unwrap();
  arena.into_handle().clone()
}

fn escape_epoch() -> LocalHybridEpochHandle<'static> {
  let mut buf = [MaybeUninit::<u8>::uninit(); 4096];
  let arena = LocalHybridArena::try_from_slice(&mut buf, Options::new()).unwrap();
  arena.into_handle().epoch()
}

fn main() {
  let _ = escape_primary();
  let _ = escape_epoch();
}
