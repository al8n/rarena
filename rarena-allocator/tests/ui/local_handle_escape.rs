use core::mem::MaybeUninit;
use rarena_allocator::mem::{EpochOptions, LocalEpochArena, LocalEpochArenaHandle, Options};

fn escape() -> LocalEpochArenaHandle<'static, 12> {
  let mut buf = [MaybeUninit::<u8>::uninit(); 16 * 4096];
  let opts = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
  let arena = LocalEpochArena::<12>::try_from_slice(&mut buf, opts).unwrap();
  arena.into_handle().clone()
}

fn main() {
  let _ = escape();
}
