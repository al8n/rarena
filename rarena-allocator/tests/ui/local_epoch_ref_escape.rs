use core::mem::MaybeUninit;
use rarena_allocator::mem::{EpochOptions, LocalEpochArena, Options};

fn main() {
  let mut buf = [MaybeUninit::<u8>::uninit(); 16 * 4096];
  let opts = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
  let view = {
    let arena = LocalEpochArena::<12>::try_from_slice(&mut buf, opts).unwrap();
    arena.epoch()
  };
  let _ = view.stats();
}
