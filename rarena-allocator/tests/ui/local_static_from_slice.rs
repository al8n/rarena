use core::mem::MaybeUninit;
use rarena_allocator::mem::{EpochOptions, LocalEpochArena, Options};

fn main() {
  let mut local_buf = [MaybeUninit::<u8>::uninit(); 16 * 4096];
  let opts = Options::new().with_epoch(EpochOptions::new().with_chunk_size(4096));
  let _arena: LocalEpochArena<'static, 12> =
    LocalEpochArena::<'static, 12>::try_from_slice(&mut local_buf, opts).unwrap();
}
