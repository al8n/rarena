use core::mem::MaybeUninit;
use rarena_allocator::mem::{Options, SyncHybridArena};

fn main() {
  let mut local_buf = [MaybeUninit::<u8>::uninit(); 4096];
  let _arena: SyncHybridArena<'static> =
    SyncHybridArena::<'static>::try_from_slice(&mut local_buf, Options::new()).unwrap();
}
