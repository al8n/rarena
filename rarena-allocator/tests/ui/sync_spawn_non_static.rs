use core::mem::MaybeUninit;
use rarena_allocator::mem::{Options, SyncHybridArena};

fn main() {
  let mut buf = [MaybeUninit::<u8>::uninit(); 4096];
  let arena = SyncHybridArena::<12>::try_from_slice(&mut buf, Options::new()).unwrap();
  let handle = arena.into_handle();
  let _ = std::thread::spawn(move || {
    let _ = handle.stats();
  });
}
