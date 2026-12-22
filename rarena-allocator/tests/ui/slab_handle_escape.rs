use core::mem::MaybeUninit;
use rarena_allocator::mem::{LocalSlabArena, LocalSlabArenaHandle, Options};

fn escape() -> LocalSlabArenaHandle<'static> {
  let mut buf = [MaybeUninit::<u8>::uninit(); 4096];
  let arena = LocalSlabArena::try_from_slice(&mut buf, Options::new()).unwrap();
  arena.into_handle().clone()
}

fn main() {
  let _ = escape();
}
