use core::mem::MaybeUninit;
use rarena_allocator::mem::{DefaultTlsfProfile, LocalTlsfArena, LocalTlsfArenaHandle, Options};

fn escape() -> LocalTlsfArenaHandle<'static, DefaultTlsfProfile> {
  let mut buf = [MaybeUninit::<u8>::uninit(); 4096];
  let arena =
    LocalTlsfArena::<DefaultTlsfProfile>::try_from_slice(&mut buf, Options::new()).unwrap();
  arena.into_handle().clone()
}

fn main() {
  let _ = escape();
}
