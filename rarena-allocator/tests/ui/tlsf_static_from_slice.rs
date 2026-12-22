use core::mem::MaybeUninit;
use rarena_allocator::mem::{DefaultTlsfProfile, LocalTlsfArena, Options};

fn main() {
  let mut local_buf = [MaybeUninit::<u8>::uninit(); 4096];
  let _arena: LocalTlsfArena<'static, DefaultTlsfProfile> =
    LocalTlsfArena::<'static, DefaultTlsfProfile>::try_from_slice(&mut local_buf, Options::new())
      .unwrap();
}
