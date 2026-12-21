use core::mem::MaybeUninit;
use rarena_allocator::mem::{LocalEpochInner, tls::TlsSlot};

fn reject<'a>(_buf: &'a mut [MaybeUninit<u8>]) {
  let _slot: TlsSlot<LocalEpochInner<'a>> = TlsSlot::new();
}

fn main() {
  let mut buf = [MaybeUninit::<u8>::uninit(); 64];
  reject(&mut buf);
}
