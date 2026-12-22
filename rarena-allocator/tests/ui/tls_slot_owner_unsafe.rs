use rarena_allocator::mem::{
  LocalEpochInner,
  tls::{TlsKey, TlsKeyToken, TlsSlotOwner},
};

#[derive(Clone, Copy)]
struct FakeOwner;

impl TlsSlotOwner for FakeOwner {
  type Backend = LocalEpochInner<'static>;

  fn __rarena_tls_key(_: TlsKeyToken) -> TlsKey<Self::Backend> {
    unreachable!()
  }
}

fn main() {
  let _ = TlsKeyToken(());
}
