use rarena_allocator::mem::{LocalEpochInner, tls::TlsSlot};

fn reject<'a>() -> TlsSlot<LocalEpochInner<'a>> {
  TlsSlot::new()
}

fn main() {
  let _ = reject();
}
