use rarena_allocator::mem::tls::TlsEpochHandle;

fn main() {
  let _ = TlsEpochHandle::<()>::__new();
}
