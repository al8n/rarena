use rarena_allocator::mem::{LocalTlsfInner, tls::define_tls_arena};

define_tls_arena!(struct TlsfOnly: LocalTlsfInner<'static>;);

fn main() {
  let _ = TlsfOnly::advance_epoch();
}
