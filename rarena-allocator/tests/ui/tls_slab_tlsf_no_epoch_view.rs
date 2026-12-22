use rarena_allocator::mem::{LocalSlabTlsfInner, tls::define_tls_arena};

define_tls_arena!(struct SlabTlsfOnly: LocalSlabTlsfInner<'static>;);

fn main() {
  let _ = SlabTlsfOnly::new().epoch();
  let _ = SlabTlsfOnly::advance_epoch();
}
