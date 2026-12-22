use rarena_allocator::mem::{LocalSlabInner, tls::define_tls_arena};

define_tls_arena!(struct SlabOnly: LocalSlabInner<'static>;);

fn main() {
  let _ = SlabOnly::advance_epoch();
}
