use rarena_allocator::mem::{LocalEpochInner, tls::define_tls_arena};

define_tls_arena!(#[cfg_attr(all(), cfg(any()))] struct Bad: LocalEpochInner<'static>;);

fn main() {}
