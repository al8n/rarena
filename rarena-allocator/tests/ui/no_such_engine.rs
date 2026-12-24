//! The limits of the caches belong to the engine that has the cache.

use rarena_allocator::mem::{LocalEpochArena, Options, SyncSlabArena};

fn main() {
  let epoch = LocalEpochArena::try_new(Options::new()).unwrap();
  epoch.set_slab_empty_page_cache_limit(0);
  epoch.set_tlsf_empty_span_cache_limit(0);
  let slab = SyncSlabArena::try_new(Options::new()).unwrap();
  slab.set_tlsf_empty_span_cache_limit(0);
}
