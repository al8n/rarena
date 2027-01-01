//! The limits of the caches belong to the engine that has the cache.

use rarena_allocator::arena::{LocalEpochArena, ArenaOptions, SlabArena};

fn main() {
  let epoch = LocalEpochArena::try_new(ArenaOptions::new()).unwrap();
  epoch.set_slab_empty_page_cache_limit(0);
  epoch.set_tlsf_empty_span_cache_limit(0);
  let slab = SlabArena::try_new(ArenaOptions::new()).unwrap();
  slab.set_tlsf_empty_span_cache_limit(0);
}
