use rarena_allocator::mem::{LocalArenaBackend, MetricsPolicy, OomPolicy};

struct BadOom;
impl OomPolicy for BadOom {
  const FALLBACK_GLOBAL: bool = false;
}

struct BadMetrics;
impl MetricsPolicy for BadMetrics {
  const ENABLED: bool = false;
}

struct BadBackend;
impl LocalArenaBackend for BadBackend {}

fn main() {}
