use rarena_allocator::mem::{
  FreeTracker, LocalArenaBackend, LocalSlabBackend, LocalTlsfCompositeBackend, MetricsPolicy,
  OomPolicy, TlsfProfile,
};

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

struct BadSlabBackend;
impl LocalSlabBackend for BadSlabBackend {}

struct BadTlsfCompositeBackend;
impl LocalTlsfCompositeBackend for BadTlsfCompositeBackend {}

struct BadFreeTracker;
impl FreeTracker for BadFreeTracker {
  const IS_BITMAP: bool = false;
}

struct BadProfile;
impl TlsfProfile for BadProfile {
  const SL_BITS: usize = 4;
  const SL_LEN: usize = 16;
  const MIN_ALIGN: usize = 16;
  const FL_MAX: usize = 14;
  const FL_COUNT: usize = 10;
  type SlBitmap = [u32; 10];
  type BlockRow = [usize; 16];
  type BlockRows = [[usize; 16]; 10];
  fn zero_sl_bitmap() -> Self::SlBitmap {
    [0; 10]
  }
  fn empty_blocks() -> Self::BlockRows {
    [[usize::MAX; 16]; 10]
  }
}

fn main() {}
