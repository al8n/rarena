use rarena_allocator::mem::{
  SyncArenaBackend, SyncEpochBackend, SyncSlabBackend, SyncTlsfBackend,
};

struct BadSyncBackend;
impl SyncArenaBackend for BadSyncBackend {}

struct BadSyncSlabBackend;
impl SyncSlabBackend for BadSyncSlabBackend {}

struct BadSyncTlsfBackend;
impl SyncTlsfBackend for BadSyncTlsfBackend {}

struct BadSyncEpochBackend;
impl SyncEpochBackend for BadSyncEpochBackend {}

fn main() {}
