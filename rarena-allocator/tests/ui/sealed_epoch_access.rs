//! Nobody else can add a way to an epoch engine.

use rarena_allocator::mem::EpochAccess;

struct Mine;

impl EpochAccess for Mine {}

fn main() {}
