//! Nobody else can add a way to an epoch engine.

use rarena_allocator::arena::EpochAccess;

struct Mine;

impl EpochAccess for Mine {}

fn main() {}
