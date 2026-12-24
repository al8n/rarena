//! Nobody else can add engines, metrics, profiles, or ways to an epoch engine.

use rarena_allocator::mem::{EpochAccess, Engines, HasSlab, Metrics, TlsfProfile};

struct Mine;

impl Engines for Mine {}
impl HasSlab for Mine {}
impl Metrics for Mine {}
impl TlsfProfile for Mine {}
impl EpochAccess for Mine {}

fn main() {}
