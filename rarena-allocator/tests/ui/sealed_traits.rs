//! Nobody else can add engines, metrics or profiles.

use rarena_allocator::arena::{Engines, HasSlab, Metrics, TlsfProfile};

struct Mine;

impl Engines for Mine {}
impl HasSlab for Mine {}
impl Metrics for Mine {}
impl TlsfProfile for Mine {}

fn main() {}
