//! An arena for one thread stays there, whatever its memory is.

use rarena_allocator::segment::LocalSegment;

fn send<T: Send>() {}
fn sync<T: Sync>() {}

fn main() {
  send::<LocalSegment<'static>>();
  sync::<LocalSegment<'static>>();
}
