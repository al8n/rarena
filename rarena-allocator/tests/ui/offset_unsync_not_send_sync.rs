//! An arena for one thread stays there, whatever its memory is.

use rarena_allocator::offset::unsync::Arena;

fn send<T: Send>() {}
fn sync<T: Sync>() {}

fn main() {
  send::<Arena<'static>>();
  sync::<Arena<'static>>();
}
