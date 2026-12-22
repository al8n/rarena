use rarena_allocator::mem::{LocalSlabArena, LocalSlabArenaHandle};

fn assert_send<T: Send>() {}
fn assert_sync<T: Sync>() {}

fn main() {
  assert_send::<LocalSlabArena<'static>>();
  assert_sync::<LocalSlabArena<'static>>();
  assert_send::<LocalSlabArenaHandle<'static>>();
  assert_sync::<LocalSlabArenaHandle<'static>>();
}
