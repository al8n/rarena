use rarena_allocator::mem::{LocalTlsfArena, LocalTlsfArenaHandle};

fn assert_send<T: Send>() {}
fn assert_sync<T: Sync>() {}

fn main() {
  assert_send::<LocalTlsfArena<'static>>();
  assert_sync::<LocalTlsfArena<'static>>();
  assert_send::<LocalTlsfArenaHandle<'static>>();
  assert_sync::<LocalTlsfArenaHandle<'static>>();
}
