use rarena_allocator::mem::{
  LocalEpochArena, LocalEpochArenaEpochHandle, LocalEpochArenaHandle, LocalEpochArenaRef,
};

fn assert_send<T: Send>() {}
fn assert_sync<T: Sync>() {}

fn main() {
  assert_send::<LocalEpochArena<'static>>();
  assert_sync::<LocalEpochArena<'static>>();
  assert_send::<LocalEpochArenaRef<'static, 'static>>();
  assert_sync::<LocalEpochArenaRef<'static, 'static>>();
  assert_send::<LocalEpochArenaHandle<'static>>();
  assert_sync::<LocalEpochArenaHandle<'static>>();
  assert_send::<LocalEpochArenaEpochHandle<'static>>();
  assert_sync::<LocalEpochArenaEpochHandle<'static>>();
}
