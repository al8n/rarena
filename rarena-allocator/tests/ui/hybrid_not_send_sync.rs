use rarena_allocator::mem::{
  LocalHybridArena, LocalHybridEpochHandle, LocalHybridHandle, LocalHybridRef,
};

fn assert_send<T: Send>() {}
fn assert_sync<T: Sync>() {}

fn main() {
  assert_send::<LocalHybridArena<'static>>();
  assert_sync::<LocalHybridArena<'static>>();
  assert_send::<LocalHybridHandle<'static>>();
  assert_sync::<LocalHybridHandle<'static>>();
  assert_send::<LocalHybridEpochHandle<'static>>();
  assert_sync::<LocalHybridEpochHandle<'static>>();
  assert_send::<LocalHybridRef<'static, 'static>>();
  assert_sync::<LocalHybridRef<'static, 'static>>();
}
