use rarena_allocator::offset::{SubBump, SubBumpOwned, sync};

fn assert_sync<T: Sync>() {}

fn main() {
  assert_sync::<SubBump<'static, sync::Arena<'static>>>();
  assert_sync::<SubBumpOwned<sync::Arena<'static>>>();
}
