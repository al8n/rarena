use rarena_allocator::segment::{SubBump, SubBumpOwned, Segment};

fn assert_sync<T: Sync>() {}

fn main() {
  assert_sync::<SubBump<'static, Segment<'static>>>();
  assert_sync::<SubBumpOwned<Segment<'static>>>();
}
