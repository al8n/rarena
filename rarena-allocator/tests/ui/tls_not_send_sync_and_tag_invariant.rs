use rarena_allocator::mem::{LocalEpochInner, tls::define_tls_arena};

define_tls_arena!(struct TagA: LocalEpochInner<'static>;);
define_tls_arena!(struct TagB: LocalEpochInner<'static>;);

fn assert_send<T: Send>() {}
fn assert_sync<T: Sync>() {}

fn main() {
  assert_send::<TagA>();
  assert_sync::<TagA>();
  let _mixed: TagA = TagB::new();
}
