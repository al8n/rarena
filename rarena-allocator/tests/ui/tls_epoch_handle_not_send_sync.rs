use rarena_allocator::mem::{
  LocalHybridInner,
  tls::{TlsEpochHandle, define_tls_arena},
};

define_tls_arena!(struct HybridA: LocalHybridInner<'static>;);
define_tls_arena!(struct HybridB: LocalHybridInner<'static>;);

fn assert_send<T: Send>() {}
fn assert_sync<T: Sync>() {}

fn main() {
  assert_send::<TlsEpochHandle<HybridA>>();
  assert_sync::<TlsEpochHandle<HybridA>>();
  let _mixed: TlsEpochHandle<HybridA> = HybridB::new().epoch();
}
