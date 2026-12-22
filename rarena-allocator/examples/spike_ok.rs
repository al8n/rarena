//! SPIKE: everything a user should be able to write.
use rarena_allocator::mem::{
  self as today, DetailedMetrics, NoMetrics, Options, PurgeMode,
  spike::{
    self, ArenaHandle, Behind, Config, Engines, EpochAccess, EpochView, HasEpoch, Hybrid,
    LocalArena, LocalEpochArena, LocalHybridArena, LocalSlabArena, LocalTlsfArena, OnExhausted,
    Slab, SlabTlsf, SlotTracker, SyncArena, Tlsf, static_arena, thread_local_arena,
  },
};
use std::{
  alloc::{Allocator, Layout},
  rc::Rc,
  sync::Arc,
};

/// Hybrid, with detailed metrics and a fallback.
pub struct Observed;
impl Config for Observed {
  type Engines = Hybrid;
  type Metrics = DetailedMetrics;
  const ON_EXHAUSTED: OnExhausted = OnExhausted::FallbackGlobal;
}

/// Size classes of one's own.
struct Records;
impl Config for Records {
  type Engines = SlabTlsf;
  type Metrics = NoMetrics;
  const SIZE_CLASSES: &'static [usize] = &[48, 112, 256, 1024, 8192];
  const SLOT_TRACKER: SlotTracker = SlotTracker::Bitmap;
}
const _: () = {
  spike::assert_config::<Observed>();
  spike::assert_config::<Records>();
};

thread_local_arena! {
  /// Scratch memory of the calling thread.
  pub struct Scratch: Observed;
}
thread_local_arena!(struct Small: Slab;);
static_arena! {
  /// One arena for the process.
  pub struct Shared: Hybrid;
}

struct Holder<A: Allocator> {
  items: Vec<u32, A>,
}

// The bound as an associated type bound in the head of an impl, as the design writes it.
trait Frames {
  fn frame(&self) -> usize;
}
impl<C: Config<Engines: HasEpoch>> Frames for LocalArena<'_, C> {
  fn frame(&self) -> usize {
    let mut v = Vec::new_in(self.epoch());
    v.extend_from_slice(&[1u8, 2, 3]);
    let n = v.len();
    drop(v);
    self.advance_epoch().unwrap();
    n
  }
}

fn live<E: Engines, C: Config<Engines = E>>(arena: &LocalArena<'_, C>) -> usize {
  arena.stats().unwrap().region_live_allocs()
}

fn in_epoch<H: ArenaHandle<Arena: EpochAccess>>(handle: H) -> Vec<u8, EpochView<Behind<H>>> {
  let mut v = Vec::new_in(handle.epoch());
  v.push(1);
  v
}

fn is_send_sync<T: Send + Sync>(_: &T) {}

fn main() {
  // Plain names, the type is inferred.
  let arena = LocalHybridArena::try_new(Options::new()).unwrap();
  let mut a = Vec::new_in(&arena);
  a.push(7u64);
  let mut e = Vec::new_in(arena.epoch());
  e.push(7u64);
  assert_eq!(arena.frame(), 3);
  assert_eq!(live(&arena), 2);
  assert!(arena.contains(a.as_ptr().cast()));
  assert!(arena.bounds().contains(&e.as_ptr().addr()));
  drop((a, e));

  // Handles come from the standard library.
  let shared = Rc::new(arena);
  let holder = Holder {
    items: Vec::<u32, _>::with_capacity_in(4, Rc::clone(&shared)),
  };
  let mut in_view = Vec::new_in(EpochView::new(Rc::clone(&shared)));
  in_view.push(1u32);
  println!("{} {}", holder.items.capacity(), in_view.len());
  drop((holder, in_view));
  let arena = Rc::into_inner(shared).unwrap();
  println!("{:?}", arena.purge(PurgeMode::ToPool));

  // Configurations of one's own.
  let observed = LocalArena::<Observed>::try_new(Options::new()).unwrap();
  let mut v = Vec::new_in(&observed);
  v.push([0u8; 100]);
  println!("{:?}", observed.stats().unwrap().metrics());
  let records = LocalArena::<Records>::try_new(Options::new()).unwrap();
  let b = Box::new_in([0u8; 48], &records);
  println!("{b:p}");

  // Borrowed storage.
  let mut buf = vec![core::mem::MaybeUninit::uninit(); 1 << 20];
  let borrowed = LocalTlsfArena::try_from_slice(&mut buf, Options::new()).unwrap();
  let _c = Vec::<u8, _>::with_capacity_in(10, &borrowed);

  // A shared arena, by `Arc` and by reference.
  let arc = Arc::new(SyncArena::<Hybrid>::try_new(Options::new()).unwrap());
  let mut s = Vec::new_in(Arc::clone(&arc));
  s.push(1u8);
  let mut t = Vec::new_in(EpochView::new(Arc::clone(&arc)));
  t.push(1u8);
  std::thread::spawn(move || drop((s, t))).join().unwrap();
  assert_eq!(arc.stats().region_live_allocs(), 0);
  assert!(Arc::into_inner(arc).unwrap().try_destroy().is_ok());

  // Handles without a size: a value of the handle type.
  Scratch.init(Options::new()).unwrap();
  Small.init(Options::new()).unwrap();
  assert!(Scratch.init(Options::new()).is_err());
  let mut t = Vec::new_in(Scratch);
  t.push(1u8);
  let u = in_epoch(Scratch);
  assert_eq!(Scratch.with(|arena| live(arena)), Some(2));
  assert_eq!(Small.with(|arena| live(arena)), Some(0));
  drop((t, u));

  assert!(Shared.allocate(Layout::new::<u64>()).is_err());
  Shared.init(Options::new()).unwrap();
  let mut w = Vec::new_in(Shared);
  w.push(1u8);
  let x = in_epoch(Shared);
  is_send_sync(&w);
  is_send_sync(&x);
  std::thread::spawn(move || drop((w, x))).join().unwrap();
  println!("{:?}", Shared.get().unwrap().bounds());
  assert_eq!((size_of::<Scratch>(), align_of::<Scratch>()), (0, 1));
  assert_eq!((size_of::<Shared>(), align_of::<Shared>()), (0, 1));
  assert_eq!(size_of::<EpochView<Behind<Shared>>>(), 0);
  assert_eq!(size_of::<Vec<u8, Shared>>(), size_of::<Vec<u8>>());

  println!(
    "sizes: slab {} tlsf {} epoch {} slab_tlsf {} tlsf_epoch {} slab_epoch {} hybrid {} | sync slab {} tlsf {} epoch {} hybrid {}",
    size_of::<LocalSlabArena<'static>>(),
    size_of::<LocalArena<'static, Tlsf>>(),
    size_of::<LocalEpochArena<'static>>(),
    size_of::<LocalArena<'static, SlabTlsf>>(),
    size_of::<LocalArena<'static, spike::TlsfEpoch>>(),
    size_of::<LocalArena<'static, spike::SlabEpoch>>(),
    size_of::<LocalHybridArena<'static>>(),
    size_of::<SyncArena<'static, Slab>>(),
    size_of::<SyncArena<'static, Tlsf>>(),
    size_of::<SyncArena<'static, spike::Epoch>>(),
    size_of::<SyncArena<'static, Hybrid>>(),
  );
  println!(
    "today: slab {} tlsf {} epoch {} slab_tlsf {} tlsf_epoch {} slab_epoch {} hybrid {} | sync slab {} tlsf {} epoch {} hybrid {}",
    size_of::<today::LocalSlabArena<'static>>(),
    size_of::<today::LocalTlsfArena<'static>>(),
    size_of::<today::LocalEpochArena<'static>>(),
    size_of::<today::LocalSlabTlsfArena<'static>>(),
    size_of::<today::LocalTlsfEpochArena<'static>>(),
    size_of::<today::LocalSlabEpochArena<'static>>(),
    size_of::<today::LocalHybridArena<'static>>(),
    size_of::<today::SyncSlabArena<'static>>(),
    size_of::<today::SyncTlsfArena<'static>>(),
    size_of::<today::SyncEpochArena<'static>>(),
    size_of::<today::SyncHybridArena<'static>>(),
  );
}
