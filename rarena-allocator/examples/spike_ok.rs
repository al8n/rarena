//! SPIKE: everything a user should be able to write.
use rarena_allocator::mem::{
  DetailedMetrics, NoMetrics, Options, PurgeMode,
  spike::{
    self, Config, EpochView, HasEpoch, Hybrid, LocalArena, LocalEpochArena, LocalHybridArena,
    LocalSlabArena, LocalTlsfArena, OnExhausted, Slab, SlabTlsf, SlotTracker, ThreadArena, Tlsf,
    thread_arena,
  },
};
use std::{alloc::Allocator, collections::VecDeque, rc::Rc, sync::Arc};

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

thread_arena! {
  /// Scratch memory of the calling thread.
  pub struct Scratch: Observed;
}
thread_arena!(struct Small: Slab;);

struct Holder<A: Allocator> {
  items: Vec<u32, A>,
}

fn generic_over_epoch<C: Config>(arena: &LocalArena<'_, C>) -> usize
where
  C::Engines: HasEpoch,
{
  let mut v = Vec::new_in(arena.epoch());
  v.extend_from_slice(&[1u8, 2, 3]);
  let n = v.len();
  drop(v);
  arena.advance_epoch();
  n
}

fn generic_over_handle<H: ThreadArena>(handle: H) -> usize {
  handle
    .with(|arena| arena.stats().region_live_allocs())
    .unwrap_or(0)
}

fn main() {
  // Plain names, the type is inferred.
  let arena = LocalHybridArena::try_new(Options::new()).unwrap();
  let mut a = Vec::new_in(&arena);
  a.push(7u64);
  let mut e = VecDeque::new_in(arena.epoch());
  e.push_back(7u64);
  assert_eq!(generic_over_epoch(&arena), 3);
  assert!(arena.contains(core::ptr::NonNull::from(&a[0]).cast()));
  assert!(arena.bounds().contains(&(&raw const e[0]).addr()));
  drop((a, e));

  // Handles come from the standard library.
  let shared = Rc::new(arena);
  let holder = Holder {
    items: Vec::<u32, _>::with_capacity_in(4, Rc::clone(&shared)),
  };
  let mut in_epoch = Vec::new_in(EpochView::new(Rc::clone(&shared)));
  in_epoch.push(1u32);
  println!("{} {}", holder.items.capacity(), in_epoch.len());
  drop((holder, in_epoch));
  let arena = Rc::into_inner(shared).unwrap();
  println!("{:?}", arena.purge(PurgeMode::ToPool));
  let _coherent: Option<EpochView<Arc<LocalHybridArena<'static>>>> = None;

  // Configurations of one's own.
  let observed = LocalArena::<Observed>::try_new(Options::new()).unwrap();
  let mut v = Vec::new_in(&observed);
  v.push([0u8; 100]);
  println!("{:?}", observed.stats().metrics());
  let records = LocalArena::<Records>::try_new(Options::new()).unwrap();
  let b = Box::new_in([0u8; 48], &records);
  println!("{:p}", b);

  // Borrowed storage.
  let mut buf = vec![core::mem::MaybeUninit::uninit(); 1 << 20];
  let borrowed = LocalTlsfArena::try_from_slice(&mut buf, Options::new()).unwrap();
  let _c = Vec::<u8, _>::with_capacity_in(10, &borrowed);

  // Thread-local handles: a value of the handle type, zero-sized.
  Scratch.init(Options::new()).unwrap();
  Small.init(Options::new()).unwrap();
  let mut t = Vec::new_in(Scratch);
  t.push(1u8);
  let mut u = Vec::new_in(Scratch.epoch());
  u.push(1u8);
  println!(
    "{} {}",
    generic_over_handle(Scratch),
    generic_over_handle(Small)
  );
  assert_eq!(size_of::<Scratch>(), 0);
  assert_eq!(size_of::<EpochView<spike::InThread<Scratch>>>(), 0);
  drop((t, u));

  println!(
    "sizes: slab {} tlsf {} epoch {} slab_tlsf {} tlsf_epoch {} slab_epoch {} hybrid {}",
    size_of::<LocalSlabArena<'static>>(),
    size_of::<LocalArena<'static, Tlsf>>(),
    size_of::<LocalEpochArena<'static>>(),
    size_of::<LocalArena<'static, SlabTlsf>>(),
    size_of::<LocalArena<'static, spike::TlsfEpoch>>(),
    size_of::<LocalArena<'static, spike::SlabEpoch>>(),
    size_of::<LocalHybridArena<'static>>(),
  );
  use rarena_allocator::mem as today;
  println!(
    "today: slab {} tlsf {} epoch {} slab_tlsf {} tlsf_epoch {} slab_epoch {} hybrid {}",
    size_of::<today::LocalSlabArena<'static>>(),
    size_of::<today::LocalTlsfArena<'static>>(),
    size_of::<today::LocalEpochArena<'static>>(),
    size_of::<today::LocalSlabTlsfArena<'static>>(),
    size_of::<today::LocalTlsfEpochArena<'static>>(),
    size_of::<today::LocalSlabEpochArena<'static>>(),
    size_of::<today::LocalHybridArena<'static>>(),
  );
}
