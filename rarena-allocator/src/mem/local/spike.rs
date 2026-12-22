//! SPIKE, never merged. One composite over engines that may be absent, a config trait, one epoch
//! view, and handles without a control interface of their own.
//!
//! The engines keep their constant parameters here. Only the shape is under test. The arena has
//! today's control interface, so that `bridge` can take the place of today's types unchanged.
#![allow(missing_docs, private_interfaces, private_bounds)]
#![allow(clippy::missing_safety_doc, clippy::undocumented_unsafe_blocks)]

use core::{cell::Cell, ops::Range};
use std::sync::{Arc, OnceLock};

pub use crate::mem::sync::spike::{SharedInner, SharedParts, SyncArena};

use super::*;

const SHIFT: u32 = 16;
type Pool = GranuleSpanPool<SHIFT>;
type SlabReal<C> = SlabCore<ClassesOf<C>, TrackerOf<C>, SHIFT, 13>;
type TlsfReal = CompositeTlsf<DefaultTlsfProfile, SHIFT>;
type EpochReal = EpochCore<SHIFT, true, true>;

// ------------------------------------------------------------------ configuration

/// What an arena does with a request that its region cannot serve.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum OnExhausted {
  ReturnError,
  FallbackGlobal,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum SlotTracker {
  Freelist,
  Bitmap,
}

/// Everything about an arena that is fixed at compile time.
#[diagnostic::on_unimplemented(
  message = "`{Self}` is not an arena configuration",
  label = "expected `Slab`, `Tlsf`, `Epoch`, `SlabTlsf`, `TlsfEpoch`, `SlabEpoch`, `Hybrid`, or a type of yours that implements `Config`"
)]
pub trait Config: Sized + 'static {
  /// Which engines the arena has.
  type Engines: Engines;
  /// What it counts.
  type Metrics: MetricsPolicy;
  const ON_EXHAUSTED: OnExhausted = OnExhausted::ReturnError;
  const GRANULE_SHIFT: u32 = 16;
  const SIZE_CLASSES: &'static [usize] = <DefaultSlabClasses as SizeClassTable>::SLOTS;
  const SLOT_TRACKER: SlotTracker = SlotTracker::Freelist;
  const EPOCH_TAIL_REUSE: bool = true;
  const EPOCH_AUTO_RESET: bool = true;
}

/// The slab engine's view of a configuration: classes and tracker come from its constants.
pub struct ClassesOf<C>(PhantomData<C>);
impl<C: Config> SizeClassTable for ClassesOf<C> {
  const SLOTS: &'static [usize] = C::SIZE_CLASSES;
}
pub struct TrackerOf<C>(PhantomData<C>);
impl<C: Config> sealed::Sealed for TrackerOf<C> {}
impl<C: Config> FreeTracker for TrackerOf<C> {
  const IS_BITMAP: bool = matches!(C::SLOT_TRACKER, SlotTracker::Bitmap);
}

pub struct OomOf<C>(PhantomData<C>);
impl<C: Config> sealed::Sealed for OomOf<C> {}
impl<C: Config> OomPolicy for OomOf<C> {
  const FALLBACK_GLOBAL: bool = matches!(C::ON_EXHAUSTED, OnExhausted::FallbackGlobal);
}

/// Checks a configuration at compile time.
pub const fn assert_config<C: Config>() {
  assert!(
    C::GRANULE_SHIFT >= 12 && C::GRANULE_SHIFT <= 20,
    "Config::GRANULE_SHIFT must be in 12..=20"
  );
  let classes = C::SIZE_CLASSES;
  assert!(
    !classes.is_empty() && classes.len() <= 64,
    "Config::SIZE_CLASSES must have 1 to 64 entries"
  );
  let mut i = 1;
  while i < classes.len() {
    assert!(
      classes[i - 1] < classes[i],
      "Config::SIZE_CLASSES must increase strictly"
    );
    i += 1;
  }
  assert!(
    classes[classes.len() - 1].is_power_of_two(),
    "the last of Config::SIZE_CLASSES must be a power of two"
  );
}

/// One of the seven combinations of engines.
#[diagnostic::on_unimplemented(
  message = "`{Self}` is not one of the seven engine combinations",
  label = "expected `Slab`, `Tlsf`, `Epoch`, `SlabTlsf`, `TlsfEpoch`, `SlabEpoch` or `Hybrid`"
)]
pub trait Engines: sealed::Sealed + Sized + 'static {
  #[doc(hidden)]
  type Slab<C: Config>: Engine<C>;
  #[doc(hidden)]
  type Tlsf<C: Config>: Engine<C>;
  #[doc(hidden)]
  type Epoch<C: Config>: Engine<C>;
  #[doc(hidden)]
  type Local<'a, C: Config>: LocalArenaBackend + Control<'a>;
}

#[diagnostic::on_unimplemented(
  message = "`{Self}` has no slab engine",
  label = "this needs `Slab`, `SlabTlsf`, `SlabEpoch` or `Hybrid`"
)]
pub trait HasSlab: Engines {}
#[diagnostic::on_unimplemented(
  message = "`{Self}` has no TLSF engine",
  label = "this needs `Tlsf`, `SlabTlsf`, `TlsfEpoch` or `Hybrid`"
)]
pub trait HasTlsf: Engines {}
#[diagnostic::on_unimplemented(
  message = "`{Self}` has no epoch engine",
  label = "this needs `Epoch`, `TlsfEpoch`, `SlabEpoch` or `Hybrid`"
)]
pub trait HasEpoch: Engines {}

impl HasSlab for Slab {}
impl HasSlab for SlabTlsf {}
impl HasSlab for SlabEpoch {}
impl HasSlab for Hybrid {}
impl HasTlsf for Tlsf {}
impl HasTlsf for SlabTlsf {}
impl HasTlsf for TlsfEpoch {}
impl HasTlsf for Hybrid {}
impl HasEpoch for Epoch {}
impl HasEpoch for TlsfEpoch {}
impl HasEpoch for SlabEpoch {}
impl HasEpoch for Hybrid {}

macro_rules! engine_sets {
  ($($(#[$doc:meta])* $name:ident [$slab:ty, $tlsf:ty, $epoch:ty] $local:ident;)*) => {$(
    $(#[$doc])*
    #[derive(Debug, Clone, Copy)]
    pub struct $name;
    impl sealed::Sealed for $name {}
    impl Engines for $name {
      type Slab<C: Config> = $slab;
      type Tlsf<C: Config> = $tlsf;
      type Epoch<C: Config> = $epoch;
      type Local<'a, C: Config> = $local<'a, C>;
    }
    impl Config for $name {
      type Engines = Self;
      type Metrics = NoMetrics;
    }
  )*};
}

engine_sets! {
  /// Small objects of fixed classes.
  Slab [SlabPart<C>, Absent, Absent] Composite;
  /// Any size, coalescing.
  Tlsf [Absent, SpansPart, Absent] WholeTlsf;
  /// Bump allocation in chunks.
  Epoch [Absent, Absent, EpochPart] Composite;
  SlabTlsf [SlabPart<C>, SpansPart, Absent] Composite;
  TlsfEpoch [Absent, SpansPart, EpochPart] Composite;
  SlabEpoch [SlabPart<C>, Absent, EpochPart] Composite;
  /// All three.
  Hybrid [SlabPart<C>, SpansPart, EpochPart] Composite;
}

// ------------------------------------------------------------------ engines

/// One engine of a composite, or its absence. The defaults refuse.
pub trait Engine<C: Config>: Sized {
  const PRESENT: bool = false;

  #[inline(always)]
  fn min_granules(_opts: &Options) -> Result<usize, InitError> {
    Ok(0)
  }
  unsafe fn new(pool: &mut Pool, directory: usize, opts: &Options) -> Result<Self, InitError>;
  #[inline(always)]
  fn allocate(
    &mut self,
    _pool: &mut Pool,
    _layout: Layout,
    _zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    Err(AllocError)
  }
  #[inline(always)]
  unsafe fn deallocate(&mut self, _pool: &mut Pool, _id: u32, _addr: usize, _old: Layout) -> bool {
    false
  }
  #[inline(always)]
  unsafe fn deallocate_huge(&mut self, _pool: &mut Pool, _start: u32, _count: u32) {}
  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, _addr: usize, _old: Layout) -> Option<bool> {
    None
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    _id: u32,
    _addr: usize,
    _old: Layout,
    _new: Layout,
    _kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    None
  }
  #[inline(always)]
  unsafe fn resize_huge_in_place(
    &mut self,
    _pool: &mut Pool,
    _start: u32,
    _old: Layout,
    _new: Layout,
    _kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    None
  }
  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, _addr: usize, _old: Layout) -> usize {
    0
  }
  #[inline(always)]
  fn live_allocs(&self) -> usize {
    0
  }
  #[inline(always)]
  fn meta_bytes(&self) -> usize {
    0
  }
  #[inline(always)]
  fn purge(&mut self, _pool: &mut Pool) -> usize {
    0
  }
  #[inline(always)]
  fn report(&self, _pool: &Pool, _stats: &mut ArenaStats) {}
  #[inline(always)]
  fn zero_on_free(&self) -> bool {
    false
  }
  #[inline(always)]
  fn set_cache_limit(&mut self, _pool: &mut Pool, _limit: usize) {}
  #[inline(always)]
  fn advance_epoch(&mut self, _pool: &mut Pool) {}
  #[inline(always)]
  fn reset_idle(&mut self, _pool: &mut Pool) {}
  #[inline(always)]
  fn try_reset_all(&mut self, _pool: &mut Pool) -> Result<(), ResetError> {
    Ok(())
  }
}

/// An engine that is not there.
pub struct Absent;

impl<C: Config> Engine<C> for Absent {
  #[inline(always)]
  unsafe fn new(_pool: &mut Pool, _directory: usize, _opts: &Options) -> Result<Self, InitError> {
    Ok(Self)
  }
}

#[repr(transparent)]
pub struct SlabPart<C: Config>(SlabReal<C>);

impl<C: Config> Engine<C> for SlabPart<C> {
  const PRESENT: bool = true;

  fn min_granules(_opts: &Options) -> Result<usize, InitError> {
    SlabReal::<C>::min_data_granules()
  }
  unsafe fn new(pool: &mut Pool, directory: usize, opts: &Options) -> Result<Self, InitError> {
    Ok(Self(unsafe {
      SlabReal::<C>::new_with_directory(pool, directory, opts.slab(), opts.memory().zero_on_free())?
    }))
  }
  #[inline(always)]
  fn allocate(
    &mut self,
    pool: &mut Pool,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self.0.allocate(pool, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn deallocate(&mut self, pool: &mut Pool, id: u32, addr: usize, _old: Layout) -> bool {
    unsafe { self.0.deallocate_with_id(pool, id, addr) };
    false
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    unsafe {
      self
        .0
        .resize_in_place_by_id(id, addr, old, new, kind == Resize::GrowZeroed)
    }
  }
  #[inline(always)]
  unsafe fn usable_len(&self, id: u32, _addr: usize, _old: Layout) -> usize {
    unsafe { self.0.live_slot_size_by_id(id) }
  }
  fn live_allocs(&self) -> usize {
    self.0.slab_region_live_allocs()
  }
  fn meta_bytes(&self) -> usize {
    self.0.internal_meta_active_bytes()
  }
  fn purge(&mut self, pool: &mut Pool) -> usize {
    self.0.purge_to_pool(pool)
  }
  fn report(&self, _pool: &Pool, stats: &mut ArenaStats) {
    stats.slab = Some(self.0.stats());
  }
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.0.zero_on_free()
  }
  fn set_cache_limit(&mut self, pool: &mut Pool, limit: usize) {
    self.0.set_empty_page_cache_limit(pool, limit);
  }
}

/// TLSF over spans of the pool, and the huge spans beside them.
pub struct SpansPart {
  huge_direct_threshold: usize,
  huge_live_allocs: usize,
  zero_on_free: bool,
  tlsf: TlsfReal,
}

impl<C: Config> Engine<C> for SpansPart {
  const PRESENT: bool = true;

  fn min_granules(opts: &Options) -> Result<usize, InitError> {
    let span = opts
      .tlsf()
      .validate_composite_span::<SHIFT, DefaultTlsfProfile>()?;
    TlsfReal::min_data_granules(span)
  }
  unsafe fn new(pool: &mut Pool, directory: usize, opts: &Options) -> Result<Self, InitError> {
    let zero_on_free = opts.memory().zero_on_free();
    Ok(Self {
      huge_direct_threshold: rounded_huge_threshold::<SHIFT>(opts.tlsf().huge_direct_threshold()),
      huge_live_allocs: 0,
      zero_on_free,
      tlsf: unsafe { TlsfReal::new(pool, directory, opts.tlsf(), zero_on_free)? },
    })
  }
  #[inline(always)]
  fn allocate(
    &mut self,
    pool: &mut Pool,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if layout.size() >= self.huge_direct_threshold
      && let Ok(block) = pool.alloc_huge(layout, zeroed)
    {
      self.huge_live_allocs += 1;
      return Ok(block);
    }
    self.tlsf.allocate(pool, layout, zeroed)
  }
  #[inline(always)]
  unsafe fn deallocate(&mut self, pool: &mut Pool, id: u32, addr: usize, _old: Layout) -> bool {
    unsafe { self.tlsf.deallocate_with_id(pool, id, addr) };
    false
  }
  #[inline(always)]
  unsafe fn deallocate_huge(&mut self, pool: &mut Pool, start: u32, count: u32) {
    unsafe { pool.deallocate_huge(start, count, self.zero_on_free) };
    self.huge_live_allocs -= 1;
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    _id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    unsafe { self.tlsf.resize_in_place(addr, old, new, kind) }
  }
  #[inline(always)]
  unsafe fn resize_huge_in_place(
    &mut self,
    pool: &mut Pool,
    start: u32,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    unsafe {
      pool.resize_huge_in_place(
        start,
        old,
        new,
        kind == Resize::GrowZeroed,
        self.zero_on_free,
      )
    }
  }
  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, addr: usize, _old: Layout) -> usize {
    unsafe { self.tlsf.usable_len(addr) }
  }
  fn live_allocs(&self) -> usize {
    self
      .tlsf
      .live_allocs()
      .saturating_add(self.huge_live_allocs)
  }
  fn meta_bytes(&self) -> usize {
    self.tlsf.internal_meta_active_bytes()
  }
  fn purge(&mut self, pool: &mut Pool) -> usize {
    self.tlsf.purge_to_pool(pool)
  }
  fn report(&self, _pool: &Pool, stats: &mut ArenaStats) {
    stats.tlsf = Some(self.tlsf.stats());
  }
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.zero_on_free
  }
  fn set_cache_limit(&mut self, pool: &mut Pool, limit: usize) {
    let _ = self.tlsf.set_empty_span_cache_limit(pool, limit);
  }
}

#[repr(transparent)]
pub struct EpochPart(EpochReal);

impl<C: Config> Engine<C> for EpochPart {
  const PRESENT: bool = true;

  fn min_granules(opts: &Options) -> Result<usize, InitError> {
    EpochReal::min_data_granules(opts.epoch())
  }
  unsafe fn new(pool: &mut Pool, directory: usize, opts: &Options) -> Result<Self, InitError> {
    Ok(Self(unsafe {
      EpochReal::new_with_directory(pool, directory, opts.epoch(), opts.memory().zero_on_free())?
    }))
  }
  #[inline(always)]
  fn allocate(
    &mut self,
    pool: &mut Pool,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    if zeroed {
      self.0.allocate_zeroed(pool, layout)
    } else {
      self.0.allocate(pool, layout)
    }
  }
  #[inline(always)]
  unsafe fn deallocate(&mut self, pool: &mut Pool, _id: u32, addr: usize, old: Layout) -> bool {
    unsafe { self.0.deallocate_addr(pool, addr, old) }
  }
  #[inline(always)]
  unsafe fn try_deallocate_active(&mut self, addr: usize, old: Layout) -> Option<bool> {
    unsafe { self.0.try_deallocate_active(addr, old) }
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    _id: u32,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<NonNull<[u8]>> {
    unsafe {
      self
        .0
        .resize_in_place(addr, old, new, kind == Resize::GrowZeroed)
    }
  }
  #[inline(always)]
  unsafe fn usable_len(&self, _id: u32, _addr: usize, old: Layout) -> usize {
    old.size()
  }
  fn live_allocs(&self) -> usize {
    self.0.epoch_region_live_allocs()
  }
  fn meta_bytes(&self) -> usize {
    self.0.internal_meta_active_bytes()
  }
  fn purge(&mut self, pool: &mut Pool) -> usize {
    self.0.purge_to_pool(pool)
  }
  fn report(&self, pool: &Pool, stats: &mut ArenaStats) {
    stats.epoch = Some(self.0.stats(pool));
  }
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.0.zero_on_free()
  }
  fn advance_epoch(&mut self, pool: &mut Pool) {
    self.0.advance_epoch(pool);
  }
  fn reset_idle(&mut self, pool: &mut Pool) {
    self.0.reset_idle(pool);
  }
  fn try_reset_all(&mut self, pool: &mut Pool) -> Result<(), ResetError> {
    self.0.try_reset_all(pool)
  }
}

// ------------------------------------------------------------------ the composite

type SlabOf<C> = <<C as Config>::Engines as Engines>::Slab<C>;
type TlsfOf<C> = <<C as Config>::Engines as Engines>::Tlsf<C>;
type EpochOf<C> = <<C as Config>::Engines as Engines>::Epoch<C>;
type LocalOf<'a, C> = <<C as Config>::Engines as Engines>::Local<'a, C>;

/// What an arena asks of its backend beside allocation. An engine that is not there does nothing.
#[doc(hidden)]
pub trait Control<'a>: Backend {
  fn try_borrowed(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError>;
  fn set_slab_empty_page_cache_limit(&mut self, _limit: usize) {}
  fn set_tlsf_empty_span_cache_limit(&mut self, _limit: usize) {}
  fn advance_epoch(&mut self) {}
  fn reset_idle(&mut self) {}
  fn try_reset_all(&mut self) -> Result<(), ResetError> {
    Ok(())
  }
}

#[repr(C)]
pub struct Composite<'a, C: Config> {
  epoch: EpochOf<C>,
  region: Region<'a>,
  counts: Accounting<<C::Metrics as MetricsPolicy>::Storage>,
  // Keep the large free-run index behind the active chunk and the accounting.
  pool: Pool,
  slab: SlabOf<C>,
  tlsf: TlsfOf<C>,
}

impl<'a, C: Config> Composite<'a, C> {
  const SLAB: bool = <SlabOf<C> as Engine<C>>::PRESENT;
  const TLSF: bool = <TlsfOf<C> as Engine<C>>::PRESENT;
  const EPOCH: bool = <EpochOf<C> as Engine<C>>::PRESENT;
  const ENGINES: usize = Self::SLAB as usize + Self::TLSF as usize + Self::EPOCH as usize;

  fn build(mut region: Region<'a>, opts: Options) -> Result<Self, InitError> {
    let minimum = [
      SlabOf::<C>::min_granules(&opts)?,
      TlsfOf::<C>::min_granules(&opts)?,
      EpochOf::<C>::min_granules(&opts)?,
    ]
    .into_iter()
    .try_fold(0usize, usize::checked_add)
    .ok_or(InitError::CapacityTooSmall)?;
    let layout = MetadataLayout::new::<SHIFT>(region.usable_len, Self::ENGINES)?;
    if (layout.num_data_granules() as usize) < minimum {
      return Err(InitError::CapacityTooSmall);
    }
    region.initialize(layout.metadata_reserved_bytes, opts.memory())?;
    let mut pool = unsafe { Pool::new(region.usable_base, layout) };
    let (slab, tlsf, epoch) = unsafe {
      (
        SlabOf::<C>::new(&mut pool, 0, &opts)?,
        TlsfOf::<C>::new(&mut pool, Self::SLAB as usize, &opts)?,
        EpochOf::<C>::new(&mut pool, Self::SLAB as usize + Self::TLSF as usize, &opts)?,
      )
    };
    let mut counts = Accounting::default();
    if region.hugepage_fallback {
      counts.diagnostics.record_hugepage_fallback();
    }
    Ok(Self {
      epoch,
      region,
      counts,
      pool,
      slab,
      tlsf,
    })
  }

  #[cold]
  #[inline(never)]
  fn allocate_spans_cold(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self.tlsf.allocate(&mut self.pool, layout, zeroed)
  }

  #[inline(always)]
  unsafe fn deallocate_other(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
  ) -> bool {
    match entry.owner(granule) {
      Some(PageOwner::TlsfSpan(id)) if Self::TLSF => unsafe {
        self.tlsf.deallocate(&mut self.pool, id, addr, old)
      },
      Some(PageOwner::HugeSpan { start, count }) if Self::TLSF => {
        unsafe { self.tlsf.deallocate_huge(&mut self.pool, start, count) };
        false
      }
      Some(PageOwner::BumpEpoch(id)) if Self::EPOCH => unsafe {
        self.epoch.deallocate(&mut self.pool, id, addr, old)
      },
      _ => false,
    }
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_other_cold(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
  ) -> bool {
    unsafe { self.deallocate_other(granule, entry, addr, old) }
  }

  #[cold]
  #[inline(never)]
  unsafe fn deallocate_epoch_cold(&mut self, addr: usize, old: Layout) -> bool {
    unsafe { self.deallocate_region(addr, old) }
  }

  #[inline(always)]
  unsafe fn resize_other(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    match entry.owner(granule)? {
      PageOwner::TlsfSpan(id) if Self::TLSF => {
        unsafe { self.tlsf.resize_in_place(id, addr, old, new, kind) }.map(|b| (b, false))
      }
      PageOwner::HugeSpan { start, .. } if Self::TLSF => unsafe {
        self
          .tlsf
          .resize_huge_in_place(&mut self.pool, start, old, new, kind)
      }
      .map(|b| (b, false)),
      PageOwner::BumpEpoch(id) if Self::EPOCH => {
        unsafe { self.epoch.resize_in_place(id, addr, old, new, kind) }.map(|b| (b, true))
      }
      _ => None,
    }
  }

  #[inline(never)]
  unsafe fn resize_other_outlined(
    &mut self,
    granule: u32,
    entry: PageMapEntry,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    unsafe { self.resize_other(granule, entry, addr, old, new, kind) }
  }

  #[cold]
  #[inline(never)]
  unsafe fn resize_epoch_cold(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    unsafe { self.resize_in_place(addr, old, new, kind) }
  }
}

impl<C: Config> sealed::Sealed for Composite<'_, C> {}
impl<C: Config> LocalArenaBackend for Composite<'_, C> {}

impl<C: Config> EpochBackend for Composite<'_, C>
where
  C::Engines: HasEpoch,
{
  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
  }
  fn reset_idle(&mut self) {
    self.epoch.reset_idle(&mut self.pool);
  }
  fn try_reset_all(&mut self) -> Result<(), ResetError> {
    self.epoch.try_reset_all(&mut self.pool)
  }
}
impl<C: Config> LocalEpochBackend for Composite<'_, C> where C::Engines: HasEpoch {}
impl<C: Config> SlabBackend for Composite<'_, C>
where
  C::Engines: HasSlab,
{
  fn set_slab_empty_page_cache_limit(&mut self, limit: usize) {
    self.slab.set_cache_limit(&mut self.pool, limit);
  }
}
impl<C: Config> LocalSlabBackend for Composite<'_, C> where C::Engines: HasSlab {}
impl<C: Config> TlsfCompositeBackend for Composite<'_, C>
where
  C::Engines: HasTlsf,
{
  fn set_tlsf_empty_span_cache_limit(&mut self, limit: usize) {
    self.tlsf.set_cache_limit(&mut self.pool, limit);
  }
}
impl<C: Config> LocalTlsfCompositeBackend for Composite<'_, C> where C::Engines: HasTlsf {}

impl<'a, C: Config> Control<'a> for Composite<'a, C> {
  fn set_slab_empty_page_cache_limit(&mut self, limit: usize) {
    self.slab.set_cache_limit(&mut self.pool, limit);
  }
  fn set_tlsf_empty_span_cache_limit(&mut self, limit: usize) {
    self.tlsf.set_cache_limit(&mut self.pool, limit);
  }
  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
  }
  fn reset_idle(&mut self) {
    self.epoch.reset_idle(&mut self.pool);
  }
  fn try_reset_all(&mut self) -> Result<(), ResetError> {
    self.epoch.try_reset_all(&mut self.pool)
  }
  fn try_borrowed(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    Self::build(Region::try_from_slice(buf, granule_size(SHIFT))?, opts)
  }
}

impl<C: Config> Backend for Composite<'_, C> {
  type Tracker = <C::Metrics as MetricsPolicy>::Storage;
  const FALLBACK_GLOBAL: bool = matches!(C::ON_EXHAUSTED, OnExhausted::FallbackGlobal);

  fn try_owned(opts: Options, _token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    opts.validate::<SHIFT>()?;
    Self::build(Region::try_new(opts.memory(), granule_size(SHIFT))?, opts)
  }
  #[inline]
  fn zero_on_free(&self) -> bool {
    self.slab.zero_on_free() || self.tlsf.zero_on_free() || self.epoch.zero_on_free()
  }
  #[inline]
  fn bounds(&self) -> (NonNull<u8>, usize) {
    (self.region.usable_base, self.region.usable_len)
  }
  fn leak_backing(&mut self) {
    self.region.leak_backing();
  }
  fn total_live_allocs(&self) -> usize {
    self
      .slab
      .live_allocs()
      .saturating_add(self.tlsf.live_allocs())
      .saturating_add(self.epoch.live_allocs())
      .saturating_add(self.counts.fallback_live_allocs)
  }
  #[inline]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    &mut self.counts
  }
  fn stats(&self) -> ArenaStats {
    let meta = self
      .slab
      .meta_bytes()
      .saturating_add(self.tlsf.meta_bytes())
      .saturating_add(self.epoch.meta_bytes());
    let mut stats = ArenaStats {
      pool: build_pool_stats(&self.region, &self.pool, meta),
      region_live_allocs: self.total_live_allocs() - self.counts.fallback_live_allocs,
      fallback_live_allocs: self.counts.fallback_live_allocs,
      metrics: self.counts.metrics.snapshot(),
      ..ArenaStats::default()
    };
    self.slab.report(&self.pool, &mut stats);
    self.tlsf.report(&self.pool, &mut stats);
    self.epoch.report(&self.pool, &mut stats);
    stats
  }
  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    let returned = self
      .slab
      .purge(&mut self.pool)
      .saturating_add(self.tlsf.purge(&mut self.pool))
      .saturating_add(self.epoch.purge(&mut self.pool));
    finish_pool_purge(
      &self.region,
      &self.pool,
      returned,
      mode,
      &mut self.counts.diagnostics,
    )
  }

  #[inline(always)]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    if Self::SLAB {
      if let Ok(block) = self.slab.allocate(&mut self.pool, layout, zeroed) {
        return Ok(block);
      }
      // Beside a slab, everything else is the rare case.
      return if Self::TLSF {
        self.allocate_spans_cold(layout, zeroed)
      } else {
        Err(AllocError)
      };
    }
    if Self::TLSF {
      return self.tlsf.allocate(&mut self.pool, layout, zeroed);
    }
    self.epoch.allocate(&mut self.pool, layout, zeroed)
  }

  #[inline(always)]
  fn allocate_epoch_region(
    &mut self,
    layout: Layout,
    zeroed: bool,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self.epoch.allocate(&mut self.pool, layout, zeroed)
  }

  #[inline]
  unsafe fn live_block_phys_len(&self, addr: usize, old: Layout) -> usize {
    if !Self::SLAB && !Self::TLSF {
      return old.size();
    }
    unsafe {
      match self.pool.owner_for_addr(addr) {
        Some(PageOwner::SmallSlab(id)) if Self::SLAB => self.slab.usable_len(id, addr, old),
        Some(PageOwner::TlsfSpan(id)) if Self::TLSF => self.tlsf.usable_len(id, addr, old),
        Some(PageOwner::HugeSpan { count, .. }) if Self::TLSF => {
          granules_to_bytes(count, SHIFT).unwrap_or(0)
        }
        Some(PageOwner::BumpEpoch(_)) if Self::EPOCH => old.size(),
        _ => 0,
      }
    }
  }

  #[inline(always)]
  unsafe fn deallocate_region(&mut self, addr: usize, old: Layout) -> bool {
    if !Self::SLAB && !Self::TLSF {
      // The epoch engine alone asks its active chunk before the page map.
      return unsafe { self.epoch.deallocate(&mut self.pool, 0, addr, old) };
    }
    let Some((granule, entry)) = self.pool.page_entry_for_addr(addr) else {
      return false;
    };
    if Self::SLAB {
      if let Some(id) = entry.slab_id() {
        return unsafe { self.slab.deallocate(&mut self.pool, id, addr, old) };
      }
      return if Self::TLSF || Self::EPOCH {
        unsafe { self.deallocate_other_cold(granule, entry, addr, old) }
      } else {
        false
      };
    }
    unsafe { self.deallocate_other(granule, entry, addr, old) }
  }

  #[inline(always)]
  unsafe fn deallocate_epoch_region(&mut self, addr: usize, old: Layout) -> bool {
    if !Self::SLAB && !Self::TLSF {
      return unsafe { self.deallocate_region(addr, old) };
    }
    if let Some(rewound) = unsafe { self.epoch.try_deallocate_active(addr, old) } {
      return rewound;
    }
    unsafe { self.deallocate_epoch_cold(addr, old) }
  }

  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    if !Self::SLAB && !Self::TLSF {
      return unsafe { self.epoch.resize_in_place(0, addr, old, new, kind) }.map(|b| (b, true));
    }
    let (granule, entry) = self.pool.page_entry_for_addr(addr)?;
    if Self::SLAB {
      if let Some(id) = entry.slab_id() {
        return unsafe { self.slab.resize_in_place(id, addr, old, new, kind) }.map(|b| (b, false));
      }
      return if Self::TLSF || Self::EPOCH {
        unsafe { self.resize_other_outlined(granule, entry, addr, old, new, kind) }
      } else {
        None
      };
    }
    unsafe { self.resize_other(granule, entry, addr, old, new, kind) }
  }

  #[inline(always)]
  unsafe fn resize_in_place_epoch(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    if let Some(block) = unsafe { self.epoch.resize_in_place(0, addr, old, new, kind) } {
      return Some((block, true));
    }
    if !Self::SLAB && !Self::TLSF {
      return None;
    }
    unsafe { self.resize_epoch_cold(addr, old, new, kind) }
  }
}

/// The local arena with TLSF alone: one permanent span, no pool, no page map. It keeps its own
/// small backend.
pub struct WholeTlsf<'a, C: Config>(LocalTlsfInner<'a, DefaultTlsfProfile, OomOf<C>, C::Metrics>);

impl<C: Config> sealed::Sealed for WholeTlsf<'_, C> {}
impl<C: Config> LocalArenaBackend for WholeTlsf<'_, C> {}
impl<'a, C: Config> Control<'a> for WholeTlsf<'a, C> {
  fn try_borrowed(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    let region = Region::try_from_slice(buf, DefaultTlsfProfile::MIN_ALIGN)?;
    Ok(Self(LocalTlsfInner::build(region, opts)?))
  }
}
impl<C: Config> Backend for WholeTlsf<'_, C> {
  type Tracker = <C::Metrics as MetricsPolicy>::Storage;
  const FALLBACK_GLOBAL: bool = matches!(C::ON_EXHAUSTED, OnExhausted::FallbackGlobal);
  fn try_owned(opts: Options, token: OwnerToken) -> Result<Self, InitError>
  where
    Self: 'static,
  {
    Ok(Self(LocalTlsfInner::try_owned(opts, token)?))
  }
  fn zero_on_free(&self) -> bool {
    self.0.zero_on_free()
  }
  fn bounds(&self) -> (NonNull<u8>, usize) {
    self.0.bounds()
  }
  fn leak_backing(&mut self) {
    self.0.leak_backing();
  }
  fn total_live_allocs(&self) -> usize {
    self.0.total_live_allocs()
  }
  #[inline(always)]
  fn counts_mut(&mut self) -> &mut Accounting<Self::Tracker> {
    self.0.counts_mut()
  }
  fn stats(&self) -> ArenaStats {
    self.0.stats()
  }
  fn purge(&mut self, mode: PurgeMode) -> PurgeReport {
    self.0.purge(mode)
  }
  #[inline(always)]
  fn allocate_region(&mut self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    self.0.allocate_region(layout, zeroed)
  }
  #[inline(always)]
  unsafe fn live_block_phys_len(&self, addr: usize, old: Layout) -> usize {
    unsafe { self.0.live_block_phys_len(addr, old) }
  }
  #[inline(always)]
  unsafe fn deallocate_region(&mut self, addr: usize, old: Layout) -> bool {
    unsafe { self.0.deallocate_region(addr, old) }
  }
  #[inline(always)]
  unsafe fn resize_in_place(
    &mut self,
    addr: usize,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Option<(NonNull<[u8]>, bool)> {
    unsafe { self.0.resize_in_place(addr, old, new, kind) }
  }
}

// ------------------------------------------------------------------ the arena

/// A single-threaded arena.
pub struct LocalArena<'a, C: Config = Hybrid> {
  cell: LocalCell<LocalOf<'a, C>>,
  // Says `!Send` and `!Sync` in the type itself, whatever the engines hold.
  _thread: PhantomData<*mut ()>,
}

pub type LocalSlabArena<'a> = LocalArena<'a, Slab>;
pub type LocalTlsfArena<'a> = LocalArena<'a, Tlsf>;
pub type LocalEpochArena<'a> = LocalArena<'a, Epoch>;
pub type LocalSlabTlsfArena<'a> = LocalArena<'a, SlabTlsf>;
pub type LocalTlsfEpochArena<'a> = LocalArena<'a, TlsfEpoch>;
pub type LocalSlabEpochArena<'a> = LocalArena<'a, SlabEpoch>;
pub type LocalHybridArena<'a> = LocalArena<'a, Hybrid>;

impl<C: Config> LocalArena<'static, C> {
  /// Reserves memory of its own.
  pub fn try_new(opts: Options) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    Ok(Self {
      cell: LocalCell::new(LocalOf::<'static, C>::try_owned(opts, OwnerToken(()))?),
      _thread: PhantomData,
    })
  }
}

impl<'a, C: Config> LocalArena<'a, C> {
  /// Uses `buf` as its region.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    Ok(Self {
      cell: LocalCell::new(LocalOf::<'a, C>::try_borrowed(buf, opts)?),
      _thread: PhantomData,
    })
  }

  /// The addresses of the region.
  pub fn bounds(&self) -> Range<usize> {
    self.cell.region_root_addr..self.cell.region_root_addr + self.cell.region_usable_len
  }

  /// Whether `ptr` points into the region.
  #[inline]
  pub fn contains(&self, ptr: *const u8) -> bool {
    ptr.addr().wrapping_sub(self.cell.region_root_addr) < self.cell.region_usable_len
  }

  /// The epoch view of this arena.
  // The bound stands on the method: the compiler then prints the text of `HasEpoch`.
  #[inline]
  pub fn epoch(&self) -> EpochView<&Self>
  where
    C::Engines: HasEpoch,
  {
    EpochView(self)
  }

  control_methods!();
}

impl<C: Config> LocalArena<'_, C>
where
  C::Engines: HasEpoch,
{
  epoch_methods!();
}

impl<C: Config> LocalArena<'_, C>
where
  C::Engines: HasSlab,
{
  slab_methods!();
}

impl<C: Config> LocalArena<'_, C>
where
  C::Engines: HasTlsf,
{
  tlsf_composite_methods!();
}

impl<'a, C: Config> LocalOwner for LocalArena<'a, C> {
  type Target = LocalOf<'a, C>;
  type Owner<'b>
    = ()
  where
    Self: 'b;
  #[inline(always)]
  fn access_owner(&self) {}
  #[inline(always)]
  fn cell(&self) -> &LocalCell<Self::Target> {
    &self.cell
  }
}

unsafe impl<C: Config> Allocator for LocalArena<'_, C> {
  super::allocator_methods!();
}

// ------------------------------------------------------------------ one epoch view

struct EpochEntry<'b, B: LocalArenaBackend>(&'b LocalCell<B>);

impl<B: LocalArenaBackend> LocalOwner for EpochEntry<'_, B> {
  const EPOCH_VIEW: bool = true;
  type Target = B;
  type Owner<'a>
    = ()
  where
    Self: 'a;
  #[inline(always)]
  fn access_owner(&self) {}
  #[inline(always)]
  fn cell(&self) -> &LocalCell<B> {
    self.0
  }
}

/// An arena with an epoch engine, or something that leads to one.
pub trait EpochAccess: sealed::Sealed {
  #[doc(hidden)]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError>;
  #[doc(hidden)]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout);
  #[doc(hidden)]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError>;
}

impl<C: Config> sealed::Sealed for LocalArena<'_, C> {}
impl<C: Config> EpochAccess for LocalArena<'_, C>
where
  C::Engines: HasEpoch,
{
  #[inline(always)]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    EpochEntry(&self.cell).allocate_impl(layout, zeroed)
  }
  #[inline(always)]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
    unsafe { EpochEntry(&self.cell).deallocate_impl(ptr, old) }
  }
  #[inline(always)]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    unsafe { EpochEntry(&self.cell).resize_impl(ptr, old, new, kind) }
  }
}

macro_rules! epoch_through {
  ($([$($g:tt)*] $ty:ty;)*) => {$(
    impl<$($g)*> sealed::Sealed for $ty {}
    impl<$($g)*> EpochAccess for $ty {
      #[inline(always)]
      fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
        (**self).allocate_epoch(layout, zeroed)
      }
      #[inline(always)]
      unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
        unsafe { (**self).deallocate_epoch(ptr, old) }
      }
      #[inline(always)]
      unsafe fn resize_epoch(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
        kind: Resize,
      ) -> Result<NonNull<[u8]>, AllocError> {
        unsafe { (**self).resize_epoch(ptr, old, new, kind) }
      }
    }
  )*};
}

epoch_through! {
  [T: ?Sized + EpochAccess] &T;
  [T: ?Sized + EpochAccess] Rc<T>;
  [T: ?Sized + EpochAccess] Arc<T>;
}

/// Allocates in the epoch engine of the arena that `A` leads to.
#[derive(Debug, Clone, Copy)]
pub struct EpochView<A>(A);

impl<A: EpochAccess> EpochView<A> {
  #[inline]
  pub const fn new(arena: A) -> Self {
    Self(arena)
  }
  #[inline]
  pub const fn arena(&self) -> &A {
    &self.0
  }
}

unsafe impl<A: EpochAccess> Allocator for EpochView<A> {
  #[inline(always)]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    self.0.allocate_epoch(layout, false)
  }
  #[inline(always)]
  fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    self.0.allocate_epoch(layout, true)
  }
  #[inline(always)]
  unsafe fn deallocate(&self, ptr: NonNull<u8>, old: Layout) {
    unsafe { self.0.deallocate_epoch(ptr, old) }
  }
  #[inline(always)]
  unsafe fn grow(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    unsafe { self.0.resize_epoch(ptr, old, new, Resize::Grow) }
  }
  #[inline(always)]
  unsafe fn grow_zeroed(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    unsafe { self.0.resize_epoch(ptr, old, new, Resize::GrowZeroed) }
  }
  #[inline(always)]
  unsafe fn shrink(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
  ) -> Result<NonNull<[u8]>, AllocError> {
    unsafe { self.0.resize_epoch(ptr, old, new, Resize::Shrink) }
  }
}

// ------------------------------------------------------------------ handles without a size

/// Where a handle keeps its arena.
#[doc(hidden)]
pub trait ArenaSlot {
  type Arena;
  fn init(&self, opts: Options) -> Result<(), InitError>;
  fn get(&self) -> Option<&Self::Arena>;
}

/// A zero-sized handle to an arena that lives in a thread-local or in a static.
///
/// # Safety
/// `reach` always leads to the one slot of this type, for this thread or for the process.
pub unsafe trait ArenaHandle: Copy + 'static {
  type Arena: Allocator + 'static;
  #[doc(hidden)]
  type Slot: ArenaSlot<Arena = Self::Arena>;
  #[doc(hidden)]
  fn reach<R>(f: impl FnOnce(&Self::Slot) -> R) -> Option<R>;

  /// Builds the arena behind this handle.
  fn init(self, opts: Options) -> Result<(), InitError> {
    Self::reach(|slot| slot.init(opts)).unwrap_or(Err(InitError::ThreadTeardown))
  }

  /// Gives `f` the arena, or returns `None`: not initialised, or this thread is ending.
  #[inline]
  fn with<R>(self, f: impl FnOnce(&Self::Arena) -> R) -> Option<R> {
    Self::reach(|slot| slot.get().map(f)).flatten()
  }

  /// The epoch view of the arena behind this handle.
  #[inline]
  fn epoch(self) -> EpochView<Behind<Self>>
  where
    Self::Arena: EpochAccess,
  {
    EpochView(Behind(self))
  }
}

/// The arena behind the handle `H`. As small, and as `Send`, as `H` itself.
#[derive(Debug, Clone, Copy)]
pub struct Behind<H>(pub(crate) H);

impl<H: ArenaHandle> Behind<H> {
  #[inline]
  pub const fn new(handle: H) -> Self {
    Self(handle)
  }
}

unsafe impl<H: ArenaHandle> Allocator for Behind<H> {
  #[inline]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    self
      .0
      .with(|arena| arena.allocate(layout))
      .unwrap_or(Err(AllocError))
  }
  #[inline]
  unsafe fn deallocate(&self, ptr: NonNull<u8>, old: Layout) {
    let _ = self.0.with(|arena| unsafe { arena.deallocate(ptr, old) });
  }
}

impl<H: ArenaHandle> sealed::Sealed for Behind<H> {}
impl<H: ArenaHandle> EpochAccess for Behind<H>
where
  H::Arena: EpochAccess,
{
  #[inline]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    self
      .0
      .with(|arena| arena.allocate_epoch(layout, zeroed))
      .unwrap_or(Err(AllocError))
  }
  #[inline]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
    let _ = self
      .0
      .with(|arena| unsafe { arena.deallocate_epoch(ptr, old) });
  }
  #[inline]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self
      .0
      .with(|arena| unsafe { arena.resize_epoch(ptr, old, new, kind) })
      .unwrap_or(Err(AllocError))
  }
}

/// The slot behind a thread-local handle.
#[doc(hidden)]
pub struct ThreadSlot<C: Config> {
  arena: Cell<Option<NonNull<LocalArena<'static, C>>>>,
}

impl<C: Config> ThreadSlot<C> {
  #[allow(clippy::new_without_default)]
  pub const fn new() -> Self {
    Self {
      arena: Cell::new(None),
    }
  }
}

impl<C: Config> ArenaSlot for ThreadSlot<C> {
  type Arena = LocalArena<'static, C>;
  fn init(&self, opts: Options) -> Result<(), InitError> {
    let arena = std::boxed::Box::new(LocalArena::try_new(opts)?);
    if self.arena.get().is_some() {
      return Err(InitError::AlreadyInitialized);
    }
    self
      .arena
      .set(NonNull::new(std::boxed::Box::into_raw(arena)));
    Ok(())
  }
  #[inline]
  fn get(&self) -> Option<&Self::Arena> {
    self.arena.get().map(|arena| unsafe { arena.as_ref() })
  }
}

impl<C: Config> Drop for ThreadSlot<C> {
  fn drop(&mut self) {
    if let Some(arena) = self.arena.take() {
      drop(unsafe { std::boxed::Box::from_raw(arena.as_ptr()) });
    }
  }
}

/// The slot behind a static handle.
#[doc(hidden)]
pub struct StaticSlot<C: SharedParts> {
  arena: OnceLock<SyncArena<'static, C>>,
}

impl<C: SharedParts> StaticSlot<C> {
  #[allow(clippy::new_without_default)]
  pub const fn new() -> Self {
    Self {
      arena: OnceLock::new(),
    }
  }
  #[inline]
  pub fn get(&'static self) -> Option<&'static SyncArena<'static, C>> {
    self.arena.get()
  }
}

impl<C: SharedParts> ArenaSlot for StaticSlot<C> {
  type Arena = SyncArena<'static, C>;
  fn init(&self, opts: Options) -> Result<(), InitError> {
    self
      .arena
      .set(SyncArena::try_new(opts)?)
      .map_err(|_| InitError::AlreadyInitialized)
  }
  #[inline]
  fn get(&self) -> Option<&Self::Arena> {
    self.arena.get()
  }
}

#[doc(hidden)]
pub use std::thread_local as __thread_local;

/// Defines a zero-sized handle to an arena of the calling thread.
#[macro_export]
macro_rules! spike_thread_local_arena {
  ($(#[doc = $doc:expr])* $vis:vis struct $name:ident: $config:ty;) => {
    $(#[doc = $doc])*
    #[derive(Clone, Copy)]
    $vis struct $name {
      _thread: ::core::marker::PhantomData<*mut ()>,
    }
    #[allow(non_upper_case_globals, dead_code)]
    $vis const $name: $name = $name { _thread: ::core::marker::PhantomData };
    const _: () = {
      $crate::mem::spike::__thread_local! {
        static SLOT: $crate::mem::spike::ThreadSlot<$config> =
          const { $crate::mem::spike::ThreadSlot::new() };
      }
      // SAFETY: the key above belongs to this type alone.
      unsafe impl $crate::mem::spike::ArenaHandle for $name {
        type Arena = $crate::mem::spike::LocalArena<'static, $config>;
        type Slot = $crate::mem::spike::ThreadSlot<$config>;
        #[inline]
        fn reach<R>(f: impl ::core::ops::FnOnce(&Self::Slot) -> R) -> ::core::option::Option<R> {
          SLOT.try_with(f).ok()
        }
      }
    };
    $crate::spike_forward_allocator!($name);
  };
}
pub use crate::spike_thread_local_arena as thread_local_arena;

/// Defines a zero-sized handle to one arena for the whole process.
#[macro_export]
macro_rules! spike_static_arena {
  ($(#[doc = $doc:expr])* $vis:vis struct $name:ident: $config:ty;) => {
    $(#[doc = $doc])*
    #[derive(Clone, Copy)]
    $vis struct $name;
    const _: () = {
      static SLOT: $crate::mem::spike::StaticSlot<$config> =
        $crate::mem::spike::StaticSlot::new();
      // SAFETY: the static above belongs to this type alone.
      unsafe impl $crate::mem::spike::ArenaHandle for $name {
        type Arena = $crate::mem::spike::SyncArena<'static, $config>;
        type Slot = $crate::mem::spike::StaticSlot<$config>;
        #[inline]
        fn reach<R>(f: impl ::core::ops::FnOnce(&Self::Slot) -> R) -> ::core::option::Option<R> {
          ::core::option::Option::Some(f(&SLOT))
        }
      }
      impl $name {
        /// The arena, for as long as the process lives.
        #[allow(dead_code)]
        $vis fn get(
          self,
        ) -> ::core::option::Option<&'static $crate::mem::spike::SyncArena<'static, $config>> {
          SLOT.get()
        }
      }
    };
    $crate::spike_forward_allocator!($name);
  };
}
pub use crate::spike_static_arena as static_arena;

#[doc(hidden)]
#[macro_export]
macro_rules! spike_forward_allocator {
  ($name:ident) => {
    // SAFETY: forwards to the one arena behind this handle.
    unsafe impl ::core::alloc::Allocator for $name {
      #[inline]
      fn allocate(
        &self,
        layout: ::core::alloc::Layout,
      ) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        ::core::alloc::Allocator::allocate(&$crate::mem::spike::Behind::new(*self), layout)
      }
      #[inline]
      unsafe fn deallocate(&self, ptr: ::core::ptr::NonNull<u8>, layout: ::core::alloc::Layout) {
        // SAFETY: forwarded unchanged.
        unsafe {
          ::core::alloc::Allocator::deallocate(&$crate::mem::spike::Behind::new(*self), ptr, layout)
        }
      }
    }
  };
}

/// Today's positional parameters as a configuration, and today's names over the new arena.
/// The pull request that changes only the shape keeps every test through these.
pub mod bridge {
  use super::*;

  #[allow(clippy::type_complexity)]
  pub struct Params<E, C, T, TP, const P: u32, const S: u32, const TL: bool, const AR: bool, O, M>(
    PhantomData<(E, C, T, TP, O, M)>,
  );

  impl<
    E: Engines,
    C: SizeClassTable,
    T: FreeTracker,
    TP: TlsfProfile,
    const P: u32,
    const S: u32,
    const TL: bool,
    const AR: bool,
    O: OomPolicy,
    M: MetricsPolicy,
  > Config for Params<E, C, T, TP, P, S, TL, AR, O, M>
  {
    type Engines = E;
    type Metrics = M;
    const ON_EXHAUSTED: OnExhausted = if O::FALLBACK_GLOBAL {
      OnExhausted::FallbackGlobal
    } else {
      OnExhausted::ReturnError
    };
    const GRANULE_SHIFT: u32 = P;
    const SIZE_CLASSES: &'static [usize] = C::SLOTS;
    const SLOT_TRACKER: SlotTracker = if T::IS_BITMAP {
      SlotTracker::Bitmap
    } else {
      SlotTracker::Freelist
    };
    const EPOCH_TAIL_REUSE: bool = TL;
    const EPOCH_AUTO_RESET: bool = AR;
  }

  pub type LocalSlabArena<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    const P: u32 = 16,
    const S: u32 = 13,
    O = ReturnError,
    M = NoMetrics,
  > = LocalArena<'a, Params<Slab, C, T, DefaultTlsfProfile, P, S, true, true, O, M>>;

  pub type LocalTlsfArena<'a, TP = DefaultTlsfProfile, O = ReturnError, M = NoMetrics> = LocalArena<
    'a,
    Params<Tlsf, DefaultSlabClasses, IntrusiveFreelist, TP, 16, 13, true, true, O, M>,
  >;

  pub type LocalEpochArena<
    'a,
    const P: u32 = 16,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalArena<
    'a,
    Params<Epoch, DefaultSlabClasses, IntrusiveFreelist, DefaultTlsfProfile, P, 13, TL, AR, O, M>,
  >;

  pub type LocalHybridArena<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const P: u32 = 16,
    const S: u32 = 13,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = LocalArena<'a, Params<Hybrid, C, T, TP, P, S, TL, AR, O, M>>;

  pub type LocalHybridRef<
    'a,
    'b,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const P: u32 = 16,
    const S: u32 = 13,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = EpochView<&'a LocalHybridArena<'b, C, T, TP, P, S, TL, AR, O, M>>;

  pub type LocalSlabInner<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    const P: u32 = 16,
    const S: u32 = 13,
    O = ReturnError,
    M = NoMetrics,
  > = Composite<'a, Params<Slab, C, T, DefaultTlsfProfile, P, S, true, true, O, M>>;

  pub type LocalTlsfInner<'a, TP = DefaultTlsfProfile, O = ReturnError, M = NoMetrics> = WholeTlsf<
    'a,
    Params<Tlsf, DefaultSlabClasses, IntrusiveFreelist, TP, 16, 13, true, true, O, M>,
  >;

  pub type LocalEpochInner<
    'a,
    const P: u32 = 16,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = Composite<
    'a,
    Params<Epoch, DefaultSlabClasses, IntrusiveFreelist, DefaultTlsfProfile, P, 13, TL, AR, O, M>,
  >;

  pub type LocalHybridInner<
    'a,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const P: u32 = 16,
    const S: u32 = 13,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = Composite<'a, Params<Hybrid, C, T, TP, P, S, TL, AR, O, M>>;

  // The shared arenas have another order of parameters today.
  pub type SyncSlabArena<
    'a,
    const P: u32 = 16,
    const S: u32 = 13,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    O = ReturnError,
    M = NoMetrics,
  > = SyncArena<'a, Params<Slab, C, T, DefaultTlsfProfile, P, S, true, true, O, M>>;

  pub type SyncTlsfArena<
    'a,
    const P: u32 = 16,
    TP = DefaultTlsfProfile,
    O = ReturnError,
    M = NoMetrics,
  > =
    SyncArena<'a, Params<Tlsf, DefaultSlabClasses, IntrusiveFreelist, TP, P, 13, true, true, O, M>>;

  pub type SyncEpochArena<
    'a,
    const P: u32 = 16,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = SyncArena<
    'a,
    Params<Epoch, DefaultSlabClasses, IntrusiveFreelist, DefaultTlsfProfile, P, 13, TL, AR, O, M>,
  >;

  pub type SyncSlabTlsfArena<
    'a,
    const P: u32 = 16,
    const S: u32 = 13,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    O = ReturnError,
    M = NoMetrics,
  > = SyncArena<'a, Params<SlabTlsf, C, T, TP, P, S, true, true, O, M>>;

  pub type SyncHybridArena<
    'a,
    const P: u32 = 16,
    const S: u32 = 13,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = SyncArena<'a, Params<Hybrid, C, T, TP, P, S, TL, AR, O, M>>;

  pub type SyncTlsfEpochArena<
    'a,
    const P: u32 = 16,
    TP = DefaultTlsfProfile,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = SyncArena<
    'a,
    Params<TlsfEpoch, DefaultSlabClasses, IntrusiveFreelist, TP, P, 13, TL, AR, O, M>,
  >;

  pub type SyncSlabEpochArena<
    'a,
    const P: u32 = 16,
    const S: u32 = 13,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = SyncArena<'a, Params<SlabEpoch, C, T, DefaultTlsfProfile, P, S, TL, AR, O, M>>;

  pub type SyncHybridArenaHandle<
    'a,
    const P: u32 = 16,
    const S: u32 = 13,
    C = DefaultSlabClasses,
    T = IntrusiveFreelist,
    TP = DefaultTlsfProfile,
    const TL: bool = true,
    const AR: bool = true,
    O = ReturnError,
    M = NoMetrics,
  > = crate::mem::SyncHandle<SharedInner<'a, Params<Hybrid, C, T, TP, P, S, TL, AR, O, M>>>;
}
