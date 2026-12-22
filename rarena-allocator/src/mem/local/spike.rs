//! SPIKE, never merged. One composite over engines that may be absent, a config trait, one epoch
//! view, and handles without a control interface of their own.
//!
//! The engines keep their constant parameters here. Only the shape is under test.
#![allow(missing_docs, private_interfaces, private_bounds)]
#![allow(clippy::missing_safety_doc, clippy::undocumented_unsafe_blocks)]

use core::{cell::Cell, ops::Range};
use std::{sync::Arc, thread::LocalKey};

use super::{super::options::DetailedMetrics, *};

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
  type Local<'a, C: Config>: LocalArenaBackend + Borrowed<'a>;
}

#[diagnostic::on_unimplemented(
  message = "`{Self}` has no slab engine",
  label = "this needs `Slab`, `SlabTlsf`, `SlabEpoch` or `Hybrid`"
)]
pub trait HasSlab: Engines {}
#[diagnostic::on_unimplemented(
  message = "`{Self}` has no epoch engine",
  label = "this needs `Epoch`, `TlsfEpoch`, `SlabEpoch` or `Hybrid`"
)]
pub trait HasEpoch: Engines {}

macro_rules! engine_sets {
  ($($(#[$doc:meta])* $name:ident [$slab:ty, $tlsf:ty, $epoch:ty] $local:ident $($has:ident)*;)*) => {$(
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
    $(impl $has for $name {})*
  )*};
}

engine_sets! {
  /// Small objects of fixed classes.
  Slab [SlabPart<C>, Absent, Absent] Composite HasSlab;
  /// Any size, coalescing.
  Tlsf [Absent, SpansPart, Absent] WholeTlsf;
  /// Bump allocation in chunks.
  Epoch [Absent, Absent, EpochPart] Composite HasEpoch;
  SlabTlsf [SlabPart<C>, SpansPart, Absent] Composite HasSlab;
  TlsfEpoch [Absent, SpansPart, EpochPart] Composite HasEpoch;
  SlabEpoch [SlabPart<C>, Absent, EpochPart] Composite HasSlab HasEpoch;
  /// All three.
  Hybrid [SlabPart<C>, SpansPart, EpochPart] Composite HasSlab HasEpoch;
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
  fn advance_epoch(&mut self, _pool: &mut Pool) {}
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
  fn advance_epoch(&mut self, pool: &mut Pool) {
    self.0.advance_epoch(pool);
  }
}

// ------------------------------------------------------------------ the composite

type SlabOf<C> = <<C as Config>::Engines as Engines>::Slab<C>;
type TlsfOf<C> = <<C as Config>::Engines as Engines>::Tlsf<C>;
type EpochOf<C> = <<C as Config>::Engines as Engines>::Epoch<C>;
type LocalOf<'a, C> = <<C as Config>::Engines as Engines>::Local<'a, C>;

#[doc(hidden)]
pub trait Borrowed<'a>: Backend {
  fn advance_epoch(&mut self);
  fn try_borrowed(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError>;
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

impl<'a, C: Config> Borrowed<'a> for Composite<'a, C> {
  fn advance_epoch(&mut self) {
    self.epoch.advance_epoch(&mut self.pool);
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
    false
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
pub struct WholeTlsf<'a, C: Config>(
  LocalTlsfInner<'a, DefaultTlsfProfile, ReturnError, C::Metrics>,
);

impl<C: Config> sealed::Sealed for WholeTlsf<'_, C> {}
impl<C: Config> LocalArenaBackend for WholeTlsf<'_, C> {}
impl<'a, C: Config> Borrowed<'a> for WholeTlsf<'a, C> {
  fn advance_epoch(&mut self) {}
  fn try_borrowed(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    let region = Region::try_from_slice(buf, DefaultTlsfProfile::MIN_ALIGN)?;
    Ok(Self(LocalTlsfInner::build(region, opts)?))
  }
}
impl<C: Config> Backend for WholeTlsf<'_, C> {
  type Tracker = <C::Metrics as MetricsPolicy>::Storage;
  const FALLBACK_GLOBAL: bool = false;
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
    })
  }
}

impl<'a, C: Config> LocalArena<'a, C> {
  /// Uses `buf` as its region.
  pub fn try_from_slice(buf: &'a mut [MaybeUninit<u8>], opts: Options) -> Result<Self, InitError> {
    const { assert_config::<C>() };
    Ok(Self {
      cell: LocalCell::new(LocalOf::<'a, C>::try_borrowed(buf, opts)?),
    })
  }

  /// The addresses of the region.
  pub fn bounds(&self) -> Range<usize> {
    self.cell.region_root_addr..self.cell.region_root_addr + self.cell.region_usable_len
  }

  /// Whether `ptr` points into the region.
  #[inline]
  pub fn contains(&self, ptr: NonNull<u8>) -> bool {
    ptr.addr().get().wrapping_sub(self.cell.region_root_addr) < self.cell.region_usable_len
  }

  pub fn stats(&self) -> ArenaStats {
    self
      .with_access(None, |access| access.stats())
      .unwrap_or_default()
  }

  pub fn purge(&self, mode: PurgeMode) -> PurgeReport {
    self
      .with_access(None, |access| access.backend().purge(mode))
      .unwrap_or_default()
  }
}

impl<C: Config> LocalArena<'_, C>
where
  C::Engines: HasEpoch,
{
  /// Closes the current epoch. Its live allocations remain valid.
  pub fn advance_epoch(&self) {
    let _ = self.with_access(None, |access| access.backend().advance_epoch());
  }

  /// The epoch view of this arena.
  #[inline]
  pub fn epoch(&self) -> EpochView<&Self> {
    EpochView(self)
  }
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

// ------------------------------------------------------------------ thread-local handles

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

impl<C: Config> Drop for ThreadSlot<C> {
  fn drop(&mut self) {
    if let Some(arena) = self.arena.take() {
      drop(unsafe { std::boxed::Box::from_raw(arena.as_ptr()) });
    }
  }
}

/// A zero-sized handle to an arena of the calling thread. `thread_arena!` implements it.
///
/// # Safety
/// `slot` returns the one key of this type.
pub unsafe trait ThreadArena: Copy + 'static {
  type Config: Config;
  #[doc(hidden)]
  fn slot() -> &'static LocalKey<ThreadSlot<Self::Config>>;

  /// Builds this thread's arena.
  fn init(self, opts: Options) -> Result<(), InitError> {
    let arena = LocalArena::try_new(opts)?;
    Self::slot()
      .try_with(|slot| {
        let boxed = std::boxed::Box::new(arena);
        slot
          .arena
          .set(NonNull::new(std::boxed::Box::into_raw(boxed)));
      })
      .map_err(|_| InitError::ThreadTeardown)
  }

  /// Gives `f` this thread's arena.
  fn with<R>(self, f: impl FnOnce(&LocalArena<'static, Self::Config>) -> R) -> Option<R> {
    Self::slot()
      .try_with(|slot| slot.arena.get().map(|arena| f(unsafe { arena.as_ref() })))
      .ok()
      .flatten()
  }

  /// The epoch view of this handle.
  fn epoch(self) -> EpochView<InThread<Self>>
  where
    <Self::Config as Config>::Engines: HasEpoch,
  {
    EpochView(InThread(PhantomData))
  }
}

/// The arena that the handle `H` finds in the calling thread.
pub struct InThread<H>(PhantomData<(H, *mut ())>);
impl<H> Clone for InThread<H> {
  #[inline]
  fn clone(&self) -> Self {
    *self
  }
}
impl<H> Copy for InThread<H> {}

impl<H: ThreadArena> InThread<H> {
  pub const NEW: Self = Self(PhantomData);
  #[inline(always)]
  fn reach<R>(
    &self,
    f: impl FnOnce(&LocalArena<'static, H::Config>) -> Result<R, AllocError>,
  ) -> Result<R, AllocError> {
    H::slot()
      .try_with(|slot| match slot.arena.get() {
        Some(arena) => f(unsafe { arena.as_ref() }),
        None => Err(AllocError),
      })
      .unwrap_or(Err(AllocError))
  }
}

unsafe impl<H: ThreadArena> Allocator for InThread<H> {
  #[inline]
  fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    self.reach(|arena| arena.allocate(layout))
  }
  #[inline]
  unsafe fn deallocate(&self, ptr: NonNull<u8>, old: Layout) {
    let _ = self.reach(|arena| {
      unsafe { arena.deallocate(ptr, old) };
      Ok(())
    });
  }
}

impl<H: ThreadArena> sealed::Sealed for InThread<H> {}
impl<H: ThreadArena> EpochAccess for InThread<H>
where
  <H::Config as Config>::Engines: HasEpoch,
{
  #[inline]
  fn allocate_epoch(&self, layout: Layout, zeroed: bool) -> Result<NonNull<[u8]>, AllocError> {
    self.reach(|arena| arena.allocate_epoch(layout, zeroed))
  }
  #[inline]
  unsafe fn deallocate_epoch(&self, ptr: NonNull<u8>, old: Layout) {
    let _ = self.reach(|arena| {
      unsafe { arena.deallocate_epoch(ptr, old) };
      Ok(())
    });
  }
  #[inline]
  unsafe fn resize_epoch(
    &self,
    ptr: NonNull<u8>,
    old: Layout,
    new: Layout,
    kind: Resize,
  ) -> Result<NonNull<[u8]>, AllocError> {
    self.reach(|arena| unsafe { arena.resize_epoch(ptr, old, new, kind) })
  }
}

#[doc(hidden)]
pub use std::thread_local as __thread_local;

/// Defines a zero-sized handle to an arena of the calling thread.
#[macro_export]
macro_rules! spike_thread_arena {
  ($(#[doc = $doc:expr])* $vis:vis struct $name:ident: $config:ty;) => {
    $(#[doc = $doc])*
    #[derive(Clone, Copy)]
    $vis struct $name {
      _thread: ::core::marker::PhantomData<*mut ()>,
    }
    #[allow(non_upper_case_globals, dead_code)]
    $vis const $name: $name = $name { _thread: ::core::marker::PhantomData };
    // SAFETY: the key below belongs to this type alone.
    unsafe impl $crate::mem::spike::ThreadArena for $name {
      type Config = $config;
      #[inline]
      fn slot() -> &'static ::std::thread::LocalKey<$crate::mem::spike::ThreadSlot<$config>> {
        $crate::mem::spike::__thread_local! {
          static SLOT: $crate::mem::spike::ThreadSlot<$config> =
            const { $crate::mem::spike::ThreadSlot::new() };
        }
        &SLOT
      }
    }
    // SAFETY: forwards to the arena of this thread. The handle cannot leave the thread.
    unsafe impl ::core::alloc::Allocator for $name {
      #[inline]
      fn allocate(
        &self,
        layout: ::core::alloc::Layout,
      ) -> ::core::result::Result<::core::ptr::NonNull<[u8]>, ::core::alloc::AllocError> {
        ::core::alloc::Allocator::allocate(&$crate::mem::spike::InThread::<Self>::NEW, layout)
      }
      #[inline]
      unsafe fn deallocate(&self, ptr: ::core::ptr::NonNull<u8>, layout: ::core::alloc::Layout) {
        // SAFETY: forwarded unchanged.
        unsafe {
          ::core::alloc::Allocator::deallocate(
            &$crate::mem::spike::InThread::<Self>::NEW,
            ptr,
            layout,
          )
        }
      }
    }
  };
}
pub use crate::spike_thread_arena as thread_arena;

/// A configuration for the bench: the hybrid with detailed metrics.
#[derive(Debug, Clone, Copy)]
pub struct HybridDetailed;
impl Config for HybridDetailed {
  type Engines = Hybrid;
  type Metrics = DetailedMetrics;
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
}
