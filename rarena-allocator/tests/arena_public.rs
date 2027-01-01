#![cfg(all(
  feature = "arena",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! Names every public item of `arena` and the crate root once. None of them can go, or change its kind, without a change
//! here.

use core::alloc::Allocator;
use std::{rc::Rc, sync::Arc};

// Configurations.
use rarena_allocator::arena::{
  CompactTlsf, Config, DEFAULT_SIZE_CLASSES, DetailedMetrics, Engines, Epoch, FullTlsf, HasEpoch,
  HasSlab, HasTlsf, Hybrid, Metrics, NoMetrics, OnExhausted, Slab, SlabEpoch, SlabTlsf, Tlsf,
  TlsfEpoch, TlsfProfile, assert_config,
};

// The arenas, and the ways to them.
use rarena_allocator::arena::{
  Arena, ArenaHandle, Behind, EpochAccess, EpochArena, EpochView, HybridArena, LocalArena,
  LocalEpochArena, LocalHybridArena, LocalSlabArena, LocalSlabEpochArena, LocalSlabTlsfArena,
  LocalTlsfArena, LocalTlsfEpochArena, SlabArena, SlabEpochArena, SlabTlsfArena, TlsfArena,
  TlsfEpochArena,
};

// ArenaOptions.
use rarena_allocator::arena::{
  ArenaOptions, BackingKind, EpochOptions, HugePageFallback, HugePagePolicy, MemoryOptions,
  PreFault, PurgeMode, SlabOptions, SyncOptions, TlsfOptions,
};

// Reports and errors.
use rarena_allocator::arena::{
  ArenaStats, BadOption, Busy, DestroyError, DiagnosticsSnapshot, EpochStats, Footprint, InitError,
  Losses, MetricsSnapshot, OsError, PoolStats, PurgeReport, SlabStats, SyncStats, TlsfStats,
  losses,
};

struct Everything;

impl Config for Everything {
  type Engines = Hybrid<CompactTlsf>;
  type Metrics = DetailedMetrics;
  const ON_EXHAUSTED: OnExhausted = OnExhausted::FallbackGlobal;
  const GRANULE_SHIFT: u32 = 16;
  const SIZE_CLASSES: &'static [usize] = DEFAULT_SIZE_CLASSES;
  const EPOCH_TAIL_REUSE: bool = true;
  const EPOCH_AUTO_RESET: bool = true;
}

const _: () = assert_config::<Everything>();

fn config<C: Config>() {}
fn engines<E: Engines>() {}
fn slab<E: HasSlab>() {}
fn tlsf<E: HasTlsf>() {}
fn epoch<E: HasEpoch>() {}
fn metrics<M: Metrics>() {}
fn profile<P: TlsfProfile>() {}
fn copy<T: Copy + core::fmt::Debug + PartialEq>() {}
fn error<E: core::error::Error + Send + Sync + 'static>() {}
fn allocator<A: Allocator>() {}
fn access<A: EpochAccess + Allocator>() {}
fn threads<T: Send + Sync>() {}

#[allow(dead_code)]
fn handle<H: ArenaHandle>(handle: H) -> Behind<H> {
  Behind::new(handle)
}

#[test]
fn every_public_name_is_here() {
  config::<Slab>();
  config::<Tlsf>();
  config::<Epoch>();
  config::<SlabTlsf<FullTlsf>>();
  config::<TlsfEpoch<CompactTlsf>>();
  config::<SlabEpoch>();
  config::<Hybrid>();
  engines::<Hybrid<CompactTlsf>>();
  slab::<SlabEpoch>();
  tlsf::<SlabTlsf>();
  epoch::<TlsfEpoch>();
  metrics::<NoMetrics>();
  metrics::<DetailedMetrics>();
  profile::<FullTlsf>();
  profile::<CompactTlsf>();

  allocator::<LocalArena<'static, Everything>>();
  allocator::<Arena<'static, Everything>>();
  allocator::<LocalSlabArena<'static>>();
  allocator::<LocalTlsfArena<'static>>();
  allocator::<LocalSlabTlsfArena<'static>>();
  allocator::<Rc<LocalHybridArena<'static>>>();
  access::<LocalEpochArena<'static>>();
  access::<&LocalTlsfEpochArena<'static>>();
  allocator::<EpochView<Rc<LocalSlabEpochArena<'static>>>>();
  threads::<SlabArena<'static>>();
  threads::<TlsfArena<'static>>();
  threads::<SlabTlsfArena<'static>>();
  threads::<Arc<TlsfEpochArena<'static>>>();
  threads::<EpochView<Arc<HybridArena<'static>>>>();
  access::<Arc<EpochArena<'static>>>();
  allocator::<EpochView<&SlabEpochArena<'static>>>();

  copy::<ArenaOptions>();
  copy::<MemoryOptions>();
  copy::<EpochOptions>();
  copy::<TlsfOptions>();
  copy::<SlabOptions>();
  copy::<SyncOptions>();
  copy::<BackingKind>();
  copy::<PreFault>();
  copy::<HugePagePolicy>();
  copy::<HugePageFallback>();
  copy::<PurgeMode>();

  copy::<ArenaStats>();
  copy::<PoolStats>();
  copy::<SlabStats>();
  copy::<TlsfStats>();
  copy::<EpochStats>();
  copy::<SyncStats>();
  copy::<MetricsSnapshot>();
  copy::<DiagnosticsSnapshot>();
  copy::<PurgeReport>();
  copy::<Footprint>();
  copy::<Losses>();
  assert_eq!(losses(), losses());

  copy::<BadOption>();
  copy::<OsError>();
  error::<InitError>();
  error::<DestroyError>();
  error::<Busy>();
  error::<Busy<HybridArena<'static>>>();
}

#[test]
fn root_reexports_are_present() {
  allocator::<rarena_allocator::LocalArena<'static, Everything>>();
  allocator::<rarena_allocator::Arena<'static, Everything>>();
  allocator::<rarena_allocator::LocalSlabArena<'static>>();
  allocator::<rarena_allocator::LocalTlsfArena<'static>>();
  allocator::<rarena_allocator::LocalEpochArena<'static>>();
  allocator::<rarena_allocator::LocalSlabTlsfArena<'static>>();
  allocator::<rarena_allocator::LocalTlsfEpochArena<'static>>();
  allocator::<rarena_allocator::LocalSlabEpochArena<'static>>();
  allocator::<rarena_allocator::LocalHybridArena<'static>>();
  threads::<rarena_allocator::SlabArena<'static>>();
  threads::<rarena_allocator::TlsfArena<'static>>();
  threads::<rarena_allocator::EpochArena<'static>>();
  threads::<rarena_allocator::SlabTlsfArena<'static>>();
  threads::<rarena_allocator::TlsfEpochArena<'static>>();
  threads::<rarena_allocator::SlabEpochArena<'static>>();
  threads::<rarena_allocator::HybridArena<'static>>();
  copy::<rarena_allocator::ArenaOptions>();
  copy::<rarena_allocator::HugePagePolicy>();
  copy::<rarena_allocator::HugePageFallback>();
  copy::<rarena_allocator::PreFault>();

  #[cfg(feature = "segment")]
  {
    threads::<rarena_allocator::Segment<'static>>();
    let _: Option<rarena_allocator::LocalSegment<'static>> = None;
    let _: rarena_allocator::SegmentOptions = rarena_allocator::SegmentOptions::new();
  }
}
