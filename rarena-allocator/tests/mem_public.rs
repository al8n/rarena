#![cfg(all(
  feature = "mem",
  any(feature = "std", feature = "alloc"),
  target_has_atomic = "64",
  target_has_atomic = "ptr"
))]

//! Names every public item of `mem` once. None of them can go, or change its kind, without a change
//! here.

use core::alloc::Allocator;
use std::{rc::Rc, sync::Arc};

// Configurations.
use rarena_allocator::mem::{
  CompactTlsf, Config, DEFAULT_SIZE_CLASSES, DetailedMetrics, Engines, Epoch, FullTlsf, HasEpoch,
  HasSlab, HasTlsf, Hybrid, Metrics, NoMetrics, OnExhausted, Slab, SlabEpoch, SlabTlsf,
  SlotTracker, Tlsf, TlsfEpoch, TlsfProfile, assert_config,
};

// The arenas, and the ways to them.
use rarena_allocator::mem::{
  ArenaHandle, Behind, EpochAccess, EpochView, LocalArena, LocalEpochArena, LocalHybridArena,
  LocalSlabArena, LocalSlabEpochArena, LocalSlabTlsfArena, LocalTlsfArena, LocalTlsfEpochArena,
  SyncArena, SyncEpochArena, SyncHybridArena, SyncSlabArena, SyncSlabEpochArena, SyncSlabTlsfArena,
  SyncTlsfArena, SyncTlsfEpochArena,
};

// Options.
use rarena_allocator::mem::{
  BackingKind, EpochOptions, HugePageFallback, HugePagePolicy, MemoryOptions, Options, PreFault,
  PurgeMode, SlabOptions, SyncOptions, TlsfOptions,
};

// Reports and errors.
use rarena_allocator::mem::{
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
  const SLOT_TRACKER: SlotTracker = SlotTracker::Bitmap;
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
  allocator::<SyncArena<'static, Everything>>();
  allocator::<LocalSlabArena<'static>>();
  allocator::<LocalTlsfArena<'static>>();
  allocator::<LocalSlabTlsfArena<'static>>();
  allocator::<Rc<LocalHybridArena<'static>>>();
  access::<LocalEpochArena<'static>>();
  access::<&LocalTlsfEpochArena<'static>>();
  allocator::<EpochView<Rc<LocalSlabEpochArena<'static>>>>();
  threads::<SyncSlabArena<'static>>();
  threads::<SyncTlsfArena<'static>>();
  threads::<SyncSlabTlsfArena<'static>>();
  threads::<Arc<SyncTlsfEpochArena<'static>>>();
  threads::<EpochView<Arc<SyncHybridArena<'static>>>>();
  access::<Arc<SyncEpochArena<'static>>>();
  allocator::<EpochView<&SyncSlabEpochArena<'static>>>();

  copy::<Options>();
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
  error::<Busy<SyncHybridArena<'static>>>();
}
