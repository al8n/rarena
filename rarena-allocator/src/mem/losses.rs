//! What a process has lost to blocks that outlived their arena.

#[cfg(target_has_atomic = "ptr")]
use core::sync::atomic::{AtomicUsize, Ordering};

#[cfg(target_has_atomic = "ptr")]
static REGIONS: AtomicUsize = AtomicUsize::new(0);
#[cfg(target_has_atomic = "ptr")]
static BYTES: AtomicUsize = AtomicUsize::new(0);
#[cfg(target_has_atomic = "ptr")]
static LATE_FREES: AtomicUsize = AtomicUsize::new(0);

/// What the arenas of this process have lost. [`losses`] returns it.
#[cfg(target_has_atomic = "ptr")]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, vitrina::View)]
#[view(get(by = copy, const, attrs(inline)), view = none)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Losses {
  /// Regions of arenas that were dropped, or whose thread ended, while a block was live. They are
  /// never given back, so that the block stays valid.
  regions: usize,
  /// The capacity of these regions in bytes.
  bytes: usize,
  /// Frees through a handle that had no arena, because it was not initialized yet or its thread was
  /// ending. They did nothing.
  late_frees: usize,
}

/// Returns what this process has lost to blocks that were freed too late or never.
///
/// The numbers never fall. A program that frees every block before it drops the arena sees zeros.
/// `try_destroy` tells of a live block before its region is lost.
#[cfg(target_has_atomic = "ptr")]
pub fn losses() -> Losses {
  Losses {
    regions: REGIONS.load(Ordering::Relaxed),
    bytes: BYTES.load(Ordering::Relaxed),
    late_frees: LATE_FREES.load(Ordering::Relaxed),
  }
}

/// Counts a region that will never be given back.
#[cold]
#[inline]
pub(super) fn record_region(bytes: usize) {
  #[cfg(target_has_atomic = "ptr")]
  {
    REGIONS.fetch_add(1, Ordering::Relaxed);
    BYTES.fetch_add(bytes, Ordering::Relaxed);
  }
  #[cfg(not(target_has_atomic = "ptr"))]
  let _ = bytes;
}

/// Counts a free through a handle without an arena.
#[cold]
#[inline]
pub(super) fn record_late_free() {
  #[cfg(target_has_atomic = "ptr")]
  LATE_FREES.fetch_add(1, Ordering::Relaxed);
}
