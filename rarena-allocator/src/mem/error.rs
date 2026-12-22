//! Error types for the `mem` virtual-memory and local/TLS arena allocator surface.

use core::fmt;

/// Error returned when validating options or initializing a `mem` arena or TLS slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum InitError {
  /// One or more option invariants were violated.
  InvalidOptions,
  /// The requested backing or option is not supported on this target or backing kind.
  UnsupportedOption,
  /// Explicit huge pages / large pages were requested without fallback and are unavailable.
  HugePageUnsupported,
  /// The usable region cannot hold the metadata prefix and minimum engine capacity.
  CapacityTooSmall,
  /// The usable region exceeds the 28-bit granule index limit (`MAX_GRANULES`).
  ExceedsMaxGranules,
  /// A span or capacity exceeds the configured profile's maximum block size.
  ExceedsProfileLimit,
  /// Backing memory reservation or allocation failed.
  AllocationFailed,
  /// Locking the backing memory in RAM (`mlock` / `VirtualLock`) failed.
  MlockFailed,
  /// The thread-local arena slot is already initialized.
  AlreadyInitialized,
  /// Another operation is currently in flight on the target thread-local slot.
  InFlight,
  /// The thread is tearing down and its thread-local arena slot is permanently terminated.
  ThreadTeardown,
}

impl fmt::Display for InitError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::InvalidOptions => f.write_str("invalid arena options"),
      Self::UnsupportedOption => f.write_str("unsupported arena option for target or backing"),
      Self::HugePageUnsupported => f.write_str("requested explicit huge pages are unsupported"),
      Self::CapacityTooSmall => {
        f.write_str("backing capacity is too small for arena metadata and minimum data")
      }
      Self::ExceedsMaxGranules => f.write_str("backing capacity exceeds the 28-bit granule limit"),
      Self::ExceedsProfileLimit => f.write_str("span size exceeds the configured profile limit"),
      Self::AllocationFailed => f.write_str("backing memory reservation or allocation failed"),
      Self::MlockFailed => f.write_str("locking backing memory in RAM failed"),
      Self::AlreadyInitialized => f.write_str("thread-local arena slot is already initialized"),
      Self::InFlight => f.write_str("another operation is currently in flight on this arena"),
      Self::ThreadTeardown => {
        f.write_str("thread-local arena slot is terminated during thread teardown")
      }
    }
  }
}

impl core::error::Error for InitError {}

/// Error returned by local arena control-plane operations (`stats`, `purge`, `reset_idle`, etc.).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum ControlError {
  /// Another allocator or maintenance operation is currently in flight on this arena.
  InFlight,
}

impl fmt::Display for ControlError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::InFlight => f.write_str("arena operation is currently in flight"),
    }
  }
}

impl core::error::Error for ControlError {}

/// Error returned by local `try_reset_all()`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum ResetError {
  /// Another allocator or maintenance operation is currently in flight on this arena.
  InFlight,
  /// One or more epoch allocations are still live.
  Busy {
    /// Number of currently live epoch allocations blocking full reset.
    live_allocs: usize,
  },
}

impl fmt::Display for ResetError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::InFlight => f.write_str("arena operation is currently in flight"),
      Self::Busy { live_allocs } => {
        write!(
          f,
          "cannot reset arena while {live_allocs} epoch allocation(s) remain live"
        )
      }
    }
  }
}

impl core::error::Error for ResetError {}

/// Error returned by thread-local arena control-plane operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum TlsControlError {
  /// The thread-local arena slot has not been initialized (or has been destroyed).
  NotInitialized,
  /// Another allocator, initialization, or teardown operation is currently in flight.
  InFlight,
  /// The thread is tearing down and its thread-local arena slot is permanently terminated.
  ThreadTeardown,
}

impl fmt::Display for TlsControlError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::NotInitialized => f.write_str("thread-local arena slot is not initialized"),
      Self::InFlight => f.write_str("thread-local arena operation is currently in flight"),
      Self::ThreadTeardown => {
        f.write_str("thread-local arena slot is terminated during thread teardown")
      }
    }
  }
}

impl core::error::Error for TlsControlError {}

/// Error returned by thread-local `try_reset_all()`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum TlsResetError {
  /// The thread-local arena slot has not been initialized (or has been destroyed).
  NotInitialized,
  /// Another allocator, initialization, or teardown operation is currently in flight.
  InFlight,
  /// The thread is tearing down and its thread-local arena slot is permanently terminated.
  ThreadTeardown,
  /// One or more epoch allocations are still live.
  Busy {
    /// Number of currently live epoch allocations blocking full reset.
    live_allocs: usize,
  },
}

impl fmt::Display for TlsResetError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::NotInitialized => f.write_str("thread-local arena slot is not initialized"),
      Self::InFlight => f.write_str("thread-local arena operation is currently in flight"),
      Self::ThreadTeardown => {
        f.write_str("thread-local arena slot is terminated during thread teardown")
      }
      Self::Busy { live_allocs } => {
        write!(
          f,
          "cannot reset thread-local arena while {live_allocs} epoch allocation(s) remain live"
        )
      }
    }
  }
}

impl core::error::Error for TlsResetError {}

/// Error returned by explicit `try_destroy()` operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum DestroyError {
  /// The thread-local arena slot has not been initialized (or has already been destroyed).
  NotInitialized,
  /// Another allocator, initialization, or teardown operation is currently in flight.
  InFlight,
  /// The thread is tearing down and its thread-local arena slot is permanently terminated.
  ThreadTeardown,
  /// Live or retained allocations prevent destroying the arena backing safely.
  Busy {
    /// Number of currently live (plus retained) allocations blocking destruction.
    live_allocs: usize,
  },
  /// Other shared handles still reference the same concurrent arena (`strong_count >= 2`).
  SharedHandles {
    /// Number of live strong handle references to the shared arena.
    strong_count: usize,
  },
}

impl fmt::Display for DestroyError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::NotInitialized => f.write_str("thread-local arena slot is not initialized"),
      Self::InFlight => f.write_str("thread-local arena operation is currently in flight"),
      Self::ThreadTeardown => {
        f.write_str("thread-local arena slot is terminated during thread teardown")
      }
      Self::Busy { live_allocs } => {
        write!(
          f,
          "cannot destroy arena while {live_allocs} allocation(s) remain live or retained"
        )
      }
      Self::SharedHandles { strong_count } => {
        write!(
          f,
          "cannot destroy shared arena while {strong_count} handle reference(s) remain live"
        )
      }
    }
  }
}

impl core::error::Error for DestroyError {}
