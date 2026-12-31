//! The errors of the arenas in memory.

use core::fmt;

/// An option that stands in the way of an arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BadOption(&'static str);

impl BadOption {
  pub(crate) const fn new(name: &'static str) -> Self {
    Self(name)
  }

  /// The way to the option from [`ArenaOptions`](super::ArenaOptions), for example `"tlsf.span_size"`.
  #[inline]
  pub const fn name(self) -> &'static str {
    self.0
  }
}

impl fmt::Display for BadOption {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.0)
  }
}

/// Why the operating system has refused something.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OsError(Option<i32>);

impl OsError {
  /// There was no system call, or it gave no reason.
  #[cfg(any(feature = "std", feature = "alloc"))]
  pub(crate) const UNKNOWN: Self = Self(None);

  #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
  pub(crate) const fn from_raw(code: i32) -> Self {
    Self(Some(code))
  }

  /// The number of the error: `errno`, or on Windows what `GetLastError` returned.
  ///
  /// The global allocator gives no number, so there is none for memory that comes from it.
  #[inline]
  pub const fn raw(self) -> Option<i32> {
    self.0
  }
}

impl fmt::Display for OsError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self.0 {
      Some(code) => write!(f, "OS error {code}"),
      None => f.write_str("no reason given"),
    }
  }
}

/// Why an arena could not be made.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum InitError {
  /// No arena can work with this value of the option.
  InvalidOption(BadOption),
  /// What the option asks for does not exist on this target, or for memory of this kind.
  UnsupportedOption(BadOption),
  /// The capacity does not hold what the arena needs for itself and the first block of every engine.
  /// `footprint` says how it is divided.
  CapacityTooSmall,
  /// The capacity is more than 2²⁸ − 1 granules, so it needs larger ones.
  ExceedsMaxGranules,
  /// The capacity, or a span, is longer than the largest block of the TLSF profile.
  ExceedsProfileLimit,
  /// There is no memory for the arena.
  AllocationFailed(OsError),
  /// The system has no explicit huge pages of this size, or none that are free at the moment, and the
  /// options want no other ones.
  HugePagesUnavailable(OsError),
  /// The memory could not be locked in RAM. Most often, the limit for locked memory is lower.
  MlockFailed(OsError),
  /// The handle has an arena already.
  AlreadyInitialized,
  /// The thread is ending, and nothing would drop the arena any more.
  ThreadTeardown,
}

impl fmt::Display for InitError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::InvalidOption(option) => write!(f, "invalid value for the option `{option}`"),
      Self::UnsupportedOption(option) => {
        write!(f, "the option `{option}` is not supported here")
      }
      Self::CapacityTooSmall => f.write_str("the capacity is too small for the arena's engines"),
      Self::ExceedsMaxGranules => f.write_str("the capacity has too many granules"),
      Self::ExceedsProfileLimit => {
        f.write_str("the capacity or a span exceeds the limit of the TLSF profile")
      }
      Self::AllocationFailed(err) => write!(f, "no memory for the arena ({err})"),
      Self::HugePagesUnavailable(err) => write!(f, "no huge pages for the arena ({err})"),
      Self::MlockFailed(err) => write!(f, "cannot lock the arena in RAM ({err})"),
      Self::AlreadyInitialized => f.write_str("the handle has an arena already"),
      Self::ThreadTeardown => f.write_str("the thread is ending"),
    }
  }
}

impl core::error::Error for InitError {}

/// Some blocks are still live, so nothing has happened.
///
/// If the arena was to be destroyed, it is in here.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Busy<A = ()> {
  live_allocs: usize,
  arena: A,
}

impl<A> Busy<A> {
  pub(crate) const fn new(live_allocs: usize, arena: A) -> Self {
    Self { live_allocs, arena }
  }

  /// How many blocks are live. It is never 0.
  #[inline]
  pub const fn live_allocs(&self) -> usize {
    self.live_allocs
  }

  /// Gives the arena back.
  #[inline]
  pub fn into_arena(self) -> A {
    self.arena
  }
}

impl<A> fmt::Debug for Busy<A> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("Busy")
      .field("live_allocs", &self.live_allocs)
      .finish_non_exhaustive()
  }
}

impl<A> fmt::Display for Busy<A> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "{} blocks of the arena are still live", self.live_allocs)
  }
}

impl<A> core::error::Error for Busy<A> {}

/// Why the arena of a thread-local handle could not be destroyed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum DestroyError {
  /// The handle has no arena on this thread.
  NoArena,
  /// Somebody is using the arena further up on the stack: a closure in `with`, or the global allocator
  /// that the arena has asked.
  InUse,
  /// Some of its blocks are live.
  Busy(Busy),
}

impl fmt::Display for DestroyError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::NoArena => f.write_str("the handle has no arena on this thread"),
      Self::InUse => f.write_str("the arena is in use further up on the stack"),
      Self::Busy(busy) => busy.fmt(f),
    }
  }
}

impl core::error::Error for DestroyError {}
