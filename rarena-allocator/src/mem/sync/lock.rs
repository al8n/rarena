//! Zero-allocation blocking and spin mutex primitives for concurrent sharded arenas.
//!
//! Avoids `std::sync::Mutex` in production so locking never performs hidden heap allocations,
//! carries no poison state, and exposes zero panic paths under `panic = "unwind"`.
//!
//! Whatever runs under a lock is generic or `#[inline]`, cold paths included. An arena is compiled in
//! the crate that names its type, and there a call to a function that this crate has compiled counts
//! as one that may unwind. The caller then keeps a landing pad that unlocks, and the callers of that
//! caller cannot be proven free of panics.

use core::ops::{Deref, DerefMut};

/// 128-byte cache-line padding wrapper isolating contended atomics and locks against false
/// sharing across both 64-byte x86_64 and 128-byte ARM64 spatial prefetch pairs.
#[repr(C, align(128))]
pub(crate) struct CachePad128<T>(pub(crate) T);

impl<T> CachePad128<T> {
  #[inline]
  pub(crate) fn new(value: T) -> Self {
    Self(value)
  }
}

#[cfg(all(loom, test))]
mod imp {
  use super::*;

  pub struct SyncLock<T> {
    inner: loom::sync::Mutex<T>,
  }

  pub struct SyncLockGuard<'a, T> {
    guard: loom::sync::MutexGuard<'a, T>,
  }

  impl<T> SyncLock<T> {
    #[inline]
    pub(crate) fn new(data: T) -> Self {
      Self {
        inner: loom::sync::Mutex::new(data),
      }
    }

    #[inline]
    pub(crate) fn lock(&self) -> SyncLockGuard<'_, T> {
      let guard = match self.inner.lock() {
        Ok(g) => g,
        Err(poisoned) => poisoned.into_inner(),
      };
      SyncLockGuard { guard }
    }

    #[inline]
    pub(crate) fn get_mut(&mut self) -> &mut T {
      match self.inner.get_mut() {
        Ok(v) => v,
        Err(poisoned) => poisoned.into_inner(),
      }
    }
  }

  impl<T> Deref for SyncLockGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
      &self.guard
    }
  }

  impl<T> DerefMut for SyncLockGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
      &mut self.guard
    }
  }
}

#[cfg(not(all(loom, test)))]
mod imp {
  use super::*;
  use core::cell::UnsafeCell;

  #[cfg(all(
    not(miri),
    feature = "std",
    not(target_family = "wasm"),
    any(target_os = "linux", target_os = "android")
  ))]
  mod raw {
    use core::sync::atomic::{AtomicU32, Ordering};

    const UNLOCKED: u32 = 0;
    const LOCKED: u32 = 1;
    const CONTENDED: u32 = 2;
    const SPIN_LIMIT: u32 = 64;

    pub(super) struct RawLock {
      state: AtomicU32,
    }

    impl RawLock {
      #[inline]
      pub(super) const fn new() -> Self {
        Self {
          state: AtomicU32::new(UNLOCKED),
        }
      }

      #[inline]
      fn spin(&self) -> u32 {
        let mut s = self.state.load(Ordering::Relaxed);
        let mut iters = 0u32;
        while s == LOCKED && iters < SPIN_LIMIT {
          core::hint::spin_loop();
          s = self.state.load(Ordering::Relaxed);
          iters += 1;
        }
        s
      }

      #[inline]
      pub(super) fn lock(&self) {
        if self
          .state
          .compare_exchange(UNLOCKED, LOCKED, Ordering::Acquire, Ordering::Relaxed)
          .is_ok()
        {
          return;
        }
        self.lock_contended();
      }

      #[cold]
      #[inline]
      fn lock_contended(&self) {
        let mut state = self.spin();
        if state == UNLOCKED {
          match self
            .state
            .compare_exchange(UNLOCKED, LOCKED, Ordering::Acquire, Ordering::Relaxed)
          {
            Ok(_) => return,
            Err(s) => state = s,
          }
        }
        loop {
          // Transitioning through CONTENDED rather than LOCKED ensures a waking thread cannot
          // lose wakeups for other waiters sleeping on this futex word.
          if state != CONTENDED && self.state.swap(CONTENDED, Ordering::Acquire) == UNLOCKED {
            return;
          }
          let _ = rustix::thread::futex::wait(
            &self.state,
            rustix::thread::futex::Flags::PRIVATE,
            CONTENDED,
            None,
          );
          state = self.spin();
        }
      }

      #[cold]
      #[inline]
      fn wake_one(&self) {
        let _ = rustix::thread::futex::wake(&self.state, rustix::thread::futex::Flags::PRIVATE, 1);
      }

      #[inline]
      pub(super) fn unlock(&self) {
        if self.state.swap(UNLOCKED, Ordering::Release) == CONTENDED {
          self.wake_one();
        }
      }
    }
  }

  #[cfg(all(not(miri), feature = "std", windows))]
  mod raw {
    use core::cell::UnsafeCell;
    use windows_sys::Win32::System::Threading::{
      AcquireSRWLockExclusive, ReleaseSRWLockExclusive, SRWLOCK, SRWLOCK_INIT,
    };

    pub(super) struct RawLock {
      srw: UnsafeCell<SRWLOCK>,
    }

    impl RawLock {
      #[inline]
      pub(super) const fn new() -> Self {
        Self {
          srw: UnsafeCell::new(SRWLOCK_INIT),
        }
      }

      #[inline]
      pub(super) fn lock(&self) {
        // SAFETY: `srw` is initialized to `SRWLOCK_INIT` and stays pinned for the lock lifetime.
        unsafe { AcquireSRWLockExclusive(self.srw.get()) };
      }

      #[inline]
      pub(super) fn unlock(&self) {
        // SAFETY: The calling thread exclusively holds this SRWLOCK.
        unsafe { ReleaseSRWLockExclusive(self.srw.get()) };
      }
    }
  }

  #[cfg(any(
    miri,
    not(feature = "std"),
    target_family = "wasm",
    all(
      feature = "std",
      not(any(target_os = "linux", target_os = "android", windows))
    )
  ))]
  mod raw {
    use core::sync::atomic::{AtomicU32, Ordering};

    const UNLOCKED: u32 = 0;
    const LOCKED: u32 = 1;
    const SPIN_LIMIT: u32 = 64;

    pub(super) struct RawLock {
      state: AtomicU32,
    }

    impl RawLock {
      #[inline]
      pub(super) const fn new() -> Self {
        Self {
          state: AtomicU32::new(UNLOCKED),
        }
      }

      #[inline]
      pub(super) fn lock(&self) {
        if self
          .state
          .compare_exchange(UNLOCKED, LOCKED, Ordering::Acquire, Ordering::Relaxed)
          .is_ok()
        {
          return;
        }
        self.lock_contended();
      }

      #[cold]
      #[inline]
      fn lock_contended(&self) {
        let mut spins = 0u32;
        loop {
          while self.state.load(Ordering::Relaxed) != UNLOCKED {
            if spins < SPIN_LIMIT {
              core::hint::spin_loop();
              spins += 1;
            } else {
              #[cfg(feature = "std")]
              std::thread::yield_now();
              #[cfg(not(feature = "std"))]
              core::hint::spin_loop();
            }
          }
          if self
            .state
            .compare_exchange_weak(UNLOCKED, LOCKED, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
          {
            return;
          }
        }
      }

      #[inline]
      pub(super) fn unlock(&self) {
        self.state.store(UNLOCKED, Ordering::Release);
      }
    }
  }

  pub struct SyncLock<T> {
    raw: raw::RawLock,
    data: UnsafeCell<T>,
  }

  // SAFETY: Exclusive lock acquisition serializes all accesses to `T`.
  unsafe impl<T: Send> Send for SyncLock<T> {}
  // SAFETY: Exclusive lock acquisition serializes all accesses to `T`.
  unsafe impl<T: Send> Sync for SyncLock<T> {}

  pub(crate) struct SyncLockGuard<'a, T> {
    lock: &'a SyncLock<T>,
  }

  impl<T> SyncLock<T> {
    #[inline]
    pub(crate) fn new(data: T) -> Self {
      Self {
        raw: raw::RawLock::new(),
        data: UnsafeCell::new(data),
      }
    }

    #[inline]
    pub(crate) fn lock(&self) -> SyncLockGuard<'_, T> {
      self.raw.lock();
      SyncLockGuard { lock: self }
    }

    /// Acquires the raw mutex without forming a guard.
    ///
    /// # Safety
    /// Every successful `raw_lock` must be paired with exactly one matching `raw_unlock` on the
    /// same thread, following the global lock order.
    #[inline]
    pub(crate) unsafe fn raw_lock(&self) {
      self.raw.lock();
    }

    /// Releases the raw mutex acquired by `raw_lock`.
    ///
    /// # Safety
    /// The calling thread must currently hold this lock and must have ended all references derived
    /// from [`Self::data_ptr`].
    #[inline]
    pub(crate) unsafe fn raw_unlock(&self) {
      self.raw.unlock();
    }

    /// Returns a raw pointer to the lock-protected payload.
    ///
    /// # Safety
    /// Dereferencing the returned pointer requires holding the lock exclusively.
    #[inline]
    pub(crate) unsafe fn data_ptr(&self) -> *mut T {
      self.data.get()
    }
  }

  impl<T> Deref for SyncLockGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
      // SAFETY: Holding this guard guarantees exclusive ownership of `data`.
      unsafe { &*self.lock.data.get() }
    }
  }

  impl<T> DerefMut for SyncLockGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
      // SAFETY: Holding this guard guarantees exclusive ownership of `data`.
      unsafe { &mut *self.lock.data.get() }
    }
  }

  impl<T> Drop for SyncLockGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
      self.lock.raw.unlock();
    }
  }
}

pub use imp::SyncLock;
#[cfg(all(loom, test))]
pub use imp::SyncLockGuard;
