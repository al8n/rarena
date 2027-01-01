//! Ownership of backing allocations, their aligned windows and OS page operations.

use core::{marker::PhantomData, mem::MaybeUninit, ptr::NonNull};

#[cfg(any(feature = "std", feature = "alloc"))]
use core::alloc::{AllocError, Allocator, Layout};
#[cfg(any(feature = "std", feature = "alloc"))]
use std::alloc::Global;

#[cfg(any(feature = "std", feature = "alloc", test))]
use super::math::checked_align_up;
use super::{
  error::InitError,
  math::{abs_align_pad, align_down},
  options::MemoryOptions,
  scrub::scrub,
};
#[cfg(any(feature = "std", feature = "alloc"))]
use super::{error::OsError, options::BackingKind};
#[cfg(any(feature = "std", test))]
use super::{math::granule_range_bytes, stats::PurgeReport};
use crate::page_policy::bounded_prefault_end;
#[cfg(all(feature = "std", target_os = "linux"))]
use crate::page_policy::transparent;
#[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
use crate::page_policy::{HugePageFallback, HugePagePolicy, is_valid_explicit_shift};

/// A capacity that no allocation can have.
#[cfg(any(feature = "std", feature = "alloc"))]
const TOO_LONG: InitError = InitError::AllocationFailed(OsError::UNKNOWN);

#[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
const NO_SUCH_HUGE_PAGE: InitError = InitError::HugePagesUnavailable(OsError::UNKNOWN);

enum RegionBacking {
  ExternalSlice,
  #[cfg(any(feature = "std", feature = "alloc"))]
  AlignedHeap(Layout),
  #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
  Mapped {
    /// Whether the map consists of explicit huge pages.
    explicit: bool,
  },
}

/// The raw allocation is the unit of destruction. All arena pointers descend from
/// the aligned usable window, which may be a strict subrange of that allocation.
pub(crate) struct Region<'a> {
  pub(crate) raw_base: NonNull<u8>,
  pub(crate) raw_len: usize,
  pub(crate) usable_base: NonNull<u8>,
  pub(crate) usable_len: usize,
  pub(crate) requested_capacity: usize,
  pub(crate) committed_len: usize,
  pub(crate) locked_len: usize,
  pub(crate) release_granularity: usize,
  pub(crate) hugepage_fallback: bool,
  backing: RegionBacking,
  leak_on_drop: bool,
  _marker: PhantomData<&'a mut [MaybeUninit<u8>]>,
}

#[inline]
pub(crate) fn os_page_size() -> usize {
  #[cfg(all(feature = "std", unix, not(target_family = "wasm")))]
  {
    rustix::param::page_size()
  }
  #[cfg(all(feature = "std", windows))]
  {
    vm::system_info().dwPageSize as usize
  }
  #[cfg(not(all(feature = "std", not(target_family = "wasm"), any(unix, windows))))]
  {
    4096
  }
}

#[cfg(any(feature = "std", feature = "alloc"))]
fn aligned_len(requested: usize, align: usize) -> Result<usize, InitError> {
  checked_align_up(requested, align)
    .filter(|&len| len != 0 && len <= isize::MAX as usize)
    .ok_or(TOO_LONG)
}

/// The lengths of a region that does not exist yet.
#[cfg(any(feature = "std", feature = "alloc"))]
#[derive(Clone, Copy)]
pub(crate) struct RegionPlan {
  /// The window that the arena works with.
  pub(crate) usable_len: usize,
  /// What the system, or the global allocator, gives for it.
  pub(crate) raw_len: usize,
}

#[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
fn wants_explicit_pages(opts: MemoryOptions) -> bool {
  matches!(
    opts.huge_pages(),
    HugePagePolicy::Explicit2MiB | HugePagePolicy::Explicit1GiB | HugePagePolicy::ExplicitShift(_)
  )
}

/// The numbers of a mapping that does not exist yet.
#[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
#[derive(Clone, Copy)]
struct MapPlan {
  usable_len: usize,
  release_granularity: usize,
  /// The alignment that every mapping has.
  base_align: usize,
  /// The alignment that the window needs.
  align: usize,
}

#[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
impl MapPlan {
  fn new(opts: MemoryOptions, align: usize, explicit: bool) -> Result<Self, InitError> {
    let page = os_page_size();
    // Reject a failed system query (including sysconf's -1 cast to usize)
    // before it can enter the reservation, trimming or advice calculations.
    if !page.is_power_of_two() {
      return Err(MemoryOptions::BAD_BACKING);
    }
    let (release_granularity, base_align) = if explicit {
      let huge = vm::huge_page_size(opts.huge_pages())?;
      if !huge.is_power_of_two() || huge < align {
        return Err(NO_SUCH_HUGE_PAGE);
      }
      (huge, huge)
    } else {
      (page, vm::allocation_granularity(page))
    };
    if !base_align.is_power_of_two() || base_align < page {
      return Err(MemoryOptions::BAD_BACKING);
    }
    Ok(Self {
      usable_len: aligned_len(opts.virtual_capacity(), release_granularity.max(align))?,
      release_granularity,
      base_align,
      align,
    })
  }

  /// The length of a reservation with room for the window at this alignment.
  fn raw_len(self, align: usize) -> Result<usize, InitError> {
    self
      .usable_len
      .checked_add(align.saturating_sub(self.base_align))
      .filter(|&len| len <= isize::MAX as usize)
      .ok_or(TOO_LONG)
  }

  /// The alignment for the start of the window, if there is room for it.
  ///
  /// The system puts a transparent huge page only where the window covers a whole one.
  fn preferred_align(self, opts: MemoryOptions) -> usize {
    #[cfg(target_os = "linux")]
    if opts.huge_pages() == HugePagePolicy::Transparent {
      let huge = transparent::page_size();
      if self.usable_len >= huge {
        return self.align.max(huge);
      }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = opts;
    self.align
  }
}

#[cfg(any(feature = "std", feature = "alloc"))]
impl Region<'static> {
  pub(crate) fn try_new(opts: MemoryOptions, align: usize) -> Result<Self, InitError> {
    match opts.backing() {
      BackingKind::AlignedHeap => {
        let align = align.max(align_of::<usize>());
        let len = aligned_len(opts.virtual_capacity(), align)?;
        let layout = Layout::from_size_align(len, align).map_err(|_| TOO_LONG)?;
        let base = Global
          .allocate(layout)
          .map_err(|AllocError| InitError::AllocationFailed(OsError::UNKNOWN))?
          .cast();
        Ok(Self {
          raw_base: base,
          raw_len: len,
          usable_base: base,
          usable_len: len,
          requested_capacity: opts.virtual_capacity(),
          committed_len: len,
          locked_len: 0,
          release_granularity: 0,
          hugepage_fallback: false,
          backing: RegionBacking::AlignedHeap(layout),
          leak_on_drop: false,
          _marker: PhantomData,
        })
      }
      #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
      BackingKind::AnonymousMmap => {
        let explicit = wants_explicit_pages(opts);
        if explicit {
          match Self::map(opts, align, true) {
            Ok(region) => return Ok(region),
            Err(err) if opts.huge_page_fallback() == HugePageFallback::Error => {
              return Err(match err {
                InitError::AllocationFailed(reason) => InitError::HugePagesUnavailable(reason),
                err => err,
              });
            }
            Err(_) => {}
          }
        }
        let mut region = Self::map(opts, align, false)?;
        region.hugepage_fallback = explicit;
        Ok(region)
      }
      #[cfg(not(all(feature = "std", not(target_family = "wasm"), any(unix, windows))))]
      BackingKind::AnonymousMmap => Err(MemoryOptions::BAD_BACKING),
    }
  }

  /// What `try_new` would do with these options, without doing it.
  pub(crate) fn plan(opts: MemoryOptions, align: usize) -> Result<RegionPlan, InitError> {
    match opts.backing() {
      BackingKind::AlignedHeap => {
        let len = aligned_len(opts.virtual_capacity(), align.max(align_of::<usize>()))?;
        Ok(RegionPlan {
          usable_len: len,
          raw_len: len,
        })
      }
      #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
      BackingKind::AnonymousMmap => {
        let map = match MapPlan::new(opts, align, wants_explicit_pages(opts)) {
          Err(_) if opts.huge_page_fallback() == HugePageFallback::Regular => {
            MapPlan::new(opts, align, false)?
          }
          map => map?,
        };
        Ok(RegionPlan {
          usable_len: map.usable_len,
          // Unix takes back what lies around the window.
          raw_len: if cfg!(all(unix, not(miri))) {
            map.usable_len
          } else {
            map.raw_len(map.preferred_align(opts))?
          },
        })
      }
      #[cfg(not(all(feature = "std", not(target_family = "wasm"), any(unix, windows))))]
      BackingKind::AnonymousMmap => Err(MemoryOptions::BAD_BACKING),
    }
  }

  #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
  fn map(opts: MemoryOptions, align: usize, explicit: bool) -> Result<Self, InitError> {
    let plan = MapPlan::new(opts, align, explicit)?;
    let MapPlan {
      usable_len,
      release_granularity,
      ..
    } = plan;
    let reserve = |align: usize| -> Result<_, InitError> {
      let raw_len = plan.raw_len(align)?;
      let raw_base = vm::reserve(raw_len, explicit, opts.huge_pages())?;
      Ok((raw_base, raw_len, align))
    };
    let preferred = plan.preferred_align(opts);
    let (raw_base, raw_len, align) = match reserve(preferred) {
      Err(_) if preferred != align => reserve(align),
      reservation => reservation,
    }?;
    // Establish ownership before any further fallible arithmetic or OS operation.
    let mut region = Self {
      raw_base,
      raw_len,
      usable_base: raw_base,
      usable_len,
      requested_capacity: opts.virtual_capacity(),
      committed_len: raw_len,
      locked_len: 0,
      release_granularity,
      hugepage_fallback: false,
      backing: RegionBacking::Mapped { explicit },
      leak_on_drop: false,
      _marker: PhantomData,
    };
    let addr = raw_base.addr().get();
    let prefix = abs_align_pad(addr, 0, align).ok_or(TOO_LONG)?;
    let end = prefix.checked_add(usable_len).ok_or(TOO_LONG)?;
    if end > raw_len
      || addr.checked_add(raw_len).is_none()
      || (explicit && addr & (release_granularity - 1) != 0)
    {
      return Err(TOO_LONG);
    }
    // SAFETY: [prefix, end) is a nonempty subrange of this live reservation.
    region.usable_base = unsafe { raw_base.byte_add(prefix) };
    #[cfg(all(unix, not(miri)))]
    if !explicit {
      region.trim(prefix, raw_len - end);
    }
    #[cfg(target_os = "linux")]
    if opts.huge_pages() == HugePagePolicy::Transparent {
      // SAFETY: the whole window is a page-aligned, writable anonymous mapping.
      let _ = unsafe {
        rustix::mm::madvise(
          region.usable_base.as_ptr().cast(),
          usable_len,
          rustix::mm::Advice::LinuxHugepage,
        )
      };
    }
    Ok(region)
  }

  /// Gives back what lies around the window. Miri can only unmap a whole mapping, so there it stays.
  #[cfg(all(feature = "std", unix, not(target_family = "wasm"), not(miri)))]
  fn trim(&mut self, prefix: usize, suffix: usize) {
    if prefix != 0
      // SAFETY: the regular mapping owns this page-aligned prefix outside the usable window.
      && unsafe { rustix::mm::munmap(self.raw_base.as_ptr().cast(), prefix) }.is_ok()
    {
      self.raw_base = self.usable_base;
      self.raw_len -= prefix;
      self.committed_len = self.raw_len;
    }
    if suffix != 0 {
      // SAFETY: this entire suffix is still mapped regardless of the prefix trim result.
      let start = unsafe { self.usable_base.byte_add(self.usable_len) };
      // SAFETY: the suffix is page-aligned and disjoint from the usable window.
      if unsafe { rustix::mm::munmap(start.as_ptr().cast(), suffix) }.is_ok() {
        self.raw_len -= suffix;
        self.committed_len = self.raw_len;
      }
    }
  }
}

impl<'a> Region<'a> {
  pub(crate) fn try_from_slice(
    buf: &'a mut [MaybeUninit<u8>],
    align: usize,
  ) -> Result<Self, InitError> {
    let raw_len = buf.len();
    let raw_base =
      NonNull::new(buf.as_mut_ptr().cast::<u8>()).ok_or(InitError::CapacityTooSmall)?;
    let prefix =
      abs_align_pad(raw_base.addr().get(), 0, align).ok_or(InitError::CapacityTooSmall)?;
    let remaining = raw_len
      .checked_sub(prefix)
      .ok_or(InitError::CapacityTooSmall)?;
    let usable_len = align_down(remaining, align);
    if usable_len == 0 {
      return Err(InitError::CapacityTooSmall);
    }
    // SAFETY: the exclusive slice contains the complete nonempty aligned window.
    let usable_base = unsafe { raw_base.byte_add(prefix) };
    Ok(Self {
      raw_base,
      raw_len,
      usable_base,
      usable_len,
      requested_capacity: raw_len,
      committed_len: usable_len,
      locked_len: 0,
      release_granularity: 0,
      hugepage_fallback: false,
      backing: RegionBacking::ExternalSlice,
      leak_on_drop: false,
      _marker: PhantomData,
    })
  }

  /// Prepare the window after capacity validation and before installing any engine.
  pub(crate) fn initialize(&mut self, meta: usize, opts: MemoryOptions) -> Result<(), InitError> {
    let prefix = self
      .usable_base
      .addr()
      .get()
      .checked_sub(self.raw_base.addr().get())
      .ok_or(InitError::CapacityTooSmall)?;
    if meta > self.usable_len
      || self
        .raw_len
        .checked_sub(prefix)
        .is_none_or(|n| n < self.usable_len)
    {
      return Err(InitError::CapacityTooSmall);
    }
    // SAFETY: this exclusive window contains the checked metadata prefix, with no live users.
    unsafe { self.usable_base.as_ptr().write_bytes(0, meta) };
    // Explicit huge pages stay in RAM once they are there, and no limit counts them. The system would
    // only compare the size of a lock with the limit. So touching them is all that a lock takes.
    let explicit = self.has_explicit_pages();
    let end = if explicit && opts.mlock() {
      self.usable_len
    } else {
      bounded_prefault_end(meta, opts.prefault(), self.usable_len)
    };
    if end > meta {
      let page = if explicit {
        self.release_granularity
      } else {
        os_page_size()
      };
      if !page.is_power_of_two() {
        return Err(MemoryOptions::BAD_BACKING);
      }
      let mut off = meta;
      while off < end {
        // SAFETY: the checked endpoint lies inside this exclusively owned window.
        let ptr = unsafe { self.usable_base.byte_add(off) };
        // SAFETY: initialization precedes publication. A volatile store forces page materialization.
        unsafe { ptr.as_ptr().write_volatile(0) };
        off = off.saturating_add(page - (ptr.addr().get() & (page - 1)));
      }
    }
    if opts.mlock() {
      if !explicit {
        self.lock()?;
      }
      self.locked_len = self.usable_len;
    }
    Ok(())
  }

  /// Makes the first `meta` bytes zero again, or every byte, and all of them accessible.
  ///
  /// # Safety
  /// Nobody uses the region or a block in it.
  pub(crate) unsafe fn clear(&mut self, meta: usize, every_byte: bool) {
    #[cfg(rarena_asan_poison)]
    if self.is_owned() {
      // SAFETY: The caller has the whole window for itself.
      unsafe { super::granule::restore(self.usable_base, self.usable_len) };
    }
    debug_assert!(meta <= self.usable_len);
    let len = if every_byte { self.usable_len } else { meta };
    // SAFETY: As above, and the arena has checked that the prefix fits into the window.
    unsafe { scrub(self.usable_base, len) };
  }

  /// Whether the window consists of explicit huge pages.
  fn has_explicit_pages(&self) -> bool {
    #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
    if let RegionBacking::Mapped { explicit } = self.backing {
      return explicit;
    }
    false
  }

  /// Brings the whole window into RAM and locks it there.
  fn lock(&self) -> Result<(), InitError> {
    #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
    if matches!(self.backing, RegionBacking::Mapped { .. }) {
      // SAFETY: The window lies in our mapping and is committed.
      return unsafe { vm::lock(self.usable_base, self.usable_len) }
        .map_err(InitError::MlockFailed);
    }
    Err(MemoryOptions::NO_MLOCK)
  }

  pub(crate) fn leak_backing(&mut self) {
    // A forgotten allocation keeps an owned backing alive. The caller can
    // reuse borrowed storage as soon as the exclusive borrow ends.
    self.leak_on_drop = !matches!(self.backing, RegionBacking::ExternalSlice);
  }

  #[cfg(rarena_asan_poison)]
  pub(crate) fn is_owned(&self) -> bool {
    !matches!(self.backing, RegionBacking::ExternalSlice)
  }

  #[cfg(rarena_asan_poison)]
  pub(crate) fn is_leaked(&self) -> bool {
    self.leak_on_drop
  }

  #[cfg(feature = "std")]
  pub(crate) fn release_granularity(&self) -> Option<usize> {
    match self.backing {
      #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
      RegionBacking::Mapped { explicit }
        if cfg!(target_os = "linux") || (cfg!(windows) && !explicit) =>
      {
        Some(self.release_granularity)
      }
      _ => None,
    }
  }

  /// Issue advice only for a free run selected by the pool's exclusive purge pass.
  #[cfg(feature = "std")]
  pub(crate) fn advise_release(&self, abs_start: usize, len: usize) -> Result<(), ()> {
    let granularity = self.release_granularity().ok_or(())?;
    let off = abs_start
      .checked_sub(self.usable_base.addr().get())
      .ok_or(())?;
    if len == 0
      || off < self.locked_len
      || off.checked_add(len).ok_or(())? > self.usable_len
      || !granularity.is_power_of_two()
      || (abs_start | len) & (granularity - 1) != 0
    {
      return Err(());
    }
    #[cfg(all(
      feature = "std",
      not(target_family = "wasm"),
      any(target_os = "linux", windows)
    ))]
    {
      // SAFETY: the validated subrange comprises only unlocked pages of this free run.
      unsafe { vm::release(self.usable_base.byte_add(off), len) }
    }
    #[cfg(not(all(
      feature = "std",
      not(target_family = "wasm"),
      any(target_os = "linux", windows)
    )))]
    {
      Err(())
    }
  }
}

impl Drop for Region<'_> {
  fn drop(&mut self) {
    #[cfg(any(feature = "std", feature = "alloc"))]
    if self.leak_on_drop {
      super::losses::record_region(self.usable_len);
      return;
    }
    match self.backing {
      RegionBacking::ExternalSlice => {}
      #[cfg(any(feature = "std", feature = "alloc"))]
      RegionBacking::AlignedHeap(layout) => {
        #[cfg(all(test, rarena_asan_poison))]
        {
          unsafe extern "C" {
            fn __asan_region_is_poisoned(addr: *mut u8, size: usize) -> *mut u8;
          }
          // SAFETY: the original allocation is still live. Check accessibility
          // before Global can mark the freed allocation inaccessible itself.
          let poisoned = unsafe { __asan_region_is_poisoned(self.raw_base.as_ptr(), self.raw_len) };
          assert!(
            poisoned.is_null(),
            "heap backing still poisoned at {poisoned:p}"
          );
        }
        // SAFETY: the original Global allocation and layout are retained together until drop.
        unsafe { Global.deallocate(self.raw_base, layout) };
      }
      #[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
      RegionBacking::Mapped { .. } => {
        // SAFETY: the raw range is updated immediately upon each successful trim. Releasing
        // the mapping also unlocks its locked pages, including on initialization rollback.
        unsafe { vm::unmap(self.raw_base, self.raw_len) };
      }
    }
  }
}

/// Scan maximal free granule runs and round the unlocked interval inward in absolute addresses.
#[cfg(any(feature = "std", test))]
#[allow(clippy::too_many_arguments)] // Explicit geometry lets tests model different OS page sizes.
pub(crate) fn run_physical_purge_with_advisor<I, F>(
  runs: I,
  data_base_addr: usize,
  data_len: usize,
  usable_base_addr: usize,
  locked_len: usize,
  release_granularity: Option<usize>,
  page_shift: u32,
  mut advise: F,
) -> PurgeReport
where
  I: IntoIterator<Item = (u32, u32)>,
  F: FnMut(usize, usize) -> Result<(), ()>,
{
  let mut report = PurgeReport::default();
  let lock_end = usable_base_addr.checked_add(locked_len);
  for (start, count) in runs {
    let Some((lo, hi)) = granule_range_bytes(start, count, page_shift, data_base_addr, data_len)
    else {
      continue;
    };
    let bytes = hi - lo;
    report.scanned_free_bytes += bytes;
    let interval = release_granularity.and_then(|gran| {
      let unlocked = data_base_addr.checked_add(lo)?.max(lock_end?);
      let begin = checked_align_up(unlocked, gran)?;
      let end = align_down(data_base_addr.checked_add(hi)?, gran);
      (begin < end).then_some((begin, end))
    });
    let Some((begin, end)) = interval else {
      report.skipped_bytes += bytes;
      continue;
    };
    let len = end - begin;
    report.skipped_bytes += bytes - len;
    report.advised_attempted_bytes += len;
    if advise(begin, len).is_ok() {
      report.advised_succeeded_bytes += len;
    } else {
      report.failed_bytes += len;
    }
  }
  report
}

/// Counts what the arenas of this thread ask of the system, for the test of the promise that a strict
/// arena asks for nothing.
#[cfg(all(feature = "std", not(target_family = "wasm"), any(unix, windows)))]
#[inline(always)]
fn count_system_call() {
  #[cfg(test)]
  SYSTEM_CALLS.with(|calls| calls.set(calls.get() + 1));
}

#[cfg(all(test, feature = "std", not(target_family = "wasm"), any(unix, windows)))]
std::thread_local! {
  pub(crate) static SYSTEM_CALLS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

#[cfg(all(feature = "std", unix, not(target_family = "wasm")))]
mod vm {
  use super::{
    HugePagePolicy, InitError, NO_SUCH_HUGE_PAGE, NonNull, OsError, count_system_call,
    is_valid_explicit_shift,
  };
  use rustix::mm::{self, MapFlags, ProtFlags};

  #[cfg(target_os = "linux")]
  const MAP_HUGE_SHIFT: u32 = 26;

  #[cfg(target_os = "linux")]
  const _: () = {
    assert!(MapFlags::HUGE_2MB.bits() == (21u32 << MAP_HUGE_SHIFT));
    assert!(MapFlags::HUGE_1GB.bits() == (30u32 << MAP_HUGE_SHIFT));
  };

  pub(super) fn allocation_granularity(page: usize) -> usize {
    page
  }

  pub(super) fn huge_page_size(policy: HugePagePolicy) -> Result<usize, InitError> {
    match policy {
      HugePagePolicy::Explicit2MiB if cfg!(target_os = "linux") => Ok(2 << 20),
      HugePagePolicy::Explicit1GiB if cfg!(target_os = "linux") => Ok(1 << 30),
      HugePagePolicy::ExplicitShift(shift)
        if cfg!(target_os = "linux") && is_valid_explicit_shift(shift) =>
      {
        Ok(1usize << shift)
      }
      _ => Err(NO_SUCH_HUGE_PAGE),
    }
  }

  pub(super) fn reserve(
    len: usize,
    explicit: bool,
    policy: HugePagePolicy,
  ) -> Result<NonNull<u8>, InitError> {
    let flags = MapFlags::PRIVATE;
    #[cfg(target_os = "linux")]
    let flags = if explicit {
      let huge = match policy {
        HugePagePolicy::Explicit2MiB => MapFlags::HUGE_2MB,
        HugePagePolicy::Explicit1GiB => MapFlags::HUGE_1GB,
        HugePagePolicy::ExplicitShift(shift) if is_valid_explicit_shift(shift) => {
          MapFlags::from_bits_retain(u32::from(shift) << MAP_HUGE_SHIFT)
        }
        _ => return Err(NO_SUCH_HUGE_PAGE),
      };
      flags | MapFlags::HUGETLB | huge
    } else {
      flags
    };
    #[cfg(not(target_os = "linux"))]
    let _ = (explicit, policy);
    count_system_call();
    // SAFETY: the kernel chooses an unused address for this private, anonymous mapping.
    let raw = unsafe {
      mm::mmap_anonymous(
        core::ptr::null_mut(),
        len,
        ProtFlags::READ | ProtFlags::WRITE,
        flags,
      )
    }
    .map_err(|err| InitError::AllocationFailed(reason(err)))?;
    let Some(base) = NonNull::new(raw.cast()) else {
      // SAFETY: a successful mapping at address zero cannot serve as a Rust allocation.
      let _ = unsafe { mm::munmap(raw, len) };
      return Err(InitError::AllocationFailed(OsError::UNKNOWN));
    };
    Ok(base)
  }

  fn reason(err: rustix::io::Errno) -> OsError {
    OsError::from_raw(err.raw_os_error())
  }

  pub(super) unsafe fn lock(ptr: NonNull<u8>, len: usize) -> Result<(), OsError> {
    count_system_call();
    // SAFETY: the caller supplies an owned range of complete pages.
    unsafe { mm::mlock(ptr.as_ptr().cast(), len) }.map_err(reason)
  }

  #[cfg(target_os = "linux")]
  pub(super) unsafe fn release(ptr: NonNull<u8>, len: usize) -> Result<(), ()> {
    count_system_call();
    // SAFETY: the caller selected only free, unlocked, aligned anonymous pages.
    unsafe { mm::madvise(ptr.as_ptr().cast(), len, mm::Advice::LinuxDontNeed) }.map_err(|_| ())
  }

  pub(super) unsafe fn unmap(ptr: NonNull<u8>, len: usize) {
    count_system_call();
    // SAFETY: the caller owns precisely this remaining contiguous mapping.
    let _ = unsafe { mm::munmap(ptr.as_ptr().cast(), len) };
  }
}

#[cfg(all(feature = "std", windows))]
mod vm {
  use super::{
    HugePagePolicy, InitError, NO_SUCH_HUGE_PAGE, NonNull, OsError, count_system_call,
    is_valid_explicit_shift,
  };
  use windows_sys::Win32::Foundation::GetLastError;
  use windows_sys::Win32::System::{
    Memory::{
      GetLargePageMinimum, MEM_COMMIT, MEM_LARGE_PAGES, MEM_RELEASE, MEM_RESERVE, MEM_RESET,
      PAGE_READWRITE, VirtualAlloc, VirtualFree, VirtualLock,
    },
    SystemInformation::{GetSystemInfo, SYSTEM_INFO},
  };

  pub(super) fn system_info() -> SYSTEM_INFO {
    let mut info = SYSTEM_INFO::default();
    // SAFETY: GetSystemInfo writes a complete SYSTEM_INFO into the supplied storage.
    unsafe { GetSystemInfo(&mut info) };
    info
  }

  pub(super) fn allocation_granularity(_page: usize) -> usize {
    system_info().dwAllocationGranularity as usize
  }

  pub(super) fn huge_page_size(policy: HugePagePolicy) -> Result<usize, InitError> {
    // SAFETY: this capability query takes no arguments.
    let min = unsafe { GetLargePageMinimum() };
    if !min.is_power_of_two() {
      return Err(NO_SUCH_HUGE_PAGE);
    }
    match policy {
      HugePagePolicy::Explicit2MiB | HugePagePolicy::Explicit1GiB => Ok(min),
      HugePagePolicy::ExplicitShift(shift)
        if is_valid_explicit_shift(shift) && (1usize << shift) == min =>
      {
        Ok(min)
      }
      _ => Err(NO_SUCH_HUGE_PAGE),
    }
  }

  pub(super) fn reserve(
    len: usize,
    explicit: bool,
    _policy: HugePagePolicy,
  ) -> Result<NonNull<u8>, InitError> {
    let flags = MEM_RESERVE | MEM_COMMIT | if explicit { MEM_LARGE_PAGES } else { 0 };
    count_system_call();
    // SAFETY: Windows selects an unused address and commits the entire reservation.
    let base = unsafe { VirtualAlloc(core::ptr::null(), len, flags, PAGE_READWRITE) };
    NonNull::new(base.cast()).ok_or_else(|| InitError::AllocationFailed(reason()))
  }

  /// Why the last call of this thread has failed.
  fn reason() -> OsError {
    // SAFETY: the call takes no arguments and changes nothing.
    OsError::from_raw(unsafe { GetLastError() } as i32)
  }

  pub(super) unsafe fn lock(ptr: NonNull<u8>, len: usize) -> Result<(), OsError> {
    count_system_call();
    // SAFETY: the caller supplies a committed range of complete pages.
    if unsafe { VirtualLock(ptr.as_ptr().cast(), len) } != 0 {
      Ok(())
    } else {
      Err(reason())
    }
  }

  pub(super) unsafe fn release(ptr: NonNull<u8>, len: usize) -> Result<(), ()> {
    count_system_call();
    // SAFETY: these regular committed pages are free and unlocked.
    let result = unsafe { VirtualAlloc(ptr.as_ptr().cast(), len, MEM_RESET, PAGE_READWRITE) };
    NonNull::new(result).map(|_| ()).ok_or(())
  }

  pub(super) unsafe fn unmap(ptr: NonNull<u8>, _len: usize) {
    count_system_call();
    // SAFETY: MEM_RELEASE uses the original reservation address and a zero size.
    unsafe { VirtualFree(ptr.as_ptr().cast(), 0, MEM_RELEASE) };
  }
}
