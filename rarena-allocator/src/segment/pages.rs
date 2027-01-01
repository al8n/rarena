//! The pages of a segment: brought into RAM beforehand, locked there, and huge ones.

use core::mem::MaybeUninit;

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
pub(super) use map::{AnonMap, LOCK_ON_WINDOWS, lock, settle_file, unlock, unsupported};

fn page_size() -> usize {
  *super::PAGE_SIZE as usize
}

/// The offset of one byte in each page that `[ptr..ptr + len)` has a part of.
fn one_in_each_page(ptr: *const u8, len: usize) -> impl Iterator<Item = usize> {
  let page = page_size();
  let second = page - ptr.addr() % page;
  core::iter::once(0)
    .chain((second..len).step_by(page))
    .take_while(move |&offset| offset < len)
}

/// Why pages were not brought into RAM. Only Linux says it, from 5.14 on: elsewhere the process gets a
/// signal.
#[cfg(feature = "std")]
type TouchError = std::io::Error;
#[cfg(not(feature = "std"))]
type TouchError = core::convert::Infallible;

/// Asks for all pages of `[ptr..ptr + len)` in one call.
///
/// Returns `false` if the system does not take the advice, and nothing has happened.
///
/// # Safety
/// The range must not be empty, and must be valid for the access that `advice` stands for.
#[cfg(all(
  feature = "std",
  any(target_os = "linux", target_os = "android"),
  not(miri)
))]
unsafe fn populate(
  ptr: *mut u8,
  len: usize,
  advice: rustix::mm::Advice,
) -> rustix::io::Result<bool> {
  use rustix::io::Errno;

  let lead = ptr.addr() % page_size();
  // SAFETY: Each page from the first to the last has a byte of the range, so it is mapped, and all of
  // it can be accessed like that byte. The advice changes no byte, not even one of a neighbour.
  match unsafe { rustix::mm::madvise(ptr.wrapping_sub(lead).cast(), lead + len, advice) } {
    Ok(()) => Ok(true),
    // The system is older than the advice, or a sandbox does not let it through.
    Err(Errno::INVAL | Errno::PERM | Errno::NOSYS) => Ok(false),
    Err(err) => Err(err),
  }
}

/// Brings the pages of `[ptr..ptr + len)` into RAM, ready to be written to.
///
/// # Safety
/// The range must be valid for writes and in use by nobody else. Any of its bytes can be 0 after
/// this.
pub(super) unsafe fn touch(ptr: *mut u8, len: usize) -> Result<(), TouchError> {
  // SAFETY: The caller allows the write, and does not need the byte that is there.
  unsafe { touch_each(ptr, len, |byte| byte.write_volatile(0)) }
}

/// As [`touch`], but no byte changes.
///
/// # Safety
/// The range must be valid for reads and writes, and in use by nobody else.
pub(super) unsafe fn touch_and_keep(ptr: *mut u8, len: usize) -> Result<(), TouchError> {
  // SAFETY: The caller allows both. A `MaybeUninit` brings back what it has read, even no value.
  unsafe {
    touch_each(ptr, len, |byte| {
      let byte = byte.cast::<MaybeUninit<u8>>();
      byte.write_volatile(byte.read_volatile());
    })
  }
}

/// Asks the system for all pages at once, or else calls `write` for a byte in each of them. That has
/// to be a volatile write, because nobody reads the byte.
///
/// # Safety
/// The range must be valid for writes and in use by nobody else.
unsafe fn touch_each(ptr: *mut u8, len: usize, write: impl Fn(*mut u8)) -> Result<(), TouchError> {
  #[cfg(all(
    feature = "std",
    any(target_os = "linux", target_os = "android"),
    not(miri)
  ))]
  // SAFETY: The range is not empty, and the caller allows writes.
  if len != 0 && unsafe { populate(ptr, len, rustix::mm::Advice::LinuxPopulateWrite) }? {
    return Ok(());
  }

  for offset in one_in_each_page(ptr, len) {
    // SAFETY: `offset < len`.
    write(unsafe { ptr.add(offset) });
  }
  Ok(())
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
mod map {
  use std::io;

  use memmap2::{MmapMut, MmapOptions};

  use super::{
    super::{SegmentOptions, invalid_input, memory::validate_mmap_capacity},
    one_in_each_page, touch,
  };
  #[cfg(target_os = "linux")]
  use crate::page_policy::transparent;
  use crate::page_policy::{HugePageFallback, HugePagePolicy, bounded_prefault_end};

  pub(crate) const LOCK_ON_WINDOWS: &str = "locking memory in RAM is not supported on Windows";

  pub(crate) fn unsupported(reason: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::Unsupported, reason)
  }

  /// How many bytes from the start of the segment `opts` wants in RAM: all of them for a locked segment.
  fn resident_len(opts: &SegmentOptions, data_offset: usize, cap: usize) -> usize {
    if opts.mlock() {
      cap
    } else {
      bounded_prefault_end(data_offset, opts.prefault(), cap)
    }
  }

  /// Locks the pages of `[ptr..ptr + len)` in RAM. That brings them in, too.
  ///
  /// # Safety
  /// The range must lie in a live memory map.
  pub(crate) unsafe fn lock(ptr: *const u8, len: usize) -> io::Result<()> {
    #[cfg(windows)]
    {
      let _ = (ptr, len);
      Err(unsupported(LOCK_ON_WINDOWS))
    }
    #[cfg(not(windows))]
    {
      if len == 0 {
        return Ok(());
      }
      // POSIX lets a system refuse an address inside a page.
      let lead = ptr.addr() % super::page_size();
      // SAFETY: A map consists of whole pages, so those of the range belong to it.
      unsafe { rustix::mm::mlock(ptr.wrapping_sub(lead).cast_mut().cast(), lead + len) }
        .map_err(|err| lock_refused(err, len))
    }
  }

  /// Ends the lock on the pages of `[ptr..ptr + len)`.
  ///
  /// # Safety
  /// The range must lie in a live memory map.
  pub(crate) unsafe fn unlock(ptr: *const u8, len: usize) -> io::Result<()> {
    #[cfg(windows)]
    {
      let _ = (ptr, len);
      Err(unsupported(LOCK_ON_WINDOWS))
    }
    #[cfg(not(windows))]
    {
      if len == 0 {
        return Ok(());
      }
      let lead = ptr.addr() % super::page_size();
      // SAFETY: As in `lock`.
      unsafe { rustix::mm::munlock(ptr.wrapping_sub(lead).cast_mut().cast(), lead + len) }
        .map_err(io::Error::from)
    }
  }

  #[cfg(not(windows))]
  #[cold]
  fn lock_refused(err: rustix::io::Errno, len: usize) -> io::Error {
    // There is no `RLIMIT_MEMLOCK` on these systems.
    #[cfg(any(
      target_os = "aix",
      target_os = "cygwin",
      target_os = "haiku",
      target_os = "illumos",
      target_os = "solaris"
    ))]
    let limit: Option<u64> = None;
    #[cfg(not(any(
      target_os = "aix",
      target_os = "cygwin",
      target_os = "haiku",
      target_os = "illumos",
      target_os = "solaris"
    )))]
    let limit = rustix::process::getrlimit(rustix::process::Resource::Memlock).current;

    let limit = limit.map_or_else(
      || String::from("the process has no limit of its own"),
      |limit| format!("the process may lock {limit} bytes in all (RLIMIT_MEMLOCK)"),
    );
    io::Error::new(
      io::ErrorKind::QuotaExceeded,
      format!("cannot lock {len} bytes in RAM: {err}; {limit}"),
    )
  }

  /// Brings the pages of the map of a file into RAM and locks them there, as `opts` says.
  ///
  /// The locks end with the map.
  pub(crate) fn settle_file(
    map: &[u8],
    opts: &SegmentOptions,
    data_offset: usize,
  ) -> io::Result<()> {
    let resident = &map[..resident_len(opts, data_offset, map.len())];
    let locked = if opts.mlock() {
      resident
    } else {
      read_in(resident)?;
      if !opts.lock_meta() {
        return Ok(());
      }
      &map[opts.reserved() as usize..data_offset]
    };
    // SAFETY: The bytes lie in the map.
    unsafe { lock(locked.as_ptr(), locked.len()) }
  }

  /// Brings the pages of `bytes` into RAM without writing to them, because a page that is written to
  /// goes to the file, or is copied.
  fn read_in(bytes: &[u8]) -> io::Result<()> {
    #[cfg(all(any(target_os = "linux", target_os = "android"), not(miri)))]
    {
      let start = bytes.as_ptr().cast_mut();
      let advice = rustix::mm::Advice::LinuxPopulateRead;
      // SAFETY: `bytes` is not empty, and can be read.
      if !bytes.is_empty() && unsafe { super::populate(start, bytes.len(), advice) }? {
        return Ok(());
      }
    }

    for offset in one_in_each_page(bytes.as_ptr(), bytes.len()) {
      // SAFETY: The pointer comes from a reference. The read is volatile because nobody needs the
      // byte.
      let _ = unsafe { core::ptr::from_ref(&bytes[offset]).read_volatile() };
    }
    Ok(())
  }

  /// An anonymous map, and the part of it that is the segment.
  pub(crate) struct AnonMap {
    map: MmapMut,
    /// Where the segment begins in `map`.
    start: usize,
    cap: u32,
    huge_pages: HugePagePolicy,
  }

  impl AnonMap {
    /// Maps a segment with the capacity of `opts`, brings its pages into RAM and locks them there.
    ///
    /// The capacity gets larger if the segment consists of explicit huge pages. The locks end with
    /// the map.
    pub(crate) fn new(opts: &SegmentOptions, data_offset: usize) -> io::Result<Self> {
      let cap = validate_mmap_capacity(u64::from(opts.capacity()), data_offset as u64)?;
      let mut this = match opts.huge_pages().explicit_shift() {
        Some(shift) => Self::explicit(opts, cap, shift),
        None if opts.huge_pages() == HugePagePolicy::Transparent => Self::transparent(opts, cap),
        None => Self::regular(opts, cap),
      }?;

      // After the advice on huge pages: a page that is there already stays a small one.
      let len = resident_len(opts, data_offset, this.cap as usize);
      let ptr = this.as_mut_ptr();
      // Explicit huge pages stay in RAM by themselves, and no limit counts them. `mlock` would only
      // compare their size with the limit.
      let lockable = this.huge_pages.explicit_shift().is_none();
      if lockable && opts.mlock() {
        // SAFETY: `len <= this.cap`, and the arena lies in the map.
        unsafe { lock(ptr, len)? };
        return Ok(this);
      }
      // SAFETY: `len <= this.cap`, the arena lies in the map, and nobody else knows it yet.
      unsafe { touch(ptr, len)? };
      if lockable && opts.lock_meta() && opts.unify() {
        let reserved = opts.reserved() as usize;
        // SAFETY: The metadata lies in the arena.
        unsafe { lock(ptr.add(reserved), data_offset - reserved)? };
      }
      Ok(this)
    }

    fn regular(opts: &SegmentOptions, cap: u32) -> io::Result<Self> {
      Ok(Self {
        map: map_options(opts).len(cap as usize).map_anon()?,
        start: 0,
        cap,
        huge_pages: HugePagePolicy::None,
      })
    }

    #[cfg(not(target_os = "linux"))]
    fn transparent(opts: &SegmentOptions, cap: u32) -> io::Result<Self> {
      Self::regular(opts, cap)
    }

    /// Asks the system for huge pages where the segment covers whole ones.
    ///
    /// So the segment begins at a multiple of their size. The map can only be given back as a whole,
    /// and the bytes around the segment stay mapped. They take no memory, because nobody touches them.
    #[cfg(target_os = "linux")]
    fn transparent(opts: &SegmentOptions, cap: u32) -> io::Result<Self> {
      let len = cap as usize;
      let huge = transparent::page_size();
      if len < huge {
        return Self::regular(opts, cap);
      }
      let with_slack = len.saturating_add(huge - super::page_size());
      let Ok(map) = map_options(opts).len(with_slack).map_anon() else {
        return Self::regular(opts, cap);
      };
      let start = map.as_ptr().addr().wrapping_neg() % huge;
      let advised = map.advise_range(memmap2::Advice::HugePage, start, len);
      Ok(Self {
        map,
        start,
        cap,
        huge_pages: match advised {
          Ok(()) => HugePagePolicy::Transparent,
          // This system has no such pages.
          Err(_) => HugePagePolicy::None,
        },
      })
    }

    fn explicit(opts: &SegmentOptions, cap: u32, shift: u8) -> io::Result<Self> {
      if !(12..=31).contains(&shift) {
        return Err(invalid_input(format!(
          "huge pages of 2^{shift} bytes: the exponent must be from 12 to 31"
        )));
      }
      match Self::over_huge_pages(opts, cap, shift) {
        Ok((map, cap)) => Ok(Self {
          map,
          start: 0,
          cap,
          huge_pages: opts.huge_pages(),
        }),
        Err(_) if opts.huge_page_fallback() == HugePageFallback::Regular => {
          Self::regular(opts, cap)
        }
        Err(err) => Err(err),
      }
    }

    /// `mmap` rounds the length of such a map up to whole pages, but `munmap` refuses a length that
    /// ends inside a page. A map cannot report that when it is dropped, and its pages would stay
    /// taken until the process ends. So the length is rounded up here.
    fn over_huge_pages(opts: &SegmentOptions, cap: u32, shift: u8) -> io::Result<(MmapMut, u32)> {
      if cfg!(not(target_os = "linux")) {
        return Err(unsupported(
          "explicit huge pages are only supported on Linux",
        ));
      }
      let cap = cap.checked_next_multiple_of(1 << shift).ok_or_else(|| {
        invalid_input(format!(
          "arena capacity exceeds u32::MAX in whole huge pages of 2^{shift} bytes"
        ))
      })?;
      let cap = validate_mmap_capacity(u64::from(cap), 0)?;
      let map = map_options(opts)
        .len(cap as usize)
        .huge(Some(shift))
        .map_anon()
        .map_err(|err| {
          io::Error::new(
            err.kind(),
            format!("cannot map {cap} bytes over huge pages of 2^{shift} bytes: {err}"),
          )
        })?;
      Ok((map, cap))
    }

    /// The start of the segment.
    pub(crate) fn as_mut_ptr(&mut self) -> *mut u8 {
      self.map[self.start..].as_mut_ptr()
    }

    pub(crate) fn cap(&self) -> u32 {
      self.cap
    }

    /// The pages that the segment got.
    pub(crate) fn huge_pages(&self) -> HugePagePolicy {
      #[cfg(target_os = "linux")]
      if self.huge_pages == HugePagePolicy::Transparent && !transparent_pages_are_on() {
        return HugePagePolicy::None;
      }
      self.huge_pages
    }
  }

  fn map_options(opts: &SegmentOptions) -> MmapOptions {
    let mut options = MmapOptions::new();
    if opts.stack() {
      options.stack();
    }
    options
  }

  /// Whether the system gives huge pages to a map that has asked for them. The advice alone does not
  /// tell: it is accepted although they are turned off.
  #[cfg(target_os = "linux")]
  fn transparent_pages_are_on() -> bool {
    // From Linux 6.8 on, each size has a setting of its own, which can refer to the common one.
    let own = format!("hugepages-{}kB/enabled", transparent::page_size() >> 10);
    let enabled = match transparent::setting(&own) {
      Ok(own) if !own.contains("[inherit]") => Ok(own),
      _ => transparent::setting("enabled"),
    };
    enabled.is_ok_and(|enabled| !enabled.contains("[never]"))
  }
}
