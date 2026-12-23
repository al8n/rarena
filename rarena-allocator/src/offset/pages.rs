//! The pages of an arena: brought into RAM beforehand, locked there, and huge ones.

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
pub(super) use map::{AnonMap, LOCK_ON_WINDOWS, lock, settle_file, unsupported};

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

/// Brings the pages of `[ptr..ptr + len)` into RAM, ready to be written to.
///
/// Returns `false` if there is no memory for them, as far as the system tells: before Linux 5.14
/// and on other systems, the process gets a signal instead.
///
/// # Safety
/// The range must be valid for writes and in use by nobody else. Any of its bytes can be 0 after
/// this.
pub(super) unsafe fn touch(ptr: *mut u8, len: usize) -> bool {
  #[cfg(all(
    feature = "std",
    any(target_os = "linux", target_os = "android"),
    not(miri)
  ))]
  if len != 0 {
    let lead = ptr.addr() % page_size();
    // SAFETY: Each page from the first to the last has a byte of the range, so it is mapped and
    // can be written to. The advice changes no byte, not even one of a neighbour.
    let populated = unsafe {
      rustix::mm::madvise(
        ptr.wrapping_sub(lead).cast(),
        lead + len,
        rustix::mm::Advice::LinuxPopulateWrite,
      )
    };
    match populated {
      // An older system does not know the advice.
      Err(rustix::io::Errno::INVAL) => {}
      populated => return populated.is_ok(),
    }
  }

  for offset in one_in_each_page(ptr, len) {
    // SAFETY: `offset < len`, and the caller does not need the byte that is there. The write is
    // volatile because nobody has to read it.
    unsafe { ptr.add(offset).write_volatile(0) };
  }
  true
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
mod map {
  use std::io;

  use memmap2::{MmapMut, MmapOptions};

  use super::{
    super::{Options, invalid_input, memory::validate_mmap_capacity},
    one_in_each_page, touch,
  };
  use crate::page_policy::{HugePageFallback, HugePagePolicy, PreFault, bounded_prefault_end};

  pub(crate) const LOCK_ON_WINDOWS: &str = "locking memory in RAM is not supported on Windows";

  /// The size of a transparent huge page.
  #[cfg(target_os = "linux")]
  const TRANSPARENT: usize = 2 << 20;

  pub(crate) fn unsupported(reason: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::Unsupported, reason)
  }

  /// How many bytes from the start of the arena `opts` wants in RAM.
  fn resident_len(opts: &Options, data_offset: usize, cap: usize) -> usize {
    match opts.prefault() {
      PreFault::None if opts.mlock() => cap,
      prefault => bounded_prefault_end(data_offset, prefault, cap),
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
      // SAFETY: A map consists of whole pages, so those of the range belong to it.
      unsafe { rustix::mm::mlock(ptr.cast_mut().cast(), len) }.map_err(|err| lock_refused(err, len))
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
  pub(crate) fn settle_file(map: &[u8], opts: &Options, data_offset: usize) -> io::Result<()> {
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
    #[cfg(any(target_os = "linux", target_os = "android"))]
    if !bytes.is_empty() {
      // The arena can begin inside a page of the file.
      let lead = bytes.as_ptr().addr() % super::page_size();
      // SAFETY: Each page from the first to the last has a byte of `bytes`, so it is mapped and
      // can be read. The advice changes no byte.
      let populated = unsafe {
        rustix::mm::madvise(
          bytes.as_ptr().wrapping_sub(lead).cast_mut().cast(),
          lead + bytes.len(),
          rustix::mm::Advice::LinuxPopulateRead,
        )
      };
      match populated {
        // An older system does not know the advice.
        Err(rustix::io::Errno::INVAL) => {}
        populated => return populated.map_err(io::Error::from),
      }
    }

    for offset in one_in_each_page(bytes.as_ptr(), bytes.len()) {
      // SAFETY: The pointer comes from a reference. The read is volatile because nobody needs the
      // byte.
      let _ = unsafe { core::ptr::from_ref(&bytes[offset]).read_volatile() };
    }
    Ok(())
  }

  /// An anonymous map, and the part of it that is the arena.
  pub(crate) struct AnonMap {
    map: MmapMut,
    /// Where the arena begins in `map`.
    start: usize,
    cap: u32,
    huge_pages: HugePagePolicy,
  }

  impl AnonMap {
    /// Maps an arena with the capacity of `opts`, brings its pages into RAM and locks them there.
    ///
    /// The capacity gets larger if the arena consists of explicit huge pages. The locks end with
    /// the map.
    pub(crate) fn new(opts: &Options, data_offset: usize) -> io::Result<Self> {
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
      if !unsafe { touch(ptr, len) } {
        return Err(io::ErrorKind::OutOfMemory.into());
      }
      if lockable && opts.lock_meta() && opts.unify() {
        let reserved = opts.reserved() as usize;
        // SAFETY: The metadata lies in the arena.
        unsafe { lock(ptr.add(reserved), data_offset - reserved)? };
      }
      Ok(this)
    }

    fn regular(opts: &Options, cap: u32) -> io::Result<Self> {
      Ok(Self {
        map: map_options(opts).len(cap as usize).map_anon()?,
        start: 0,
        cap,
        huge_pages: HugePagePolicy::None,
      })
    }

    #[cfg(not(target_os = "linux"))]
    fn transparent(opts: &Options, cap: u32) -> io::Result<Self> {
      Self::regular(opts, cap)
    }

    /// Asks the system for huge pages where the arena covers whole ones.
    ///
    /// So the arena begins at a multiple of their size. The map can only be given back as a whole,
    /// and the bytes around the arena stay mapped. They take no memory, because nobody touches them.
    #[cfg(target_os = "linux")]
    fn transparent(opts: &Options, cap: u32) -> io::Result<Self> {
      let len = cap as usize;
      if len < TRANSPARENT {
        return Self::regular(opts, cap);
      }
      // No overflow: `cap` is at most `isize::MAX`.
      let with_slack = len + (TRANSPARENT - super::page_size());
      let Ok(map) = map_options(opts).len(with_slack).map_anon() else {
        return Self::regular(opts, cap);
      };
      let start = map.as_ptr().addr().wrapping_neg() % TRANSPARENT;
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

    fn explicit(opts: &Options, cap: u32, shift: u8) -> io::Result<Self> {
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
    fn over_huge_pages(opts: &Options, cap: u32, shift: u8) -> io::Result<(MmapMut, u32)> {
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

    /// The start of the arena.
    pub(crate) fn as_mut_ptr(&mut self) -> *mut u8 {
      self.map[self.start..].as_mut_ptr()
    }

    pub(crate) fn cap(&self) -> u32 {
      self.cap
    }

    /// The pages that the arena got.
    pub(crate) fn huge_pages(&self) -> HugePagePolicy {
      #[cfg(target_os = "linux")]
      if self.huge_pages == HugePagePolicy::Transparent && !transparent_pages_are_on() {
        return HugePagePolicy::None;
      }
      self.huge_pages
    }
  }

  fn map_options(opts: &Options) -> MmapOptions {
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
    let setting = |of: &str| {
      let path = format!("/sys/kernel/mm/transparent_hugepage/{of}");
      std::fs::read_to_string(path).unwrap_or_default()
    };
    // From Linux 6.8 on, each size has a setting of its own, which can refer to the common one.
    let mut enabled = setting("hugepages-2048kB/enabled");
    if enabled.is_empty() || enabled.contains("[inherit]") {
      enabled = setting("enabled");
    }
    !enabled.contains("[never]")
  }
}
