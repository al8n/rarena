use memmap2::MmapOptions;
use std::{
  fs::{File, OpenOptions},
  io::{self, Read, Seek, SeekFrom},
  path::Path,
};

use super::{Allocator, Options};
use crate::offset::{HugePageFallback, HugePagePolicy, memory::header_meta_for_version};

/// Whether `file` has nothing but zeros in `[start..start + len)`, as far as it goes.
fn is_zero(mut file: &File, start: u64, len: u64) -> io::Result<bool> {
  file.seek(SeekFrom::Start(start))?;
  let mut rest = file.take(len);
  let mut buf = [0u8; 16 * 1024];
  loop {
    match rest.read(&mut buf) {
      Ok(0) => return Ok(true),
      Ok(n) if buf[..n].iter().any(|&byte| byte != 0) => return Ok(false),
      Ok(_) => {}
      Err(err) if err.kind() == io::ErrorKind::Interrupted => {}
      Err(err) => return Err(err),
    }
  }
}

impl Options {
  /// Sets whether to lock the metadata of the arena, `[reserved..data_offset)`, in RAM (`mlock`).
  ///
  /// Defaults to `false`. Ignored for an arena on the heap and for an anonymous memory map without
  /// the unified layout, because no metadata lies in the map there. On Windows, every other
  /// constructor fails with `ErrorKind::Unsupported`.
  #[inline]
  pub const fn with_lock_meta(mut self, lock_meta: bool) -> Self {
    self.lock_meta = lock_meta;
    self
  }

  /// Sets the option for read access.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_read(mut self, read: bool) -> Self {
    self.read = read;
    self
  }

  /// Sets the option for write access.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_write(mut self, write: bool) -> Self {
    self.write = write;
    self
  }

  /// Sets the option for append mode (implies write access).
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_append(mut self, append: bool) -> Self {
    self.write = true;
    self.append = append;
    self
  }

  /// Sets the option for truncating a previous file (implies write access).
  ///
  /// Requires [`Options::with_capacity`] to be configured before opening.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_truncate(mut self, truncate: bool) -> Self {
    self.truncate = truncate;
    self.write = true;
    self
  }

  /// Sets the option to create a new file if missing, or open it if it already exists.
  ///
  /// If a [capacity](Options::with_capacity) is set, a file that holds nothing yet counts as
  /// missing: it has nothing but zeros where the arena goes, or ends before that. A loss of power
  /// can leave such a file behind while an arena is created. Only a file that begins like this is
  /// read as far as the arena would go.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_create(mut self, val: bool) -> Self {
    self.create = val;
    self
  }

  /// Sets the option to atomically create a new file, failing if it already exists.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_create_new(mut self, val: bool) -> Self {
    self.create_new = val;
    self
  }

  /// Configures the memory map to start at byte `offset` (must be a multiple of 8).
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_offset(mut self, offset: u64) -> Self {
    self.offset = offset;
    self
  }

  /// Configures an anonymous memory map with `MAP_STACK` on Linux.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_stack(mut self, stack: bool) -> Self {
    self.stack = stack;
    self
  }

  /// Sets the pages that an anonymous memory map consists of. Defaults to [`HugePagePolicy::None`].
  ///
  /// **[`HugePagePolicy::Transparent`] is the choice for most arenas.** On Linux, the arena begins
  /// at a multiple of 2 MiB, and the system takes huge pages wherever it has one. It never fails.
  /// Only whole pages inside the arena can be huge, so the best capacity is a multiple of 2 MiB,
  /// and an arena that is smaller has none.
  ///
  /// The explicit policies (`MAP_HUGETLB` on Linux) take pages that were set aside for the whole
  /// system, for example with `sysctl vm.nr_hugepages=16` for pages of 2 MiB:
  ///
  /// - The capacity is rounded up to whole pages, and the arena can use all of it.
  /// - [`with_huge_page_fallback`](Self::with_huge_page_fallback) says what happens if there are too
  ///   few of them, or if the system has no pages of this size.
  /// - The exponent of the size must be from 12 to 31. Creating the arena fails with
  ///   `ErrorKind::InvalidInput` for any other.
  ///
  /// An arena over a file has the pages of its file system. Transparent huge pages do nothing there
  /// on ordinary file systems. The heap has its own pages, too.
  ///
  /// [`Allocator::huge_pages`] tells what the arena got.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_huge_pages(mut self, huge_pages: HugePagePolicy) -> Self {
    self.huge_pages = huge_pages;
    self
  }

  /// Sets what happens if the arena cannot have the explicit huge pages that
  /// [`with_huge_pages`](Self::with_huge_pages) asks for.
  ///
  /// Defaults to [`HugePageFallback::Regular`]: it gets regular ones.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_huge_page_fallback(mut self, fallback: HugePageFallback) -> Self {
    self.huge_page_fallback = fallback;
    self
  }

  /// Sets whether the memory map is locked in RAM (`mlock`), so that the system never swaps it out.
  ///
  /// Defaults to `false`. Locking brings the pages in, so [`with_prefault`](Self::with_prefault) is
  /// not needed for that. With [`PreFault::Bytes`](crate::offset::PreFault::Bytes), only the bytes
  /// that it names are locked. Locking a copy-on-write map copies its pages.
  ///
  /// A process may only lock so much memory in all: `RLIMIT_MEMLOCK` on Linux, which `ulimit -l`
  /// shows. If the system refuses the lock, creating the arena fails with
  /// `ErrorKind::QuotaExceeded`, and the text of the error names the limit. An arena that grows
  /// locks its new memory before it gives the old one back, so the limit has to cover both.
  ///
  /// Explicit huge pages stay in RAM without a lock, and no limit counts them.
  ///
  /// On Windows and on the heap, creating the arena fails with `ErrorKind::Unsupported`.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn with_mlock(mut self, mlock: bool) -> Self {
    self.mlock = mlock;
    self
  }
}

impl Options {
  /// Returns whether metadata `mlock` is enabled.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn lock_meta(&self) -> bool {
    self.lock_meta
  }

  /// Returns `true` if the file should be opened with read access.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn read(&self) -> bool {
    self.read
  }

  /// Returns `true` if the file should be opened with write access.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn write(&self) -> bool {
    self.write
  }

  /// Returns `true` if the file should be opened with append access.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn append(&self) -> bool {
    self.append
  }

  /// Returns `true` if the file should be opened with truncate access.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn truncate(&self) -> bool {
    self.truncate
  }

  /// Returns `true` if the file should be created if missing.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn create(&self) -> bool {
    self.create
  }

  /// Returns `true` if creating a new file must fail when it already exists.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn create_new(&self) -> bool {
    self.create_new
  }

  /// Returns the byte offset of the memory map within the file.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn offset(&self) -> u64 {
    self.offset
  }

  /// Returns `true` if `MAP_STACK` is enabled on anonymous mappings.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn stack(&self) -> bool {
    self.stack
  }

  /// Returns the pages that an anonymous memory map consists of.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn huge_pages(&self) -> HugePagePolicy {
    self.huge_pages
  }

  /// Returns what happens if the arena cannot have explicit huge pages.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn huge_page_fallback(&self) -> HugePageFallback {
    self.huge_page_fallback
  }

  /// Returns whether the memory map is locked in RAM.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub const fn mlock(&self) -> bool {
    self.mlock
  }
}

impl Options {
  /// Creates a new allocator backed by an anonymous memory map.
  ///
  /// It fails with `ErrorKind::InvalidInput` if the capacity does not hold the data of the arena
  /// itself, so a capacity is required.
  ///
  /// ## Example
  ///
  /// ```rust
  /// use rarena_allocator::offset::{sync::Arena, Options};
  ///
  /// let arena = Options::new().with_capacity(100).map_anon::<Arena>().unwrap();
  /// ```
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub fn map_anon<A: Allocator>(self) -> std::io::Result<A> {
    constructor!(self.map_anon())
  }

  /// Opens a read-only allocator backed by a file memory map.
  ///
  /// ## Safety
  /// - Nothing may change the file from outside while it is mapped. The arena hands out references
  ///   to its bytes.
  /// - The content of the file must be trusted, or checked by the caller. Opening checks the header
  ///   of the arena, and nothing that the application has stored. In a file that is not trusted,
  ///   check every offset against [`allocated`](Allocator::allocated) before it is used.
  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub unsafe fn map<A: Allocator, P: AsRef<std::path::Path>>(self, p: P) -> std::io::Result<A> {
    constructor!(self.map(p))
  }

  /// Opens a writable copy-on-write allocator backed by a file memory map.
  ///
  /// ## Safety
  /// See [`Options::map_mut`].
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  pub unsafe fn map_copy<A: Allocator, P: AsRef<std::path::Path>>(
    self,
    path: P,
  ) -> std::io::Result<A> {
    constructor!(self.map_copy(path))
  }

  /// Opens a read-only copy-on-write allocator backed by a file memory map.
  ///
  /// ## Safety
  /// See [`Options::map`].
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  pub unsafe fn map_copy_read_only<A: Allocator, P: AsRef<std::path::Path>>(
    self,
    path: P,
  ) -> std::io::Result<A> {
    constructor!(self.map_copy_read_only(path))
  }

  /// Creates or opens a writable allocator backed by a file memory map.
  ///
  /// The header of a new arena is on disk when this returns.
  ///
  /// ## Safety
  /// As for [`Options::map`]. This arena also hands out the bytes that the freelist in the file
  /// names. The list is checked for being a list, not for being free: a hostile file can name bytes
  /// that the application still refers to, and they are then handed out twice. Open a file that is
  /// not trusted with
  /// [`RecoveryMode::DiscardFreelist`](crate::offset::RecoveryMode::DiscardFreelist), which ignores
  /// the list.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  #[inline]
  pub unsafe fn map_mut<A: Allocator, P: AsRef<std::path::Path>>(
    self,
    path: P,
  ) -> std::io::Result<A> {
    constructor!(self.map_mut(path))
  }
}

impl Options {
  #[inline]
  fn base_open_options(&self) -> OpenOptions {
    let mut open_opts = OpenOptions::new();
    if self.read {
      open_opts.read(true);
    }
    if self.write {
      open_opts.write(true);
    }
    if self.append {
      open_opts.append(true);
    }
    open_opts
  }

  /// Whether an arena of the configured format fits into the configured capacity.
  fn fits_new_arena<H0, H1>(&self) -> bool {
    self.capacity.is_some_and(|cap| {
      header_meta_for_version::<H0, H1>(self.reserved as usize, true, self.format_version)
        .is_some_and(|(_, prefix)| prefix <= cap as usize)
    })
  }

  /// Whether an arena can be created in `file` although it exists, because it holds nothing yet.
  ///
  /// A new file gets its length before its header. A loss of power between the two leaves zeros.
  /// Any other byte in the place of the arena can be data.
  ///
  /// Callers must have already validated `offset + capacity` overflow.
  pub(crate) fn is_blank<H0, H1>(&self, file: &File) -> io::Result<bool> {
    let Some(capacity) = self.capacity else {
      return Ok(false);
    };
    if !self.create || !self.read || !self.fits_new_arena::<H0, H1>() {
      return Ok(false);
    }
    let reserved = u64::from(self.reserved);
    // The header first: it ends the search at once in a file that has an arena.
    Ok(
      is_zero(file, self.offset + reserved, u64::from(capacity) - reserved)?
        && is_zero(file, self.offset, reserved)?,
    )
  }

  /// Opens or creates the target file, returning `(is_new, file)`.
  ///
  /// Callers must have already validated `offset + capacity` overflow and required `capacity`
  /// when `create_new || truncate`.
  pub(crate) fn open<H0, H1, P: AsRef<Path>>(&self, path: P) -> io::Result<(bool, File)> {
    let path = path.as_ref();

    if self.create_new {
      let mut open_opts = self.base_open_options();
      open_opts.create_new(true);
      let file = open_opts.open(path)?;
      if let Some(cap) = self.capacity {
        let target_len = self.offset + cap as u64;
        if let Err(err) = file.set_len(target_len) {
          drop(file);
          let _ = std::fs::remove_file(path);
          return Err(err);
        }
      }
      return Ok((true, file));
    }

    if self.truncate {
      if self.create {
        let mut create_opts = self.base_open_options();
        create_opts.create_new(true);
        match create_opts.open(path) {
          Ok(file) => {
            if let Some(cap) = self.capacity {
              let target_len = self.offset + cap as u64;
              if let Err(err) = file.set_len(target_len) {
                drop(file);
                let _ = std::fs::remove_file(path);
                return Err(err);
              }
            }
            return Ok((true, file));
          }
          Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
            // File already existed; truncate it below without leaving a new orphan on error.
          }
          Err(err) => return Err(err),
        }
      }

      let mut open_opts = self.base_open_options();
      open_opts.truncate(true);
      let file = open_opts.open(path)?;
      if let Some(cap) = self.capacity {
        let target_len = self.offset + cap as u64;
        file.set_len(target_len)?;
      }
      return Ok((true, file));
    }

    if self.create {
      // Only attempt atomic creation when the configured capacity can hold a valid prefix for
      // `self.format_version`, avoiding orphan 0-byte files when opening existing smaller files.
      if self.fits_new_arena::<H0, H1>() {
        let mut create_opts = self.base_open_options();
        create_opts.create_new(true);
        match create_opts.open(path) {
          Ok(file) => {
            let target_len = self.offset + self.capacity.unwrap() as u64;
            if let Err(err) = file.set_len(target_len) {
              drop(file);
              let _ = std::fs::remove_file(path);
              return Err(err);
            }
            return Ok((true, file));
          }
          Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
            // Another writer won creation or the file already existed; reopen without creating.
          }
          Err(err) => return Err(err),
        }
      }

      let open_opts = self.base_open_options();
      return open_opts.open(path).map(|f| (false, f));
    }

    self.base_open_options().open(path).map(|f| (false, f))
  }

  /// Whether the arena must consist of explicit huge pages.
  pub(crate) fn insists_on_huge_pages(&self) -> bool {
    self.huge_page_fallback == HugePageFallback::Error && self.huge_pages.explicit_shift().is_some()
  }

  /// The map of a file.
  #[allow(clippy::wrong_self_convention)]
  #[inline]
  pub(crate) fn to_mmap_options(&self) -> MmapOptions {
    let mut mmap_opts = MmapOptions::new();

    if self.offset > 0 {
      mmap_opts.offset(self.offset);
    }

    if let Some(cap) = self.capacity {
      mmap_opts.len(cap as usize);
    }

    mmap_opts
  }
}
