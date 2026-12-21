use core::{marker::PhantomData, ptr, slice};

use either::Either;

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
use memmap2::MmapOptions;

use super::{
  common::*,
  sealed::{Header, PathRefCounter, RefCounter},
  *,
};

enum MemoryBackend<P: PathRefCounter> {
  #[allow(dead_code)]
  Vec(AlignedVec, PhantomData<P>),
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  MmapMut {
    path: P,
    buf: *mut memmap2::MmapMut,
    file: std::fs::File,
    opts: Options,
    remove_on_drop: AtomicBool,
  },
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  Mmap {
    path: P,
    buf: *mut memmap2::Mmap,
    file: std::fs::File,
    remove_on_drop: AtomicBool,
  },
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  AnonymousMmap {
    buf: memmap2::MmapMut,
    opts: Options,
  },
}

pub(crate) struct Memory<R, P: PathRefCounter, H> {
  refs: R,
  // Shared by all sync::Arena clones, outside both the mapped header and the data.
  #[cfg(target_has_atomic = "64")]
  pub(super) freelist_locked: AtomicBool,
  reserved: usize,
  cap: u32,
  data_offset: usize,
  pub(crate) flag: MemoryFlags,
  header_ptr: Either<u32, H>,
  ptr: *mut u8,
  #[allow(dead_code)]
  backend: MemoryBackend<P>,
  unify: bool,
  magic_version: u16,
  version: u16,
  freelist: Freelist,
  read_only: bool,
  max_retries: u8,
  zeroed: bool,

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  header_offset: usize,
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  lock_meta: bool,
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap_mut(mmap_options: MmapOptions, file: &std::fs::File) -> std::io::Result<memmap2::MmapMut> {
  unsafe { mmap_options.map_mut(file) }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap_copy(mmap_options: MmapOptions, file: &std::fs::File) -> std::io::Result<memmap2::MmapMut> {
  unsafe { mmap_options.map_copy(file) }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap(mmap_options: MmapOptions, file: &std::fs::File) -> std::io::Result<memmap2::Mmap> {
  unsafe { mmap_options.map(file) }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn mmap_copy_read_only(
  mmap_options: MmapOptions,
  file: &std::fs::File,
) -> std::io::Result<memmap2::Mmap> {
  unsafe { mmap_options.map_copy_read_only(file) }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
fn validate_existing<H: Header>(
  existing: &[u8],
  header: &H,
  data_offset: usize,
  opts: &Options,
) -> std::io::Result<usize> {
  let reserved = opts.reserved() as usize;
  let freelist = opts.freelist();
  super::sanity_check(
    Some(freelist),
    opts.magic_version(),
    &existing[reserved..reserved + mem::align_of::<H>()],
  )?;
  let allocated = header.load_allocated() as usize;
  if !(data_offset..=existing.len()).contains(&allocated) {
    return Err(std::io::Error::new(
      std::io::ErrorKind::InvalidData,
      "invalid arena allocation boundary",
    ));
  }
  if matches!(freelist, Freelist::Optimistic | Freelist::Pessimistic) {
    validate_freelist(
      &existing[..allocated],
      data_offset,
      freelist,
      header.load_sentinel(),
    )?;
  }
  Ok(allocated)
}

// On mutable reopen, inspect the allocated prefix as bytes before either arena
// can turn persisted links into references. Older unsync files may contain
// nodes aligned to only four bytes.
#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
fn validate_freelist(
  allocated: &[u8],
  data_offset: usize,
  freelist: Freelist,
  sentinel: u64,
) -> std::io::Result<()> {
  use std::io::{Error, ErrorKind};

  let (size, head) = decode_segment_node(sentinel);
  if size != SENTINEL_SEGMENT_NODE_SIZE {
    return Err(Error::new(
      ErrorKind::InvalidData,
      "invalid freelist sentinel",
    ));
  }

  let node = |offset: u32| -> std::io::Result<(u32, u32, usize)> {
    let invalid_node = || Error::new(ErrorKind::InvalidData, "invalid freelist node");
    let offset = offset as usize;
    let end = offset.checked_add(8).ok_or_else(invalid_node)?;
    if offset < data_offset || !offset.is_multiple_of(8) || end > allocated.len() {
      return Err(invalid_node());
    }

    let word = u64::from_ne_bytes(allocated[offset..end].try_into().unwrap());
    let (size, next) = decode_segment_node(word);
    // A zero-size removed node still occupies its header and has a link to validate.
    let end = end
      .checked_add(size as usize)
      .filter(|&end| end <= allocated.len())
      .ok_or_else(invalid_node)?;
    Ok((size, next, end))
  };

  // Floyd's fast cursor counts every node. Reject cycles before allocating
  // storage for the extents, even if a cycle follows a long valid prefix.
  let mut slow = head;
  let mut fast = head;
  let mut count = 0;
  while fast != SENTINEL_SEGMENT_NODE_OFFSET {
    fast = node(fast)?.1;
    count += 1;
    if fast == SENTINEL_SEGMENT_NODE_OFFSET {
      break;
    }
    fast = node(fast)?.1;
    count += 1;
    slow = node(slow)?.1;
    if slow == fast {
      return Err(ErrorKind::InvalidData.into());
    }
  }
  if count > (allocated.len() - data_offset) / 8 {
    return Err(ErrorKind::InvalidData.into());
  }
  if count < 2 {
    return Ok(());
  }

  // Verify monotonic live-node ordering in link order, then compare complete
  // ranges in address order to ensure disjoint extents.
  let mut extents = Vec::new();
  extents
    .try_reserve_exact(count)
    .map_err(|_| ErrorKind::OutOfMemory)?;
  let mut offset = head;
  let mut prev_live_size: Option<u32> = None;
  for _ in 0..count {
    let (size, next, end) = node(offset)?;
    if size != 0 {
      if let Some(prev) = prev_live_size {
        let ordered = match freelist {
          Freelist::Optimistic => prev >= size,
          Freelist::Pessimistic => prev <= size,
          Freelist::None | Freelist::Discard => unreachable!(),
        };
        if !ordered {
          return Err(Error::new(
            ErrorKind::InvalidData,
            "invalid freelist ordering",
          ));
        }
      }
      prev_live_size = Some(size);
    }
    extents.push((offset as usize, end));
    offset = next;
  }
  extents.sort_unstable_by_key(|&(start, _)| start);
  if extents.windows(2).any(|pair| pair[1].0 < pair[0].1) {
    return Err(Error::new(
      ErrorKind::InvalidData,
      "overlapping freelist nodes",
    ));
  }
  Ok(())
}

impl<R: RefCounter, PR: PathRefCounter, H: Header> Memory<R, PR, H> {
  #[inline]
  pub(crate) const fn freelist(&self) -> Freelist {
    self.freelist
  }

  #[inline]
  pub(crate) const fn magic_version(&self) -> u16 {
    self.magic_version
  }

  #[inline]
  pub(crate) const fn version(&self) -> u16 {
    self.version
  }

  #[inline]
  pub(crate) const fn flag(&self) -> MemoryFlags {
    self.flag
  }

  #[inline]
  pub(crate) const fn data_offset(&self) -> usize {
    self.data_offset
  }

  #[inline]
  pub(crate) const fn reserved(&self) -> usize {
    self.reserved
  }

  #[inline]
  pub(crate) const fn maximum_retries(&self) -> u8 {
    self.max_retries
  }

  #[inline]
  pub(crate) const fn zeroed(&self) -> bool {
    self.zeroed
  }

  #[inline]
  pub(crate) const fn read_only(&self) -> bool {
    self.read_only
  }

  #[inline]
  pub(crate) const fn unify(&self) -> bool {
    self.unify || self.flag.contains(MemoryFlags::ON_DISK)
  }

  #[inline]
  #[cfg(not(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))]
  pub(crate) fn truncate(&mut self, allocated: usize, size: usize) {
    let size_u32 = u32::try_from(size).expect("arena capacity exceeds u32::MAX");
    match &mut self.backend {
      MemoryBackend::Vec(aligned_vec, _) => {
        let new = AlignedVec::new::<H>(size, aligned_vec.align);

        unsafe {
          let ptr = new.ptr.as_ptr();
          ptr::copy_nonoverlapping(aligned_vec.ptr.as_ptr(), ptr, allocated);
          self.ptr = ptr;
        }

        *aligned_vec = new;
        self.cap = size_u32;
      }
    }
  }

  #[inline]
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn truncate(&mut self, allocated: usize, size: usize) -> std::io::Result<()> {
    let size_u32 = validate_mmap_capacity(size as u64, self.data_offset as u64)?;
    match &mut self.backend {
      MemoryBackend::Vec(aligned_vec, _) => {
        let new = AlignedVec::new::<H>(size, aligned_vec.align);

        unsafe {
          let ptr = new.ptr.as_ptr();
          ptr::copy_nonoverlapping(aligned_vec.ptr.as_ptr(), ptr, allocated);
          self.ptr = ptr;
        }

        *aligned_vec = new;
      }
      MemoryBackend::MmapMut {
        buf, file, opts, ..
      } => unsafe {
        let target_len = opts
          .offset
          .checked_add(size_u32 as u64)
          .ok_or_else(|| invalid_input("arena file length overflow"))?;
        let _ = Box::from_raw(*buf);

        let current_file_size = file.metadata()?.len();
        if current_file_size < target_len {
          file.set_len(target_len)?;
        }

        let mut mmap = mmap_mut(opts.with_capacity(size_u32).to_mmap_options(), file)?;
        let ptr = mmap.as_mut_ptr();
        *buf = Box::into_raw(Box::new(mmap));
        self.ptr = ptr;
      },
      MemoryBackend::Mmap { .. } => return Ok(()),
      MemoryBackend::AnonymousMmap { buf, opts } => {
        opts
          .with_capacity(size_u32)
          .to_mmap_options()
          .map_anon()
          .map(|mut new| {
            new[..allocated].copy_from_slice(&buf[..allocated]);
            self.ptr = new.as_mut_ptr();
            *buf = new;
          })?;
      }
    }

    self.cap = size_u32;

    Ok(())
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[inline]
  pub(crate) const fn path(&self) -> Option<&PR> {
    match &self.backend {
      MemoryBackend::MmapMut { path, .. } => Some(path),
      MemoryBackend::Mmap { path, .. } => Some(path),
      _ => None,
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[inline]
  pub(crate) fn set_remove_on_drop(&self, val: bool) {
    match &self.backend {
      MemoryBackend::MmapMut { remove_on_drop, .. } => {
        remove_on_drop.store(val, Ordering::Release);
      }
      MemoryBackend::Mmap { remove_on_drop, .. } => {
        remove_on_drop.store(val, Ordering::Release);
      }
      _ => {}
    }
  }

  pub(crate) unsafe fn clear(&mut self) {
    unsafe {
      let (header_ptr_offset, data_offset) =
        header_meta::<H>(self.reserved, self.unify).expect("validated arena layout");

      let min_segment_size = self.header().load_min_segment_size();
      let header = if self.unify {
        let header_ptr = self.ptr.add(header_ptr_offset);
        let header = header_ptr.cast::<H>();
        header.write(H::new(data_offset as u32, min_segment_size));
        Either::Left(header_ptr_offset as u32)
      } else {
        Either::Right(H::new(data_offset as u32, min_segment_size))
      };

      core::ptr::write_bytes(
        self.ptr.add(data_offset),
        0,
        self.cap as usize - data_offset,
      );

      self.header_ptr = header;
      self.data_offset = data_offset;
    }
  }

  pub(crate) fn alloc(opts: Options) -> Result<Self, Error> {
    let vec_cap = opts.capacity();
    let alignment = opts.maximum_alignment().max(8);
    let min_segment_size = opts.minimum_segment_size();
    let unify = opts.unify();
    let reserved = opts.reserved() as usize;
    let header_ptr_offset = check_capacity::<H>(reserved, unify, vec_cap as usize)?;

    let mut vec = AlignedVec::new::<H>(vec_cap as usize, alignment);
    // Safety: we have add the overhead for the header
    unsafe {
      let ptr = vec.as_mut_ptr();
      ptr::write_bytes(ptr, 0, vec.cap);

      let (header, data_offset) = if unify {
        let data_offset = header_ptr_offset + mem::size_of::<H>();
        let header_ptr = ptr.add(header_ptr_offset).cast::<H>();
        super::write_sanity(
          opts.freelist() as u8,
          opts.magic_version(),
          slice::from_raw_parts_mut(ptr.add(reserved), mem::align_of::<H>()),
        );
        header_ptr.write(H::new(data_offset as u32, min_segment_size));
        (Either::Left(header_ptr_offset as _), data_offset)
      } else {
        let data_offset = header_ptr_offset;
        (
          Either::Right(H::new(data_offset as u32, min_segment_size)),
          data_offset,
        )
      };

      Ok(Self {
        cap: vec_cap,
        #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
        lock_meta: false,
        #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
        header_offset: header_ptr_offset,
        reserved: opts.reserved() as usize,
        refs: R::new(1),
        #[cfg(target_has_atomic = "64")]
        freelist_locked: AtomicBool::new(false),
        flag: MemoryFlags::empty(),
        ptr,
        header_ptr: header,
        backend: MemoryBackend::Vec(vec, PhantomData),
        data_offset,
        unify,
        magic_version: opts.magic_version(),
        version: CURRENT_VERSION,
        freelist: opts.freelist(),
        read_only: false,
        max_retries: opts.maximum_retries(),
        zeroed: opts.zeroed(),
      })
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_mut<P: AsRef<std::path::Path>>(
    path: P,
    opts: Options,
  ) -> std::io::Result<Self> {
    Self::map_mut_in(path.as_ref().to_path_buf(), opts, mmap_mut)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_mut_with_path_builder<PB, E>(
    path_builder: PB,
    opts: Options,
  ) -> Result<Self, Either<E, std::io::Error>>
  where
    PB: FnOnce() -> Result<std::path::PathBuf, E>,
  {
    let path = path_builder().map_err(Either::Left)?;

    Self::map_mut_in(path, opts, mmap_mut).map_err(Either::Right)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_copy<P: AsRef<std::path::Path>>(
    path: P,
    opts: Options,
  ) -> std::io::Result<Self> {
    Self::map_mut_in(path.as_ref().to_path_buf(), opts, mmap_copy)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_copy_with_path_builder<PB, E>(
    path_builder: PB,
    opts: Options,
  ) -> Result<Self, Either<E, std::io::Error>>
  where
    PB: FnOnce() -> Result<std::path::PathBuf, E>,
  {
    let path = path_builder().map_err(Either::Left)?;

    Self::map_mut_in(path, opts, mmap_copy).map_err(Either::Right)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_mut_in(
    path: std::path::PathBuf,
    opts: Options,
    f: impl FnOnce(MmapOptions, &std::fs::File) -> std::io::Result<memmap2::MmapMut>,
  ) -> std::io::Result<Self> {
    if !opts.offset.is_multiple_of(mem::align_of::<H>() as u64) {
      return Err(invalid_input("unaligned arena header"));
    }

    // The aligned header and the start of its data must fit in arena offsets.
    let reserved = opts.reserved() as usize;
    let Some((_, prefix_size)) = header_meta::<H>(reserved, true) else {
      return Err(invalid_input("file is not in a valid layout"));
    };
    let prefix_size = prefix_size as u64;
    let target_len = opts
      .capacity
      .map(|cap| {
        validate_mmap_capacity(cap as u64, prefix_size)?;
        opts
          .offset
          .checked_add(cap as u64)
          .ok_or_else(|| invalid_input("arena file length overflow"))
      })
      .transpose()?;
    let (create_new, file) = opts.open(path.as_path())?;
    let file_size = file.metadata()?.len();
    let original_available = file_size.saturating_sub(opts.offset);

    let min_segment_size = opts.minimum_segment_size();
    let freelist = opts.freelist();
    let magic_version = opts.magic_version();
    let lock_meta = opts.lock_meta();

    if !create_new {
      if opts.capacity.is_none() {
        validate_mmap_capacity(original_available, prefix_size)?;
      } else if original_available < prefix_size {
        return Err(invalid_input("file is not in a valid layout"));
      }
    }

    if let Some(target_len) = target_len
      && file_size < target_len
    {
      // Extending a truncated arena would replace lost data with zeros.
      // Windows also requires the validation mapping to be dropped before resizing.
      if !create_new {
        let existing_len = usize::try_from(original_available).map_err(invalid_input)?;
        let header_offset =
          check_capacity::<H>(reserved, true, existing_len).map_err(invalid_input)?;
        // SAFETY: The caller excludes changes to the file while it is mapped.
        let existing = unsafe {
          MmapOptions::new()
            .offset(opts.offset)
            .len(existing_len)
            .map(&file)?
        };
        let header_ptr = existing.as_ptr().wrapping_add(header_offset).cast::<H>();
        if !header_ptr.is_aligned() {
          return Err(invalid_input("unaligned arena header"));
        }
        // SAFETY: The sealed headers contain only integer fields and the full
        // aligned prefix is mapped. Load atomics from a writable local copy.
        let header = unsafe { header_ptr.read() };
        let data_offset = header_offset + mem::size_of::<H>();
        validate_existing(&existing, &header, data_offset, &opts)?;
      }
      file.set_len(target_len)?;
    }

    unsafe {
      f(opts.to_mmap_options(), &file).and_then(|mut mmap| {
        let cap_u32 = validate_mmap_capacity(mmap.len() as u64, prefix_size)?;
        let cap = cap_u32 as usize;

        let header_ptr_offset = check_capacity::<H>(reserved, true, cap).map_err(invalid_input)?;

        let ptr = mmap.as_mut_ptr();

        let data_offset = header_ptr_offset + mem::size_of::<H>();
        let header_ptr = ptr.add(header_ptr_offset).cast::<H>();
        // A non-page-aligned file offset can also shift the mapping's base.
        if !header_ptr.is_aligned() {
          return Err(invalid_input("unaligned arena header"));
        }

        let (version, magic_version) = if create_new {
          // initialize the memory with 0
          ptr::write_bytes(ptr, 0, cap);

          super::write_sanity(
            freelist as u8,
            magic_version,
            slice::from_raw_parts_mut(ptr.add(reserved), mem::align_of::<H>()),
          );

          // Safety: we have add the overhead for the header
          header_ptr.write(Header::new(data_offset as u32, min_segment_size));

          (CURRENT_VERSION, magic_version)
        } else {
          let existing_len = cap.min(usize::try_from(original_available).unwrap_or(usize::MAX));
          let allocated =
            validate_existing(&mmap[..existing_len], &*header_ptr, data_offset, &opts)?;
          if cap > allocated {
            ptr::write_bytes(ptr.add(allocated), 0, cap - allocated);
          }
          (CURRENT_VERSION, magic_version)
        };

        let this = Self {
          cap: cap_u32,
          reserved,
          flag: MemoryFlags::ON_DISK | MemoryFlags::MMAP,
          backend: MemoryBackend::MmapMut {
            remove_on_drop: AtomicBool::new(false),
            path: PR::new(path),
            buf: Box::into_raw(Box::new(mmap)),
            opts,
            file,
          },
          header_ptr: Either::Left(header_ptr_offset as _),
          ptr,
          refs: R::new(1),
          #[cfg(target_has_atomic = "64")]
          freelist_locked: AtomicBool::new(false),
          data_offset,
          unify: true,
          magic_version,
          version,
          freelist,
          read_only: false,
          max_retries: opts.maximum_retries(),
          zeroed: opts.zeroed(),
          lock_meta: false,
          header_offset: header_ptr_offset,
        };

        if lock_meta {
          this.mlock(header_ptr_offset, mem::size_of::<H>())?;
        }

        Ok(this)
      })
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_with_path_builder<PB, E>(
    path_builder: PB,
    opts: Options,
  ) -> Result<Self, Either<E, std::io::Error>>
  where
    PB: FnOnce() -> Result<std::path::PathBuf, E>,
  {
    let path = path_builder().map_err(Either::Left)?;

    Self::map_in(path, opts, mmap).map_err(Either::Right)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map<P: AsRef<std::path::Path>>(path: P, opts: Options) -> std::io::Result<Self> {
    Self::map_in(path.as_ref().to_path_buf(), opts, mmap)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_copy_read_only_with_path_builder<PB, E>(
    path_builder: PB,
    opts: Options,
  ) -> Result<Self, Either<E, std::io::Error>>
  where
    PB: FnOnce() -> Result<std::path::PathBuf, E>,
  {
    let path = path_builder().map_err(Either::Left)?;

    Self::map_in(path, opts, mmap_copy_read_only).map_err(Either::Right)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_copy_read_only<P: AsRef<std::path::Path>>(
    path: P,
    opts: Options,
  ) -> std::io::Result<Self> {
    Self::map_in(path.as_ref().to_path_buf(), opts, mmap_copy_read_only)
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_in(
    path: std::path::PathBuf,
    opts: Options,
    f: impl FnOnce(MmapOptions, &std::fs::File) -> std::io::Result<memmap2::Mmap>,
  ) -> std::io::Result<Self> {
    use either::Either;

    if !path.exists() {
      return Err(std::io::Error::new(
        std::io::ErrorKind::NotFound,
        "file not found",
      ));
    }
    if !opts.offset.is_multiple_of(mem::align_of::<H>() as u64) {
      return Err(invalid_input("unaligned arena header"));
    }

    // clear write permissions
    let opts = opts
      .with_create(false)
      .with_create_new(false)
      .with_read(true)
      .with_write(false)
      .with_append(false)
      .with_truncate(false);

    let (_, file) = opts.open(&path)?;
    let reserved = opts.reserved();
    let magic_version = opts.magic_version();

    let size = file.metadata()?.len();
    let offset = opts.offset();
    let available = size.saturating_sub(offset);
    let Some((_, prefix_size)) = header_meta::<H>(reserved as usize, true) else {
      return Err(invalid_input("file is not in a valid layout"));
    };
    let prefix_size = prefix_size as u64;
    let mapped_len = opts
      .capacity
      .map_or(available, |cap| available.min(cap as u64));
    validate_mmap_capacity(mapped_len, prefix_size)?;

    let mmap_opts = {
      let mut mopts = MmapOptions::new();
      if opts.populate() {
        mopts.populate();
      }

      if offset > 0 {
        mopts.offset(offset);
      }

      if let Some(cap) = opts.capacity {
        mopts.len(available.min(cap as u64) as usize);
      }
      mopts
    };

    unsafe {
      f(mmap_opts, &file).and_then(|mmap| {
        let len_u32 = validate_mmap_capacity(mmap.len() as u64, prefix_size)?;
        let len = len_u32 as usize;
        let reserved = reserved as usize;

        let header_ptr_offset = check_capacity::<H>(reserved, true, len).map_err(invalid_input)?;

        let ptr = mmap.as_ptr();
        let header_ptr = ptr.add(header_ptr_offset).cast::<H>();
        if !header_ptr.is_aligned() {
          return Err(invalid_input("unaligned arena header"));
        }

        let freelist = super::sanity_check(
          None,
          magic_version,
          &mmap[reserved..reserved + mem::align_of::<H>()],
        )?;
        let data_offset = header_ptr_offset + mem::size_of::<H>();
        // SAFETY: The sealed headers contain only integer fields and the full
        // aligned prefix is mapped. Load atomics from a writable local copy.
        let header = header_ptr.read();
        let allocated = header.load_allocated() as usize;
        if !(data_offset..=len).contains(&allocated) {
          return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "invalid arena allocation boundary",
          ));
        }

        let this = Self {
          cap: len_u32,
          reserved,
          flag: MemoryFlags::ON_DISK | MemoryFlags::MMAP,
          backend: MemoryBackend::Mmap {
            remove_on_drop: AtomicBool::new(false),
            path: PR::new(path),
            buf: Box::into_raw(Box::new(mmap)),
            file,
          },
          header_ptr: Either::Left(header_ptr_offset as u32),
          ptr: ptr as _,
          refs: R::new(1),
          #[cfg(target_has_atomic = "64")]
          freelist_locked: AtomicBool::new(false),
          data_offset,
          unify: true,
          magic_version,
          version: CURRENT_VERSION,
          freelist,
          read_only: true,
          max_retries: opts.maximum_retries(),
          zeroed: opts.zeroed(),
          lock_meta: opts.lock_meta(),
          header_offset: header_ptr_offset,
        };

        if this.lock_meta {
          this.mlock(header_ptr_offset, mem::size_of::<H>())?;
        }

        Ok(this)
      })
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn map_anon(opts: Options) -> std::io::Result<Self> {
    let unify = opts.unify();
    let reserved = opts.reserved();
    let Some((_, prefix_size)) = header_meta::<H>(reserved as usize, unify) else {
      return Err(invalid_input("file is not in a valid layout"));
    };
    let prefix_size = prefix_size as u64;
    if let Some(cap) = opts.capacity {
      validate_mmap_capacity(cap as u64, prefix_size)?;
    }

    opts.to_mmap_options().map_anon().and_then(|mut mmap| {
      let map_cap_u32 = validate_mmap_capacity(mmap.len() as u64, prefix_size)?;
      let map_cap = map_cap_u32 as usize;

      let alignment = opts.maximum_alignment().max(mem::align_of::<H>());

      let freelist = opts.freelist();
      let min_segment_size = opts.minimum_segment_size();
      let magic_version = opts.magic_version();

      let header_ptr_offset =
        check_capacity::<H>(reserved as usize, unify, map_cap).map_err(invalid_input)?;

      // TODO:  should we align the memory?
      let _alignment = alignment.max(mem::align_of::<H>());
      let ptr = mmap.as_mut_ptr();

      // Safety: we have add the overhead for the header
      unsafe {
        ptr::write_bytes(ptr, 0, map_cap);

        let (header, data_offset) = if unify {
          let data_offset = header_ptr_offset + mem::size_of::<H>();
          let header_ptr = ptr.add(header_ptr_offset).cast::<H>();
          super::write_sanity(
            freelist as u8,
            magic_version,
            slice::from_raw_parts_mut(ptr.add(reserved as usize), mem::align_of::<H>()),
          );
          header_ptr.write(H::new(data_offset as u32, min_segment_size));
          (Either::Left(header_ptr_offset as _), data_offset)
        } else {
          let data_offset = header_ptr_offset;
          (
            Either::Right(H::new(data_offset as u32, min_segment_size)),
            data_offset,
          )
        };

        let this = Self {
          reserved: reserved as usize,
          header_offset: header_ptr_offset,
          flag: MemoryFlags::MMAP,
          cap: map_cap_u32,
          backend: MemoryBackend::AnonymousMmap { buf: mmap, opts },
          refs: R::new(1),
          #[cfg(target_has_atomic = "64")]
          freelist_locked: AtomicBool::new(false),
          data_offset,
          header_ptr: header,
          ptr,
          unify,
          magic_version,
          version: CURRENT_VERSION,
          freelist,
          read_only: false,
          max_retries: opts.maximum_retries(),
          zeroed: opts.zeroed(),
          lock_meta: opts.lock_meta(),
        };

        if this.lock_meta {
          this.mlock(header_ptr_offset, mem::size_of::<H>())?;
        }

        Ok(this)
      }
    })
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn lock_exclusive(&self) -> std::io::Result<()> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut { file, .. } => FileExt::lock(file),
      MemoryBackend::Mmap { file, .. } => FileExt::lock(file),
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn lock_shared(&self) -> std::io::Result<()> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut { file, .. } => FileExt::lock_shared(file),
      MemoryBackend::Mmap { file, .. } => FileExt::lock_shared(file),
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  fn map_try_lock(res: Result<(), fs4::TryLockError>) -> std::io::Result<bool> {
    match res {
      Ok(()) => Ok(true),
      Err(fs4::TryLockError::WouldBlock) => Ok(false),
      Err(fs4::TryLockError::Error(err)) => Err(err),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn try_lock_exclusive(&self) -> std::io::Result<bool> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut { file, .. } => Self::map_try_lock(FileExt::try_lock(file)),
      MemoryBackend::Mmap { file, .. } => Self::map_try_lock(FileExt::try_lock(file)),
      _ => Ok(false),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn try_lock_shared(&self) -> std::io::Result<bool> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut { file, .. } => Self::map_try_lock(FileExt::try_lock_shared(file)),
      MemoryBackend::Mmap { file, .. } => Self::map_try_lock(FileExt::try_lock_shared(file)),
      _ => Ok(false),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn unlock(&self) -> std::io::Result<()> {
    use fs4::FileExt;
    match &self.backend {
      MemoryBackend::MmapMut { file, .. } => FileExt::unlock(file),
      MemoryBackend::Mmap { file, .. } => FileExt::unlock(file),
      _ => Ok(()),
    }
  }

  /// ## Safety
  /// - offset and len must be valid and in bounds.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) unsafe fn mlock(&self, offset: usize, len: usize) -> std::io::Result<()> {
    #[cfg(not(windows))]
    unsafe {
      match &self.backend {
        MemoryBackend::MmapMut { buf, .. } => {
          let buf = &**buf;
          let buf_len = buf.len();
          if offset + len > buf_len {
            return Err(range_out_of_bounds(offset, len, buf_len));
          }

          let ptr = buf.as_ptr().add(offset);
          rustix::mm::mlock(ptr as _, len)
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))
        }
        MemoryBackend::Mmap { buf, .. } => {
          let buf = &**buf;
          let buf_len = buf.len();
          if offset + len > buf_len {
            return Err(range_out_of_bounds(offset, len, buf_len));
          }

          let ptr = buf.as_ref().as_ptr().add(offset);
          rustix::mm::mlock(ptr as _, len)
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))
        }
        MemoryBackend::AnonymousMmap { buf, .. } => {
          let buf_len = buf.len();
          if offset + len > buf_len {
            return Err(range_out_of_bounds(offset, len, buf_len));
          }

          let ptr = buf.as_ref().as_ptr().add(offset);
          rustix::mm::mlock(ptr as _, len)
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))
        }
        _ => Ok(()),
      }
    }

    #[cfg(windows)]
    {
      let _ = offset;
      let _ = len;
      Ok(())
    }
  }

  /// ## Safety
  /// - offset and len must be valid and in bounds.
  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) unsafe fn munlock(&self, offset: usize, len: usize) -> std::io::Result<()> {
    #[cfg(not(windows))]
    unsafe {
      match &self.backend {
        MemoryBackend::MmapMut { buf, .. } => {
          let buf = &**buf;
          let buf_len = buf.len();
          if offset + len > buf_len {
            return Err(range_out_of_bounds(offset, len, buf_len));
          }

          let ptr = buf.as_ref().as_ptr().add(offset);
          rustix::mm::munlock(ptr as _, len)
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))
        }
        MemoryBackend::Mmap { buf, .. } => {
          let buf = &**buf;
          let buf_len = buf.len();
          if offset + len > buf_len {
            return Err(range_out_of_bounds(offset, len, buf_len));
          }

          let ptr = buf.as_ref().as_ptr().add(offset);
          rustix::mm::munlock(ptr as _, len)
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))
        }
        MemoryBackend::AnonymousMmap { buf, .. } => {
          let buf_len = buf.len();
          if offset + len > buf_len {
            return Err(range_out_of_bounds(offset, len, buf_len));
          }

          let ptr = buf.as_ref().as_ptr().add(offset);
          rustix::mm::munlock(ptr as _, len)
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))
        }
        _ => Ok(()),
      }
    }

    #[cfg(windows)]
    {
      let _ = offset;
      let _ = len;
      Ok(())
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush(&self) -> std::io::Result<()> {
    match &self.backend {
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      MemoryBackend::MmapMut { buf: mmap, .. } => unsafe { (**mmap).flush() },
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_async(&self) -> std::io::Result<()> {
    match &self.backend {
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      MemoryBackend::MmapMut { buf: mmap, .. } => unsafe { (**mmap).flush_async() },
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    match &self.backend {
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      MemoryBackend::MmapMut { buf: mmap, .. } => unsafe {
        let mmap = &**mmap;
        let mmap_len = mmap.len();
        if offset + len > mmap_len {
          return Err(range_out_of_bounds(offset, len, mmap_len));
        }

        mmap.flush_range(offset, len)
      },
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  pub(crate) fn flush_async_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    match &self.backend {
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      MemoryBackend::MmapMut { buf: mmap, .. } => unsafe {
        let mmap = &**mmap;
        let mmap_len = mmap.len();
        if offset + len > mmap_len {
          return Err(range_out_of_bounds(offset, len, mmap_len));
        }

        mmap.flush_async_range(offset, len)
      },
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub(crate) fn flush_header_and_range(&self, offset: usize, len: usize) -> std::io::Result<()> {
    match &self.backend {
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      MemoryBackend::MmapMut { buf: mmap, .. } => unsafe {
        let mmap = &**mmap;
        let mmap_len = mmap.len();
        if len == 0 {
          return mmap.flush_range(self.header_offset, mem::size_of::<H>());
        }

        if offset + len > mmap_len {
          return Err(range_out_of_bounds(offset, len, mmap_len));
        }

        let header_offset = self.header_offset;
        let header_size = mem::size_of::<H>();
        let page_size = (*PAGE_SIZE) as usize;

        let header_range_start = header_offset;
        let header_range_end = header_offset + header_size;
        let header_start_page = header_range_start / page_size;
        let header_end_page = header_range_end.div_ceil(page_size);

        let flush_end = offset + len;
        let range_start_page = offset / page_size;
        let range_end_page = flush_end.div_ceil(page_size);

        if header_start_page == range_start_page && header_end_page == range_end_page {
          let start = header_offset.min(offset);
          return mmap.flush_range(start, header_range_end.max(flush_end) - start);
        }

        if offset <= header_offset && header_range_end <= flush_end {
          return mmap.flush_range(offset, len);
        }

        mmap
          .flush_range(header_offset, header_size)
          .and_then(|_| mmap.flush_range(offset, len))
      },
      _ => Ok(()),
    }
  }

  #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
  #[cfg_attr(
    docsrs,
    doc(cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm"))))
  )]
  pub(crate) fn flush_async_header_and_range(
    &self,
    offset: usize,
    len: usize,
  ) -> std::io::Result<()> {
    match &self.backend {
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      MemoryBackend::MmapMut { buf: mmap, .. } => unsafe {
        let mmap = &**mmap;
        let mmap_len = mmap.len();
        if len == 0 {
          return mmap.flush_async_range(self.header_offset, mem::size_of::<H>());
        }

        if offset + len > mmap_len {
          return Err(range_out_of_bounds(offset, len, mmap_len));
        }

        let header_offset = self.header_offset;
        let header_size = mem::size_of::<H>();
        let page_size = (*PAGE_SIZE) as usize;

        let header_range_start = header_offset;
        let header_range_end = header_offset + header_size;
        let header_start_page = header_range_start / page_size;
        let header_end_page = header_range_end.div_ceil(page_size);

        let flush_end = offset + len;
        let range_start_page = offset / page_size;
        let range_end_page = flush_end.div_ceil(page_size);

        if header_start_page == range_start_page && header_end_page == range_end_page {
          let start = header_offset.min(offset);
          return mmap.flush_async_range(start, header_range_end.max(flush_end) - start);
        }

        if offset <= header_offset && header_range_end <= flush_end {
          return mmap.flush_async_range(offset, len);
        }

        mmap
          .flush_async_range(header_offset, header_size)
          .and_then(|_| mmap.flush_async_range(offset, len))
      },
      _ => Ok(()),
    }
  }

  #[allow(dead_code)]
  #[inline]
  pub(crate) const fn as_ptr(&self) -> *const u8 {
    self.ptr
  }

  #[inline]
  pub(crate) const fn as_mut_ptr(&self) -> *mut u8 {
    self.ptr
  }

  #[inline]
  pub(crate) fn header(&self) -> &H {
    unsafe {
      match &self.header_ptr {
        Either::Left(header_ptr_offset) => &*self.ptr.add(*header_ptr_offset as usize).cast::<H>(),
        Either::Right(header) => header,
      }
    }
  }

  #[inline]
  pub(crate) fn header_mut(&mut self) -> &mut H {
    unsafe {
      match &mut self.header_ptr {
        Either::Left(header_ptr_offset) => {
          &mut *self.ptr.add(*header_ptr_offset as usize).cast::<H>()
        }
        Either::Right(header) => header,
      }
    }
  }

  #[inline]
  pub(crate) const fn cap(&self) -> u32 {
    self.cap
  }

  #[inline]
  pub(crate) const fn refs(&self) -> &R {
    &self.refs
  }

  /// Only works on mmap with a file backend, unmounts the memory mapped file and truncates it to the specified size.
  ///
  /// ## Safety:
  /// - This method must be invoked in the drop impl of `Arena`.
  #[allow(unused_unsafe)]
  pub(crate) unsafe fn unmount(&mut self) {
    // SAFETY: All unsafe operations below are valid because this method's
    // safety contract requires it to be called only from the Arena drop impl,
    // ensuring exclusive access to the memory backend.
    unsafe {
      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      if self.lock_meta {
        let _ = self.munlock(self.header_offset, mem::size_of::<H>());
      }

      // Any errors during unmapping/closing are ignored as the only way
      // to report them would be through panicking which is highly discouraged
      // in Drop impls, c.f. https://github.com/rust-lang/lang-team/issues/97

      #[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
      match &mut self.backend {
        MemoryBackend::MmapMut {
          buf,
          file,
          path,
          remove_on_drop,
          ..
        } => {
          if remove_on_drop.load(Ordering::Acquire) {
            let _ = Box::from_raw(*buf);
            core::ptr::drop_in_place(file);
            let _ = std::fs::remove_file(path.as_path());
            return;
          }

          let _ = Box::from_raw(*buf);
          let _ = file.sync_all();
        }
        MemoryBackend::Mmap {
          path,
          file,
          buf,
          remove_on_drop,
          ..
        } => {
          if remove_on_drop.load(Ordering::Acquire) {
            let _ = Box::from_raw(*buf);
            core::ptr::drop_in_place(file);
            let _ = std::fs::remove_file(path.as_path());
            return;
          }

          let _ = Box::from_raw(*buf);
        }
        _ => {}
      }
    }
  }
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
pub(super) fn validate_mmap_capacity_with_max(
  cap: u64,
  prefix_size: u64,
  max_isize: u64,
) -> std::io::Result<u32> {
  let cap_u32 = u32::try_from(cap).map_err(|_| invalid_input("arena capacity exceeds u32::MAX"))?;
  if cap > max_isize || usize::try_from(cap_u32).is_err() {
    return Err(invalid_input("arena capacity exceeds isize::MAX"));
  }
  if cap < prefix_size {
    return Err(invalid_input(
      "arena capacity is smaller than layout prefix",
    ));
  }
  Ok(cap_u32)
}

#[cfg(all(feature = "memmap", feature = "std", not(target_family = "wasm")))]
#[inline]
fn validate_mmap_capacity(cap: u64, prefix_size: u64) -> std::io::Result<u32> {
  validate_mmap_capacity_with_max(cap, prefix_size, isize::MAX as u64)
}

#[inline]
fn header_meta<H>(reserved: usize, unify: bool) -> Option<(usize, usize)> {
  let reserved = u64::try_from(reserved).ok()?;
  let (header_offset, prefix_size) = if unify {
    let align = mem::align_of::<H>() as u64;
    let header_offset = reserved
      .checked_next_multiple_of(align)?
      .checked_add(align)?;
    let prefix_size = header_offset.checked_add(mem::size_of::<H>() as u64)?;
    (header_offset, prefix_size)
  } else {
    let prefix_size = reserved.checked_add(1)?;
    (prefix_size, prefix_size)
  };
  if prefix_size > u32::MAX as u64 {
    return None;
  }
  Some((
    usize::try_from(header_offset).ok()?,
    usize::try_from(prefix_size).ok()?,
  ))
}

#[inline]
fn check_capacity<H>(reserved: usize, unify: bool, capacity: usize) -> Result<usize, Error> {
  let available = u32::try_from(capacity).unwrap_or(u32::MAX);
  let Some((header_ptr_offset, prefix_size)) = header_meta::<H>(reserved, unify) else {
    return Err(Error::InsufficientSpace {
      requested: u32::MAX,
      available,
    });
  };

  if prefix_size > capacity {
    return Err(Error::InsufficientSpace {
      requested: prefix_size as u32,
      available,
    });
  }

  Ok(header_ptr_offset)
}
