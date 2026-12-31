use core::{hash::BuildHasher, num::NonZeroUsize, slice};

use super::{AnySegment, DecodeVarintError, Error};

/// Safe read-only view over a read-only file-backed `offset` arena.
///
/// Constructed exclusively via [`AnySegment::as_read_only`] when `arena.read_only() == true`.
/// Because read-only arenas are OS file mappings with all bytes initialized and zero in-process
/// writers, every offset reader and whole-slice accessor on `ReadOnlyView` is 100% safe and
/// overflow-checked.
pub struct ReadOnlyView<'a, A: AnySegment> {
  arena: &'a A,
}

impl<A: AnySegment> Clone for ReadOnlyView<'_, A> {
  #[inline]
  fn clone(&self) -> Self {
    *self
  }
}

impl<A: AnySegment> Copy for ReadOnlyView<'_, A> {}

impl<A: AnySegment + core::fmt::Debug> core::fmt::Debug for ReadOnlyView<'_, A> {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("ReadOnlyView")
      .field("arena", &self.arena)
      .finish()
  }
}

macro_rules! ro_get_endian {
  ($name:ident::$from:ident($ty:ident, $endian:literal)) => {
    #[doc = "Reads a `"]
    #[doc = stringify!($ty)]
    #[doc = "` in "]
    #[doc = $endian]
    #[doc = " byte order at `offset`."]
    #[inline]
    pub fn $name(&self, offset: usize) -> Result<$ty, Error> {
      const SIZE: usize = core::arena::size_of::<$ty>();
      let allocated = self.arena.allocated();
      if offset.checked_add(SIZE).is_none_or(|end| end > allocated) {
        return Err(Error::OutOfBounds { offset, allocated });
      }
      // SAFETY: Read-only arena has initialized bytes over `[0..allocated)` and no writers.
      let bytes = unsafe { slice::from_raw_parts(self.arena.raw_ptr().add(offset), SIZE) };
      Ok($ty::$from(bytes.try_into().unwrap()))
    }
  };
}

macro_rules! ro_get_varint {
  ($name:ident($ty:ident, $max_len:literal)) => {
    paste::paste! {
      #[doc = "Decodes a `"]
      #[doc = stringify!($ty)]
      #[doc = "` in LEB128 format starting at `offset`."]
      #[inline]
      pub fn $name(&self, offset: usize) -> Result<(NonZeroUsize, $ty), Error> {
        let allocated = self.arena.allocated();
        if offset >= allocated {
          return Err(Error::OutOfBounds { offset, allocated });
        }
        let gap = (allocated - offset).min($max_len);
        // SAFETY: Read-only arena has initialized bytes over `[offset..offset + gap)` and no writers.
        let buf = unsafe { slice::from_raw_parts(self.arena.raw_ptr().add(offset), gap) };
        varing::[<decode_ $ty _varint>](buf)
          .map_err(|err| Error::DecodeVarint(DecodeVarintError::from_varing(err)))
      }
    }
  };
}

impl<'a, A: AnySegment> ReadOnlyView<'a, A> {
  #[inline]
  pub(crate) fn new(arena: &'a A) -> Result<Self, Error> {
    if !arena.read_only() {
      return Err(Error::NotReadOnly);
    }
    Ok(Self { arena })
  }

  /// Returns the caller-reserved prefix bytes `[0..reserved_bytes)`.
  #[inline]
  pub fn reserved_slice(&self) -> &'a [u8] {
    self.arena.reserved_slice()
  }

  /// Returns the entire mapped arena bytes `[0..capacity)`.
  #[inline]
  pub fn memory(&self) -> &'a [u8] {
    // SAFETY: Read-only arena is fully initialized and immutable in-process.
    unsafe { self.arena.memory() }
  }

  /// Returns the allocated prefix `[0..allocated)`.
  #[inline]
  pub fn allocated_memory(&self) -> &'a [u8] {
    // SAFETY: Read-only arena is fully initialized and immutable in-process.
    unsafe { self.arena.allocated_memory() }
  }

  /// Returns the allocated data section `[data_offset..allocated)`.
  #[inline]
  pub fn data(&self) -> &'a [u8] {
    // SAFETY: Read-only arena is fully initialized and immutable in-process.
    unsafe { self.arena.data() }
  }

  /// Returns a checked byte slice over `[offset..offset + len)` within `[0..allocated)`.
  #[inline]
  pub fn get_bytes(&self, offset: usize, len: usize) -> Result<&'a [u8], Error> {
    let allocated = self.arena.allocated();
    if offset.checked_add(len).is_none_or(|end| end > allocated) {
      return Err(Error::OutOfBounds { offset, allocated });
    }
    if len == 0 {
      return Ok(&[]);
    }
    // SAFETY: Bounds checked with `checked_add`; read-only arena is initialized and immutable.
    Ok(unsafe { slice::from_raw_parts(self.arena.raw_ptr().add(offset), len) })
  }

  /// Reads a `u8` at `offset`.
  #[inline]
  pub fn get_u8(&self, offset: usize) -> Result<u8, Error> {
    let allocated = self.arena.allocated();
    if offset >= allocated {
      return Err(Error::OutOfBounds { offset, allocated });
    }
    // SAFETY: `offset < allocated`; read-only arena is initialized and immutable.
    Ok(unsafe { *self.arena.raw_ptr().add(offset) })
  }

  /// Reads an `i8` at `offset`.
  #[inline]
  pub fn get_i8(&self, offset: usize) -> Result<i8, Error> {
    self.get_u8(offset).map(|b| b as i8)
  }

  ro_get_endian!(get_u16_le::from_le_bytes(u16, "little-endian"));
  ro_get_endian!(get_u16_be::from_be_bytes(u16, "big-endian"));
  ro_get_endian!(get_u16_ne::from_ne_bytes(u16, "native-endian"));
  ro_get_endian!(get_u32_le::from_le_bytes(u32, "little-endian"));
  ro_get_endian!(get_u32_be::from_be_bytes(u32, "big-endian"));
  ro_get_endian!(get_u32_ne::from_ne_bytes(u32, "native-endian"));
  ro_get_endian!(get_u64_le::from_le_bytes(u64, "little-endian"));
  ro_get_endian!(get_u64_be::from_be_bytes(u64, "big-endian"));
  ro_get_endian!(get_u64_ne::from_ne_bytes(u64, "native-endian"));
  ro_get_endian!(get_u128_le::from_le_bytes(u128, "little-endian"));
  ro_get_endian!(get_u128_be::from_be_bytes(u128, "big-endian"));
  ro_get_endian!(get_u128_ne::from_ne_bytes(u128, "native-endian"));
  ro_get_endian!(get_i16_le::from_le_bytes(i16, "little-endian"));
  ro_get_endian!(get_i16_be::from_be_bytes(i16, "big-endian"));
  ro_get_endian!(get_i16_ne::from_ne_bytes(i16, "native-endian"));
  ro_get_endian!(get_i32_le::from_le_bytes(i32, "little-endian"));
  ro_get_endian!(get_i32_be::from_be_bytes(i32, "big-endian"));
  ro_get_endian!(get_i32_ne::from_ne_bytes(i32, "native-endian"));
  ro_get_endian!(get_i64_le::from_le_bytes(i64, "little-endian"));
  ro_get_endian!(get_i64_be::from_be_bytes(i64, "big-endian"));
  ro_get_endian!(get_i64_ne::from_ne_bytes(i64, "native-endian"));
  ro_get_endian!(get_i128_le::from_le_bytes(i128, "little-endian"));
  ro_get_endian!(get_i128_be::from_be_bytes(i128, "big-endian"));
  ro_get_endian!(get_i128_ne::from_ne_bytes(i128, "native-endian"));

  ro_get_varint!(get_u16_varint(u16, 3));
  ro_get_varint!(get_u32_varint(u32, 5));
  ro_get_varint!(get_u64_varint(u64, 10));
  ro_get_varint!(get_u128_varint(u128, 19));
  ro_get_varint!(get_i16_varint(i16, 3));
  ro_get_varint!(get_i32_varint(i32, 5));
  ro_get_varint!(get_i64_varint(i64, 10));
  ro_get_varint!(get_i128_varint(i128, 19));

  /// Computes the checksum over `[reserved_bytes..allocated)`.
  #[inline]
  pub fn checksum<S: BuildHasher>(&self, cks: &S) -> u64 {
    // SAFETY: Read-only arena has initialized bytes and no in-process writers.
    unsafe { self.arena.checksum(cks) }
  }
}
