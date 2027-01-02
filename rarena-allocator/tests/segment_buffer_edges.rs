//! Segment byte-buffer invariants: empty/non-empty views, signed and multi-byte
//! endian codecs, zero-length/overflow `put_slice`, `set_len` bounds panics,
//! `catch_unwind` reservation rollback, `Send + Sync` bounds, `Option` niches,
//! and `std::io::Write` exact-fit and overflow behavior.
#![cfg(all(feature = "segment", any(feature = "std", feature = "alloc")))]

use core::mem::size_of;

#[cfg(target_has_atomic = "64")]
use rarena_allocator::segment::Segment;
use rarena_allocator::segment::{
  AnySegment, Buffer, BytesMut, BytesRefMut, ContiguousLayout, InsufficientData, InsufficientSpace,
  LocalSegment, SegmentOptions, VacantBuffer, VacantBufferOwned, VacantSlice,
};

fn make_segment<A: AnySegment>(cap: u32) -> A {
  SegmentOptions::new()
    .with_capacity(cap)
    .alloc::<A>()
    .expect("segment allocates")
}

#[test]
fn empty_and_non_empty_segment_buffers_report_exact_len_empty_and_views() {
  fn check<A: AnySegment>() {
    let seg = make_segment::<A>(4096);

    // BytesRefMut: empty -> non-empty
    let mut bref = seg.alloc_bytes(32).unwrap();
    assert_eq!(bref.len(), 0);
    assert!(bref.is_empty());
    assert_eq!(bref.remaining(), 32);
    assert_eq!(&*bref, b"");

    bref.put_slice(b"hello").unwrap();
    assert_eq!(bref.len(), 5);
    assert!(!bref.is_empty());
    assert_eq!(bref.remaining(), 27);
    assert_eq!(&*bref, b"hello");

    // BytesMut: empty -> non-empty
    let mut bmut = seg.alloc_bytes_owned(32).unwrap();
    assert_eq!(bmut.len(), 0);
    assert!(bmut.is_empty());
    assert_eq!(bmut.capacity() - bmut.len(), 32);
    assert_eq!(&*bmut, b"");

    bmut.put_slice(b"world!").unwrap();
    assert_eq!(bmut.len(), 6);
    assert!(!bmut.is_empty());
    assert_eq!(bmut.capacity() - bmut.len(), 26);
    assert_eq!(&*bmut, b"world!");

    // VacantBuffer: empty -> non-empty
    let mut vb = seg.alloc_uninit(32).unwrap();
    assert_eq!(vb.len(), 0);
    assert!(vb.is_empty());
    assert_eq!(vb.remaining(), 32);
    assert_eq!(vb.filled(), b"");

    vb.put_slice(b"vacant").unwrap();
    assert_eq!(vb.len(), 6);
    assert!(!vb.is_empty());
    assert_eq!(vb.remaining(), 26);
    assert_eq!(vb.filled(), b"vacant");
    let span = vb.commit();
    assert_eq!(span.len(), 6);
    assert!(!span.is_empty());

    // VacantBufferOwned: empty -> non-empty
    let mut vbo = seg.alloc_uninit_owned(32).unwrap();
    assert_eq!(vbo.len(), 0);
    assert!(vbo.is_empty());
    assert_eq!(vbo.remaining(), 32);
    assert_eq!(vbo.filled(), b"");

    vbo.put_slice(b"owned").unwrap();
    assert_eq!(vbo.len(), 5);
    assert!(!vbo.is_empty());
    assert_eq!(vbo.remaining(), 27);
    assert_eq!(vbo.filled(), b"owned");
    let _ = vbo.commit();
  }

  check::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check::<Segment<'static>>();
}

#[test]
fn signed_i8_and_multi_byte_endian_writes_and_lifo_decoders() {
  fn check<A: AnySegment>() {
    let seg = make_segment::<A>(8192);

    // 1. Safe put_i8 two's-complement wire bytes (-1 -> 0xFF, i8::MIN -> 0x80) across all 5 types.
    {
      let mut bref = seg.alloc_bytes(8).unwrap();
      bref.put_i8(-1).unwrap();
      bref.put_i8(i8::MIN).unwrap();
      bref.put_i8(0).unwrap();
      bref.put_i8(i8::MAX).unwrap();
      assert_eq!(&*bref, &[0xFF, 0x80, 0x00, 0x7F]);
      assert_eq!(bref.remaining(), 4);

      let mut bmut = seg.alloc_bytes_owned(8).unwrap();
      bmut.put_i8(-1).unwrap();
      bmut.put_i8(i8::MIN).unwrap();
      assert_eq!(&*bmut, &[0xFF, 0x80]);

      let mut vb = seg.alloc_uninit(8).unwrap();
      vb.put_i8(-1).unwrap();
      vb.put_i8(i8::MIN).unwrap();
      assert_eq!(vb.filled(), &[0xFF, 0x80]);
      assert_eq!(vb.remaining(), 6);
      drop(vb);

      let mut vbo = seg.alloc_uninit_owned(8).unwrap();
      vbo.put_i8(-1).unwrap();
      vbo.put_i8(i8::MIN).unwrap();
      assert_eq!(vbo.filled(), &[0xFF, 0x80]);
      assert_eq!(vbo.remaining(), 6);
      drop(vbo);

      let (layout, p0) = ContiguousLayout::new().push_layout(8, 1).unwrap();
      let mut res = seg.alloc_contiguous(&layout).unwrap();
      let mut vs = res.part_vacant(p0).unwrap();
      vs.put_i8(-1).unwrap();
      vs.put_i8(i8::MIN).unwrap();
      assert_eq!(vs.filled(), &[0xFF, 0x80]);
      assert_eq!(vs.remaining(), 6);
    }

    // 2. Multi-byte big-endian vs little-endian exact wire bytes and remaining() accounting.
    {
      let mut bref = seg.alloc_bytes(64).unwrap();
      bref.put_u16_be(0x1234).unwrap();
      assert_eq!(bref.remaining(), 62);
      bref.put_u16_le(0x1234).unwrap();
      assert_eq!(bref.remaining(), 60);
      bref.put_i16_be(-2).unwrap();
      assert_eq!(bref.remaining(), 58);
      bref.put_i16_le(-2).unwrap();
      assert_eq!(bref.remaining(), 56);
      bref.put_u32_be(0x0102_0304).unwrap();
      assert_eq!(bref.remaining(), 52);
      bref.put_u32_le(0x0102_0304).unwrap();
      assert_eq!(bref.remaining(), 48);
      bref.put_u64_be(0x1122_3344_5566_7788).unwrap();
      assert_eq!(bref.remaining(), 40);
      bref.put_u64_le(0x1122_3344_5566_7788).unwrap();
      assert_eq!(bref.remaining(), 32);

      let expected: &[u8] = &[
        0x12, 0x34, // u16_be
        0x34, 0x12, // u16_le
        0xFF, 0xFE, // i16_be(-2)
        0xFE, 0xFF, // i16_le(-2)
        0x01, 0x02, 0x03, 0x04, // u32_be
        0x04, 0x03, 0x02, 0x01, // u32_le
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, // u64_be
        0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, // u64_le
      ];
      assert_eq!(&*bref, expected);

      // Verify exact LIFO decoding across BE and LE.
      assert_eq!(bref.get_u64_le().unwrap(), 0x1122_3344_5566_7788);
      assert_eq!(bref.get_u64_be().unwrap(), 0x1122_3344_5566_7788);
      assert_eq!(bref.get_u32_le().unwrap(), 0x0102_0304);
      assert_eq!(bref.get_u32_be().unwrap(), 0x0102_0304);
      assert_eq!(bref.get_i16_le().unwrap(), -2);
      assert_eq!(bref.get_i16_be().unwrap(), -2);
      assert_eq!(bref.get_u16_le().unwrap(), 0x1234);
      assert_eq!(bref.get_u16_be().unwrap(), 0x1234);
      assert!(bref.is_empty());

      // Native-endian + u128/i128/usize/isize roundtrip on BytesMut.
      let mut bmut = seg.alloc_bytes_owned(128).unwrap();
      let u128_v: u128 = 0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210;
      let i128_v: i128 = -0x1122_3344_5566_7788_99AA_BBCC_DDEE_FF01;
      let usize_v: usize = 0x1357_2468;
      let isize_v: isize = -0x2468_1357;

      bmut.put_u128_be(u128_v).unwrap();
      bmut.put_u128_le(u128_v).unwrap();
      bmut.put_i128_ne(i128_v).unwrap();
      bmut.put_usize_le(usize_v).unwrap();
      bmut.put_isize_be(isize_v).unwrap();
      bmut.put_u32_ne(0xCAFE_BABE).unwrap();
      assert_eq!(
        &bmut[..16],
        &u128_v.to_be_bytes(),
        "u128 big-endian wire order"
      );
      assert_eq!(
        &bmut[16..32],
        &u128_v.to_le_bytes(),
        "u128 little-endian wire order"
      );

      assert_eq!(bmut.get_u32_ne().unwrap(), 0xCAFE_BABE);
      assert_eq!(bmut.get_isize_be().unwrap(), isize_v);
      assert_eq!(bmut.get_usize_le().unwrap(), usize_v);
      assert_eq!(bmut.get_i128_ne().unwrap(), i128_v);
      assert_eq!(bmut.get_u128_le().unwrap(), u128_v);
      assert_eq!(bmut.get_u128_be().unwrap(), u128_v);
      assert!(bmut.is_empty());

      // VacantBuffer / VacantBufferOwned / VacantSlice raw wire bytes and remaining().
      let mut vb = seg.alloc_uninit(32).unwrap();
      vb.put_u16_be(0xABCD).unwrap();
      vb.put_u16_le(0xABCD).unwrap();
      vb.put_i32_be(-0x0102_0304).unwrap();
      vb.put_i32_le(-0x0102_0304).unwrap();
      assert_eq!(vb.remaining(), 20);
      assert_eq!(&vb.filled()[..4], &[0xAB, 0xCD, 0xCD, 0xAB]);
      assert_eq!(&vb.filled()[4..8], &(-0x0102_0304_i32).to_be_bytes());
      assert_eq!(&vb.filled()[8..12], &(-0x0102_0304_i32).to_le_bytes());
      drop(vb);

      let mut vbo = seg.alloc_uninit_owned(16).unwrap();
      vbo.put_u64_be(0x0102_0304_0506_0708).unwrap();
      vbo.put_u64_le(0x0102_0304_0506_0708).unwrap();
      assert_eq!(vbo.remaining(), 0);
      assert_eq!(
        vbo.filled(),
        &[
          0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02,
          0x01,
        ]
      );
      drop(vbo);

      let (layout, p0) = ContiguousLayout::new().push_layout(16, 1).unwrap();
      let mut res = seg.alloc_contiguous(&layout).unwrap();
      let mut vs = res.part_vacant(p0).unwrap();
      vs.put_u32_be(0xDEAD_BEEF).unwrap();
      vs.put_u32_le(0xDEAD_BEEF).unwrap();
      assert_eq!(vs.remaining(), 8);
      assert_eq!(
        vs.filled(),
        &[0xDE, 0xAD, 0xBE, 0xEF, 0xEF, 0xBE, 0xAD, 0xDE]
      );
    }

    // 3. Multi-byte get_* underflow returns Err(InsufficientData) leaving len() unchanged.
    {
      let mut bref = seg.alloc_bytes(16).unwrap();
      bref.put_slice(&[0x11, 0x22, 0x33]).unwrap();

      let err32: InsufficientData = bref.get_u32_be().unwrap_err();
      assert_eq!(err32.available(), 3);
      assert_eq!(bref.len(), 3);
      assert!(bref.get_u32_le().is_err());
      assert!(bref.get_i32_ne().is_err());
      assert!(bref.get_u64_be().is_err());
      assert!(bref.get_u128_le().is_err());
      assert_eq!(&*bref, &[0x11, 0x22, 0x33]);

      let mut bmut = seg.alloc_bytes_owned(16).unwrap();
      bmut.put_u8(0xAA).unwrap();
      assert!(bmut.get_u16_be().is_err());
      assert!(bmut.get_u16_le().is_err());
      assert!(bmut.get_i16_ne().is_err());
      assert!(bmut.get_u32_be().is_err());
      assert!(bmut.get_u64_le().is_err());
      assert!(bmut.get_i128_be().is_err());
      assert_eq!(bmut.len(), 1);
      assert_eq!(bmut.get_u8().unwrap(), 0xAA);
      assert!(bmut.is_empty());
    }
  }

  check::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check::<Segment<'static>>();
}

#[test]
fn put_slice_zero_length_exact_fit_zero_capacity_and_overflow_preservation() {
  fn check<A: AnySegment>() {
    let seg = make_segment::<A>(4096);

    // 1. Zero-length, sequential, exact-fit, and overflow on BytesRefMut.
    {
      let mut bref = seg.alloc_bytes(6).unwrap();
      bref.put_slice(&[]).unwrap();
      assert_eq!((bref.len(), bref.remaining()), (0, 6));
      bref.put_slice(b"ab").unwrap();
      assert_eq!((bref.len(), bref.remaining()), (2, 4));
      bref.put_slice(&[]).unwrap();
      assert_eq!((bref.len(), bref.remaining()), (2, 4));

      // Overflow must fail without mutating length or contents.
      let err: InsufficientSpace = bref.put_slice(b"12345").unwrap_err();
      assert_eq!(err.available(), 4);
      assert_eq!((bref.len(), bref.remaining()), (2, 4));
      assert_eq!(&*bref, b"ab");

      // Exact remaining capacity fills completely; empty slice still succeeds at full.
      bref.put_slice(b"cdef").unwrap();
      assert_eq!((bref.len(), bref.remaining()), (6, 0));
      assert_eq!(&*bref, b"abcdef");
      bref.put_slice(&[]).unwrap();
      assert!(bref.put_slice(b"x").is_err());
      assert_eq!(&*bref, b"abcdef");
    }

    // 2. Same contract on BytesMut.
    {
      let mut bmut = seg.alloc_bytes_owned(5).unwrap();
      bmut.put_slice(&[]).unwrap();
      assert_eq!((bmut.len(), bmut.capacity() - bmut.len()), (0, 5));
      bmut.put_slice(b"hi").unwrap();
      assert!(bmut.put_slice(b"toolong").is_err());
      assert_eq!(&*bmut, b"hi");
      assert_eq!(bmut.capacity() - bmut.len(), 3);
      bmut.put_slice(b"!!!").unwrap();
      assert_eq!(bmut.capacity() - bmut.len(), 0);
      assert_eq!(&*bmut, b"hi!!!");
      bmut.put_slice(&[]).unwrap();
      assert!(bmut.put_slice(b"z").is_err());
    }

    // 3. Same contract on VacantBuffer and VacantSlice.
    {
      let mut vb = seg.alloc_uninit(4).unwrap();
      vb.put_slice(&[]).unwrap();
      assert_eq!((vb.len(), vb.remaining()), (0, 4));
      vb.put_slice(b"xy").unwrap();
      assert!(vb.put_slice(b"123").is_err());
      assert_eq!(vb.filled(), b"xy");
      assert_eq!(vb.remaining(), 2);
      vb.put_slice(b"zw").unwrap();
      assert_eq!((vb.len(), vb.remaining()), (4, 0));
      assert_eq!(vb.filled(), b"xyzw");
      vb.put_slice(&[]).unwrap();
      assert!(vb.put_slice(b"!").is_err());
      drop(vb);

      let (layout, p0) = ContiguousLayout::new().push_layout(4, 1).unwrap();
      let mut res = seg.alloc_contiguous(&layout).unwrap();
      let mut vs = res.part_vacant(p0).unwrap();
      vs.put_slice(&[]).unwrap();
      vs.put_slice(b"12").unwrap();
      assert!(vs.put_slice(b"345").is_err());
      assert_eq!(vs.filled(), b"12");
      assert_eq!(vs.remaining(), 2);
      vs.put_slice(b"34").unwrap();
      assert_eq!((vs.len(), vs.remaining()), (4, 0));
      assert_eq!(vs.filled(), b"1234");
      vs.put_slice(&[]).unwrap();
    }

    // 4. Zero-capacity buffers accept put_slice(&[]) as a no-op and reject non-empty writes.
    {
      let mut zref = seg.alloc_bytes(0).unwrap();
      assert_eq!((zref.capacity(), zref.len(), zref.remaining()), (0, 0, 0));
      zref.put_slice(&[]).unwrap();
      assert!(zref.put_slice(b"a").is_err());
      assert!(zref.is_empty());

      let mut zmut = seg.alloc_bytes_owned(0).unwrap();
      assert_eq!((zmut.capacity(), zmut.len()), (0, 0));
      zmut.put_slice(&[]).unwrap();
      assert!(zmut.put_slice(b"a").is_err());
      assert!(zmut.is_empty());

      let mut zvb = seg.alloc_uninit(0).unwrap();
      assert_eq!((zvb.capacity(), zvb.len(), zvb.remaining()), (0, 0, 0));
      zvb.put_slice(&[]).unwrap();
      assert!(zvb.put_slice(b"a").is_err());
      assert!(zvb.is_empty());
      drop(zvb);
    }
  }

  check::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check::<Segment<'static>>();
}

#[cfg(feature = "std")]
#[test]
fn set_len_beyond_capacity_panics_for_bytes_ref_mut_and_bytes_mut() {
  fn check<A: AnySegment>() {
    let seg = make_segment::<A>(4096);

    let r1 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
      let mut bref = seg.alloc_bytes(8).unwrap();
      bref.set_len(9);
    }));
    assert!(r1.is_err(), "BytesRefMut::set_len past capacity must panic");

    let r2 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
      let mut bmut = seg.alloc_bytes_owned(8).unwrap();
      bmut.set_len(9);
    }));
    assert!(r2.is_err(), "BytesMut::set_len past capacity must panic");
  }

  check::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check::<Segment<'static>>();
}

#[cfg(feature = "std")]
#[test]
fn unwinding_during_vacant_or_contiguous_population_rolls_back_reservation() {
  fn check<A: AnySegment>() {
    let seg = make_segment::<A>(4096);

    // 1. Panic while populating a tail VacantBuffer rewinds the bump offset cleanly.
    let before_vb = seg.allocated();
    let res_vb = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
      let mut vb = seg.alloc_uninit(256).unwrap();
      vb.put_slice(b"partial-payload").unwrap();
      panic!("simulated-vacant-unwind");
    }));
    assert!(res_vb.is_err());
    assert_eq!(seg.allocated(), before_vb);

    // Subsequent reservation reuses the reclaimed tail cleanly.
    let mut after_vb = seg.alloc_uninit(256).unwrap();
    after_vb.put_slice(b"clean-after-panic").unwrap();
    assert_eq!(after_vb.filled(), b"clean-after-panic");
    let _ = after_vb.commit();

    // 2. Panic while populating a tail ContiguousReservation rolls back the full span.
    let (layout, p0) = ContiguousLayout::new().push_layout(64, 8).unwrap();
    let (layout, p1) = layout.push_layout(128, 16).unwrap();
    let before_contig = seg.allocated();
    let res_contig = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
      let mut crev = seg.alloc_contiguous(&layout).unwrap();
      crev.part_vacant(p0).unwrap().put_slice(b"hdr").unwrap();
      let mut body = crev.part_vacant(p1).unwrap();
      body.put_slice(b"body-partial").unwrap();
      panic!("simulated-contiguous-unwind");
    }));
    assert!(res_contig.is_err());
    assert_eq!(seg.allocated(), before_contig);

    let mut crev_ok = seg.alloc_contiguous(&layout).unwrap();
    crev_ok
      .part_vacant(p0)
      .unwrap()
      .put_slice(b"ok-hdr")
      .unwrap();
    crev_ok
      .part_vacant(p1)
      .unwrap()
      .put_slice(b"ok-body")
      .unwrap();
    let published = crev_ok.commit();
    assert_eq!(published.part_count(), 2);
  }

  check::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check::<Segment<'static>>();
}

#[cfg(feature = "std")]
#[test]
fn std_io_write_exact_fit_empty_flush_and_all_or_nothing_overflow() {
  use std::io::{ErrorKind, Write};

  fn check<A: AnySegment>() {
    let seg = make_segment::<A>(4096);

    // BytesRefMut
    {
      let mut bref = seg.alloc_bytes(6).unwrap();
      bref.write_all(b"").unwrap();
      assert_eq!(bref.write(b"ab").unwrap(), 2);
      bref.write_all(b"cd").unwrap();
      bref.flush().unwrap();
      assert_eq!(&*bref, b"abcd");
      assert_eq!(bref.remaining(), 2);

      // Overflow is all-or-nothing WriteZero without partial write.
      assert_eq!(bref.write(b"123").unwrap_err().kind(), ErrorKind::WriteZero);
      assert_eq!(
        bref.write_all(b"123").unwrap_err().kind(),
        ErrorKind::WriteZero
      );
      assert_eq!(&*bref, b"abcd");
      assert_eq!(bref.remaining(), 2);

      // Exact-fit leaves remaining == 0.
      bref.write_all(b"ef").unwrap();
      assert_eq!((bref.len(), bref.remaining()), (6, 0));
      assert_eq!(&*bref, b"abcdef");
      bref.write_all(b"").unwrap();
      assert_eq!(bref.write(b"x").unwrap_err().kind(), ErrorKind::WriteZero);
    }

    // BytesMut
    {
      let mut bmut = seg.alloc_bytes_owned(5).unwrap();
      bmut.write_all(b"").unwrap();
      bmut.write_all(b"hi").unwrap();
      bmut.flush().unwrap();
      assert_eq!(
        bmut.write(b"toolong").unwrap_err().kind(),
        ErrorKind::WriteZero
      );
      assert_eq!(&*bmut, b"hi");
      bmut.write_all(b"123").unwrap();
      assert_eq!(bmut.capacity() - bmut.len(), 0);
      assert_eq!(&*bmut, b"hi123");
      assert_eq!(
        bmut.write_all(b"!").unwrap_err().kind(),
        ErrorKind::WriteZero
      );
    }

    // VacantBuffer
    {
      let mut vb = seg.alloc_uninit(5).unwrap();
      vb.write_all(b"").unwrap();
      assert_eq!(vb.write(b"xy").unwrap(), 2);
      vb.flush().unwrap();
      assert_eq!(vb.write(b"1234").unwrap_err().kind(), ErrorKind::WriteZero);
      assert_eq!(vb.filled(), b"xy");
      assert_eq!(vb.remaining(), 3);
      vb.write_all(b"zab").unwrap();
      assert_eq!(vb.remaining(), 0);
      assert_eq!(vb.filled(), b"xyzab");
      drop(vb);
    }

    // VacantBufferOwned
    {
      let mut vbo = seg.alloc_uninit_owned(4).unwrap();
      vbo.write_all(b"").unwrap();
      vbo.write_all(b"ok").unwrap();
      vbo.flush().unwrap();
      assert_eq!(
        vbo.write_all(b"123").unwrap_err().kind(),
        ErrorKind::WriteZero
      );
      assert_eq!(vbo.filled(), b"ok");
      vbo.write_all(b"!!").unwrap();
      assert_eq!(vbo.remaining(), 0);
      assert_eq!(vbo.filled(), b"ok!!");
      drop(vbo);
    }

    // VacantSlice
    {
      let (layout, p0) = ContiguousLayout::new().push_layout(4, 1).unwrap();
      let mut res = seg.alloc_contiguous(&layout).unwrap();
      let mut vs = res.part_vacant(p0).unwrap();
      vs.write_all(b"").unwrap();
      assert_eq!(vs.write(b"12").unwrap(), 2);
      vs.flush().unwrap();
      assert_eq!(vs.write(b"345").unwrap_err().kind(), ErrorKind::WriteZero);
      assert_eq!(vs.filled(), b"12");
      vs.write_all(b"34").unwrap();
      assert_eq!(vs.remaining(), 0);
      assert_eq!(vs.filled(), b"1234");
    }
  }

  check::<LocalSegment<'static>>();
  #[cfg(target_has_atomic = "64")]
  check::<Segment<'static>>();
}

#[test]
fn segment_buffer_send_sync_bounds_and_option_niches() {
  #[cfg(target_has_atomic = "64")]
  {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<BytesMut<Segment<'static>>>();
    assert_send_sync::<VacantBufferOwned<Segment<'static>>>();

    assert_eq!(
      size_of::<Option<BytesMut<Segment<'static>>>>(),
      size_of::<BytesMut<Segment<'static>>>()
    );
    assert_eq!(
      size_of::<Option<BytesRefMut<'_, Segment<'static>>>>(),
      size_of::<BytesRefMut<'_, Segment<'static>>>()
    );
    assert_eq!(
      size_of::<Option<VacantBuffer<'_, Segment<'static>>>>(),
      size_of::<VacantBuffer<'_, Segment<'static>>>()
    );
    assert_eq!(
      size_of::<Option<VacantBufferOwned<Segment<'static>>>>(),
      size_of::<VacantBufferOwned<Segment<'static>>>()
    );
  }

  assert_eq!(
    size_of::<Option<BytesMut<LocalSegment<'static>>>>(),
    size_of::<BytesMut<LocalSegment<'static>>>()
  );
  assert_eq!(
    size_of::<Option<BytesRefMut<'_, LocalSegment<'static>>>>(),
    size_of::<BytesRefMut<'_, LocalSegment<'static>>>()
  );
  assert_eq!(
    size_of::<Option<VacantBuffer<'_, LocalSegment<'static>>>>(),
    size_of::<VacantBuffer<'_, LocalSegment<'static>>>()
  );
  assert_eq!(
    size_of::<Option<VacantBufferOwned<LocalSegment<'static>>>>(),
    size_of::<VacantBufferOwned<LocalSegment<'static>>>()
  );
  assert_eq!(
    size_of::<Option<VacantSlice<'_>>>(),
    size_of::<VacantSlice<'_>>()
  );
}
