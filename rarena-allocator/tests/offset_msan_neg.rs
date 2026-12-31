#![cfg(all(rarena_msan_neg, feature = "offset", feature = "std"))]

use core::hint::black_box;

use rarena_allocator::offset::{Allocator, Options, unsync};

#[test]
fn msan_negative_control_reads_uninitialized_alloc_uninit_byte() {
  let arena = Options::new()
    .with_capacity(4096)
    .alloc::<unsync::Arena<'static>>()
    .unwrap();
  let mut vacant = arena.alloc_uninit(64).unwrap();
  let ptr = vacant.spare_capacity_mut().as_ptr().cast::<u8>();
  // SAFETY: Deliberate uninitialized-byte read under `cfg(rarena_msan_neg)` to prove MSan
  // instruments `alloc_uninit` backing memory and catches uninitialized reads.
  let uninit_byte = unsafe { ptr.read() };
  if black_box(uninit_byte) == 0xA5 {
    black_box(1u8);
  }
  drop(vacant);
}
