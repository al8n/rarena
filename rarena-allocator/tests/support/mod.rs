//! What several tests and benches share.

use rarena_allocator::arena::InitError;

pub mod config;

/// The option that has kept an arena from being made.
#[allow(dead_code, reason = "not every test makes mistakes")]
#[track_caller]
pub fn bad_option<A>(made: Result<A, InitError>) -> &'static str {
  match made.err() {
    Some(InitError::InvalidOption(option) | InitError::UnsupportedOption(option)) => option.name(),
    other => panic!("no option is wrong: {other:?}"),
  }
}

/// Under Miri, moves everything that is allocated from now on away from the next power of two.
///
/// Miri gives addresses out from 128 KiB upwards, so its arenas have pages that begin at one. No thread keeps the
/// blocks of such a page at hand, and a test that counts them would fail if its blocks lay there.
#[allow(dead_code, reason = "not every test counts blocks at hand")]
pub fn leave_low_addresses() {
  static LOW: std::sync::OnceLock<Box<[core::mem::MaybeUninit<u8>]>> = std::sync::OnceLock::new();
  if cfg!(miri) {
    LOW.get_or_init(|| Box::new_uninit_slice(1 << 30));
  }
}
