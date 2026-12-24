//! What several tests and benches share.

use rarena_allocator::mem::InitError;

pub mod config;

/// The option that has kept an arena from being made.
#[allow(dead_code, reason = "not every test makes mistakes")]
#[track_caller]
pub fn bad_option<A>(made: Result<A, InitError>) -> &'static str {
  match made.err() {
    Some(InitError::InvalidOptions(option) | InitError::UnsupportedOption(option)) => option.name(),
    other => panic!("no option is wrong: {other:?}"),
  }
}
