#![cfg(all(
  feature = "segment",
  feature = "std",
  target_has_atomic = "64",
  not(miri),
  not(coverage)
))]

//! One file for each kind of mistake that the compiler catches.

#[test]
fn the_compiler_explains_the_mistake() {
  let t = trybuild::TestCases::new();
  for name in [
    "segment_outlives_slice",
    "segment_slice_for_two",
    "segment_slice_in_use",
    "segment_slice_not_static",
    "segment_sub_bump_not_sync",
    "segment_unsync_not_send_sync",
  ] {
    t.compile_fail(format!("tests/ui/{name}.rs"));
  }
}
