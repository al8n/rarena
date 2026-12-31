#![cfg(all(
  feature = "offset",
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
    "offset_outlives_slice",
    "offset_slice_for_two",
    "offset_slice_in_use",
    "offset_slice_not_static",
    "offset_sub_bump_not_sync",
    "offset_unsync_not_send_sync",
  ] {
    t.compile_fail(format!("tests/ui/{name}.rs"));
  }
}
