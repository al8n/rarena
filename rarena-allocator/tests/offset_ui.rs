#![cfg(all(
  feature = "offset",
  feature = "std",
  target_has_atomic = "64",
  not(miri),
  not(tarpaulin)
))]

#[test]
fn offset_sub_bump_not_sync_ui_test() {
  let t = trybuild::TestCases::new();
  t.compile_fail("tests/ui/offset_sub_bump_not_sync.rs");
}
