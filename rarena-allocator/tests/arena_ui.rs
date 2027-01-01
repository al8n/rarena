#![cfg(all(feature = "arena", feature = "std", not(miri), not(coverage)))]

//! One file for each kind of mistake that the compiler catches.

#[test]
fn the_compiler_explains_the_mistake() {
  let t = trybuild::TestCases::new();
  for name in [
    "borrowed_not_static",
    "config_mistakes",
    "config_values",
    "handle_outlives_slice",
    "handle_private_config",
    "no_such_engine",
    "sealed_traits",
    "shared_invariant",
    "shared_spawn_needs_static",
    "view_outlives_arena",
  ] {
    t.compile_fail(format!("tests/ui/{name}.rs"));
  }

  // The message names `Layout`, and writes its path as the other crates require that are there.
  #[cfg(all(
    feature = "allocator_api2",
    feature = "memmap",
    feature = "segment",
    feature = "serde",
    feature = "tracing"
  ))]
  t.compile_fail("tests/ui/sealed_epoch_access.rs");

  // These have a thread-local handle, which not every target has.
  #[cfg(all(
    target_pointer_width = "64",
    any(target_arch = "x86_64", target_arch = "aarch64"),
    any(
      all(target_os = "linux", target_env = "gnu"),
      all(target_os = "windows", target_env = "msvc"),
      target_os = "macos"
    )
  ))]
  for name in [
    "handle_attributes",
    "local_not_send_sync",
    "no_epoch_engine",
  ] {
    t.compile_fail(format!("tests/ui/{name}.rs"));
  }
}
