#![cfg(all(feature = "mem", feature = "std", not(miri), not(tarpaulin)))]

#[test]
fn c3_n1_compile_fail_ui_tests() {
  let t = trybuild::TestCases::new();
  t.compile_fail("tests/ui/local_static_from_slice.rs");
  t.compile_fail("tests/ui/local_handle_escape.rs");
  t.compile_fail("tests/ui/local_epoch_ref_escape.rs");
  t.compile_fail("tests/ui/local_not_send_sync.rs");
  t.compile_fail("tests/ui/sealed_traits.rs");
  t.compile_fail("tests/ui/tlsf_static_from_slice.rs");
  t.compile_fail("tests/ui/tlsf_handle_escape.rs");
  t.compile_fail("tests/ui/tlsf_not_send_sync.rs");
  t.compile_fail("tests/ui/slab_static_from_slice.rs");
  t.compile_fail("tests/ui/slab_handle_escape.rs");
  t.compile_fail("tests/ui/slab_not_send_sync.rs");
  t.compile_fail("tests/ui/hybrid_static_from_slice.rs");
  t.compile_fail("tests/ui/hybrid_handle_escape.rs");
  t.compile_fail("tests/ui/hybrid_not_send_sync.rs");

  #[cfg(all(target_has_atomic = "64", target_has_atomic = "ptr"))]
  {
    t.compile_fail("tests/ui/sync_static_from_slice.rs");
    t.compile_fail("tests/ui/sync_spawn_non_static.rs");
    t.compile_fail("tests/ui/sync_lifetime_invariance.rs");
    t.compile_fail("tests/ui/sync_sealed_traits.rs");
  }

  #[cfg(all(
    not(target_family = "wasm"),
    any(
      all(
        target_os = "linux",
        target_pointer_width = "64",
        any(target_env = "gnu", target_env = "musl"),
        any(
          target_arch = "x86_64",
          target_arch = "aarch64",
          target_arch = "riscv64"
        )
      ),
      all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
      ),
      all(
        target_os = "windows",
        target_env = "msvc",
        target_vendor = "pc",
        any(target_arch = "x86_64", target_arch = "aarch64")
      ),
      all(
        target_os = "freebsd",
        target_pointer_width = "64",
        any(target_arch = "x86_64", target_arch = "aarch64")
      ),
      all(
        target_os = "netbsd",
        target_pointer_width = "64",
        any(target_arch = "x86_64", target_arch = "aarch64")
      ),
    )
  ))]
  {
    t.compile_fail("tests/ui/tls_non_static.rs");
    t.compile_fail("tests/ui/tls_not_send_sync_and_tag_invariant.rs");
    t.compile_fail("tests/ui/tls_macro_bad_attr.rs");
    t.compile_fail("tests/ui/tls_tlsf_no_epoch.rs");
    t.compile_fail("tests/ui/tls_slab_no_epoch.rs");
    t.compile_fail("tests/ui/tls_slab_no_epoch_view.rs");
    t.compile_fail("tests/ui/tls_tlsf_no_epoch_view.rs");
    t.compile_fail("tests/ui/tls_slab_tlsf_no_epoch_view.rs");
    t.compile_fail("tests/ui/tls_epoch_handle_not_send_sync.rs");
    t.compile_fail("tests/ui/tls_slot_owner_unsafe.rs");
    t.compile_fail("tests/ui/tls_epoch_handle_new_unsafe.rs");
  }
}
