#!/usr/bin/env bash
set -euo pipefail

if [ -z "${1:-}" ]; then
  echo "Error: TARGET is not provided" >&2
  exit 1
fi

TARGET="$1"

if [ "$(uname)" = "Linux" ]; then
  case "$TARGET" in
    aarch64-unknown-linux-gnu)
      sudo apt-get update && sudo apt-get install -y gcc-aarch64-linux-gnu
      ;;
    i686-unknown-linux-gnu)
      sudo apt-get update && sudo apt-get install -y gcc-multilib
      ;;
  esac
fi

rustup toolchain install nightly --component miri --no-self-update
rustup override set nightly
cargo miri setup --target "$TARGET"

echo "=== Miri Tree Borrows: Job A (strict provenance + symbolic alignment) ==="
export MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check -Zmiri-tree-borrows"
cargo miri test -p rarena-allocator --target "$TARGET" --lib -- mem::
cargo miri test -p rarena-allocator --target "$TARGET" --test mem_local -- --skip external_slice
cargo miri test -p rarena-allocator --target "$TARGET" --test mem_tlsf -- --skip external_slice
cargo miri test -p rarena-allocator --target "$TARGET" --test mem_slab -- --skip external_slice
cargo miri test -p rarena-allocator --target "$TARGET" --test mem_composite -- --skip external_slice
cargo miri test -p rarena-allocator --target "$TARGET" --test mem_room --test mem_footprint --test mem_zero_on_free --test mem_at_hand
cargo miri test -p rarena-allocator --target "$TARGET" --test mem_sync -- --skip external_slice
cargo miri test -p rarena-allocator --target "$TARGET" --test mem_threads --test mem_reentry --test mem_tls
cargo miri test -p rarena-allocator --target "$TARGET" --features std,mem,tracing --test mem_tracing
cargo miri test -p rarena-allocator --target "$TARGET" --doc

echo "=== Miri Tree Borrows: Job A (offset surface) ==="
MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-disable-isolation -Zmiri-symbolic-alignment-check -Zmiri-tree-borrows" \
  cargo miri test -p rarena-allocator --target "$TARGET" --no-default-features --features offset,std,allocator_api2 --lib -- --test-threads=1
MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-disable-isolation -Zmiri-symbolic-alignment-check -Zmiri-tree-borrows" \
  cargo miri test -p rarena-allocator --target "$TARGET" --no-default-features --features offset,std,allocator_api2 --test offset_v1_miri --test offset_freelist --test offset_out_of_memory

echo "=== Miri Tree Borrows: Job B (strict provenance multi-seed ExternalSlice) ==="
for seed in 0 1 42; do
  MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows -Zmiri-seed=${seed}" \
    cargo miri test -p rarena-allocator --target "$TARGET" --test mem_local -- external_slice
  MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows -Zmiri-seed=${seed}" \
    cargo miri test -p rarena-allocator --target "$TARGET" --test mem_tlsf -- external_slice
  MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows -Zmiri-seed=${seed}" \
    cargo miri test -p rarena-allocator --target "$TARGET" --test mem_slab -- external_slice
  MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows -Zmiri-seed=${seed}" \
    cargo miri test -p rarena-allocator --target "$TARGET" --test mem_composite -- external_slice
  MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows -Zmiri-seed=${seed}" \
    cargo miri test -p rarena-allocator --target "$TARGET" --test mem_sync -- external_slice
  MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-seed=${seed}" \
    cargo miri test -p rarena-allocator --target "$TARGET" --features offset --test offset_slice
done

echo "=== Miri Tree Borrows: Job C (isolated leak tests) ==="
MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows -Zmiri-ignore-leaks" \
  cargo miri test -p rarena-allocator --target "$TARGET" --test mem_leaks --test mem_losses
