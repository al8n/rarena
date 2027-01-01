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

rustup toolchain install nightly --component miri --component rust-src --no-self-update
rustup override set nightly
cargo miri setup --target "$TARGET"

PYTHONPYCACHEPREFIX="${RUNNER_TEMP:-/tmp}/pycache" python3 -B -m py_compile ci/miri_run.py
python3 -B ci/miri_run.py --selftest

ARENA_TLS_SPECS=()
case "$TARGET" in
  i686-*) ;;
  *) ARENA_TLS_SPECS=(--spec arena_tls) ;;
esac

echo "=== Miri Tree Borrows: Job A (strict provenance + symbolic alignment) ==="
export MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check -Zmiri-tree-borrows"
python3 -B ci/miri_run.py \
  --label "TB Job A (arena)" \
  --package rarena-allocator \
  --target "$TARGET" \
  --require-each \
  --spec lib:filter=arena:: \
  --spec arena_local:skip=external_slice \
  --spec arena_tlsf:skip=external_slice \
  --spec arena_slab:skip=external_slice \
  --spec arena_composite:skip=external_slice \
  --spec arena_room \
  --spec arena_footprint \
  --spec arena_zero_on_free \
  --spec arena_at_hand \
  --spec arena_sync:skip=external_slice \
  --spec arena_threads \
  --spec arena_reentry \
  "${ARENA_TLS_SPECS[@]}"
python3 -B ci/miri_run.py \
  --label "TB Job A (arena_tracing)" \
  --package rarena-allocator \
  --target "$TARGET" \
  --features std,arena,tracing \
  --require-each \
  --spec arena_tracing
cargo miri test -p rarena-allocator --target "$TARGET" --doc

echo "=== Miri Tree Borrows: Job A (segment surface) ==="
MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-disable-isolation -Zmiri-symbolic-alignment-check -Zmiri-tree-borrows" \
  python3 -B ci/miri_run.py \
    --label "TB Job A (segment)" \
    --package rarena-allocator \
    --target "$TARGET" \
    --no-default-features \
    --features segment,std,allocator_api2 \
    --test-threads 1 \
    --require-each \
    --spec lib \
    --spec segment_v1_miri \
    --spec segment_freelist \
    --spec segment_out_of_memory

echo "=== Miri Tree Borrows: Job B (strict provenance multi-seed ExternalSlice) ==="
MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows" \
  python3 -B ci/miri_run.py \
    --label "TB Job B (ExternalSlice arena)" \
    --package rarena-allocator \
    --target "$TARGET" \
    --seeds 0,1,42 \
    --require-each \
    --spec arena_local:filter=external_slice \
    --spec arena_tlsf:filter=external_slice \
    --spec arena_slab:filter=external_slice \
    --spec arena_composite:filter=external_slice \
    --spec arena_sync:filter=external_slice
MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-disable-isolation -Zmiri-tree-borrows" \
  python3 -B ci/miri_run.py \
    --label "TB Job B (segment_slice)" \
    --package rarena-allocator \
    --target "$TARGET" \
    --features segment \
    --seeds 0,1,42 \
    --require-each \
    --spec segment_slice

echo "=== Miri Tree Borrows: Job C (isolated leak tests) ==="
MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows -Zmiri-ignore-leaks" \
  python3 -B ci/miri_run.py \
    --label "TB Job C (leaks)" \
    --package rarena-allocator \
    --target "$TARGET" \
    --require-each \
    --spec arena_leaks \
    --spec arena_losses
