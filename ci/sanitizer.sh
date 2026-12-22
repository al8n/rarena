#!/usr/bin/env bash
set -euo pipefail

TARGET="x86_64-unknown-linux-gnu"

echo "=== AddressSanitizer ==="
export ASAN_OPTIONS="detect_odr_violation=0:detect_leaks=0"
RUSTFLAGS="-Zsanitizer=address" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=address" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_sync --test mem_reentry --test mem_tls --test mem_tracing --test mem_leaks

echo "=== AddressSanitizer (TLSF + Slab invalidation and redzone hooks + negative controls) ==="
RUSTFLAGS="-Zsanitizer=address --cfg rarena_asan_poison" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" --lib -- mem::
RUSTFLAGS="-Zsanitizer=address --cfg rarena_asan_poison" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_sync --test mem_reentry --test mem_tls --test mem_tracing --test mem_leaks

echo "=== LeakSanitizer ==="
RUSTFLAGS="-Zsanitizer=leak" \
  cargo test -Zbuild-std -p rarena-allocator --release --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=leak" \
  cargo test -Zbuild-std -p rarena-allocator --release --all-features --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_sync --test mem_reentry --test mem_tls --test mem_tracing

echo "=== MemorySanitizer ==="
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --features std,mem,serde,tracing --target "$TARGET" \
  --lib -- mem::
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --features std,mem,serde,tracing --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_sync --test mem_reentry --test mem_tls --test mem_tracing
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --no-default-features --features offset,std,memmap --target "$TARGET" \
  --lib

echo "=== ThreadSanitizer ==="
RUSTFLAGS="-Zsanitizer=thread" \
  cargo test -Zbuild-std -p rarena-allocator --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=thread" \
  cargo test -Zbuild-std -p rarena-allocator --all-features --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_sync --test mem_reentry --test mem_tls --test mem_tracing
