#!/usr/bin/env bash
set -euo pipefail

TARGET="x86_64-unknown-linux-gnu"

echo "=== AddressSanitizer ==="
export ASAN_OPTIONS="detect_odr_violation=0:detect_leaks=0"
RUSTFLAGS="-Zsanitizer=address" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=address" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" \
  --test arena_local --test arena_tlsf --test arena_slab --test arena_composite --test arena_room --test arena_footprint --test arena_zero_on_free --test arena_at_hand --test arena_sync --test arena_threads --test arena_reentry --test arena_tls --test arena_tracing --test arena_leaks --test arena_losses \
  --test segment_uninit_msan --test segment_slice --test segment_freelist --test segment_tracing --test segment_out_of_memory --test segment_pages --test segment_persistence --test segment_v0_compat

echo "=== AddressSanitizer (TLSF + Slab invalidation and redzone hooks + negative controls) ==="
RUSTFLAGS="-Zsanitizer=address --cfg rarena_asan_poison" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" --lib -- arena::
RUSTFLAGS="-Zsanitizer=address --cfg rarena_asan_poison" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" \
  --test arena_local --test arena_tlsf --test arena_slab --test arena_composite --test arena_room --test arena_footprint --test arena_zero_on_free --test arena_at_hand --test arena_sync --test arena_threads --test arena_reentry --test arena_tls --test arena_tracing --test arena_leaks --test arena_losses

echo "=== LeakSanitizer ==="
RUSTFLAGS="-Zsanitizer=leak" \
  cargo test -Zbuild-std -p rarena-allocator --release --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=leak" \
  cargo test -Zbuild-std -p rarena-allocator --release --all-features --target "$TARGET" \
  --test arena_local --test arena_tlsf --test arena_slab --test arena_composite --test arena_room --test arena_footprint --test arena_zero_on_free --test arena_at_hand --test arena_sync --test arena_threads --test arena_reentry --test arena_tls --test arena_tracing \
  --test segment_uninit_msan --test segment_slice --test segment_freelist --test segment_tracing --test segment_out_of_memory --test segment_pages --test segment_persistence --test segment_v0_compat

echo "=== MemorySanitizer ==="
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --features std,arena,serde,tracing --target "$TARGET" \
  --lib -- arena::
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --features std,arena,serde,tracing --target "$TARGET" \
  --test arena_local --test arena_tlsf --test arena_slab --test arena_composite --test arena_room --test arena_footprint --test arena_zero_on_free --test arena_at_hand --test arena_sync --test arena_threads --test arena_reentry --test arena_tls --test arena_tracing
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --no-default-features --features segment,std,memmap --target "$TARGET" \
  --lib
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --no-default-features --features segment,std,memmap --target "$TARGET" \
  --test segment_uninit_msan --test segment_slice --test segment_freelist

echo "=== MemorySanitizer negative control (segment_msan_neg) ==="
msan_log="$(mktemp)"
trap 'rm -f "$msan_log"' EXIT
if RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins --cfg rarena_msan_neg" \
  cargo test -Zbuild-std -p rarena-allocator --release --no-default-features \
  --features segment,std --target "$TARGET" --test segment_msan_neg > "$msan_log" 2>&1; then
  echo "::error::segment_msan_neg unexpectedly passed without MSan abort!" >&2
  cat "$msan_log" >&2
  exit 1
fi
if ! grep -Fq "MemorySanitizer: use-of-uninitialized-value" "$msan_log"; then
  echo "::error::segment_msan_neg failed without expected MSan diagnostic!" >&2
  cat "$msan_log" >&2
  exit 1
fi
echo "MSan negative control aborted with use-of-uninitialized-value as required."

echo "=== ThreadSanitizer ==="
# It forgets an address when it sees the C library map or unmap it. `rustix` calls the system itself, and then
# two threads whose arenas lay at the same address, one after the other, look like a race.
RUSTFLAGS="-Zsanitizer=thread --cfg rustix_use_libc" \
  cargo test -Zbuild-std -p rarena-allocator --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=thread --cfg rustix_use_libc" \
  cargo test -Zbuild-std -p rarena-allocator --all-features --target "$TARGET" \
  --test arena_local --test arena_tlsf --test arena_slab --test arena_composite --test arena_room --test arena_footprint --test arena_zero_on_free --test arena_at_hand --test arena_sync --test arena_threads --test arena_reentry --test arena_tls --test arena_tracing \
  --test segment_uninit_msan --test segment_slice --test segment_freelist --test segment_tracing --test segment_out_of_memory --test segment_pages --test segment_persistence --test segment_v0_compat
