#!/usr/bin/env bash
set -euo pipefail

TARGET="x86_64-unknown-linux-gnu"

echo "=== AddressSanitizer ==="
export ASAN_OPTIONS="detect_odr_violation=0:detect_leaks=0"
RUSTFLAGS="-Zsanitizer=address" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=address" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_room --test mem_footprint --test mem_zero_on_free --test mem_at_hand --test mem_sync --test mem_threads --test mem_reentry --test mem_tls --test mem_tracing --test mem_leaks --test mem_losses \
  --test offset_uninit_msan --test offset_slice --test offset_freelist --test offset_tracing --test offset_out_of_memory --test offset_pages --test offset_persistence --test offset_v0_compat

echo "=== AddressSanitizer (TLSF + Slab invalidation and redzone hooks + negative controls) ==="
RUSTFLAGS="-Zsanitizer=address --cfg rarena_asan_poison" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" --lib -- mem::
RUSTFLAGS="-Zsanitizer=address --cfg rarena_asan_poison" \
  cargo test -p rarena-allocator --all-features --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_room --test mem_footprint --test mem_zero_on_free --test mem_at_hand --test mem_sync --test mem_threads --test mem_reentry --test mem_tls --test mem_tracing --test mem_leaks --test mem_losses

echo "=== LeakSanitizer ==="
RUSTFLAGS="-Zsanitizer=leak" \
  cargo test -Zbuild-std -p rarena-allocator --release --all-features --target "$TARGET" --lib
RUSTFLAGS="-Zsanitizer=leak" \
  cargo test -Zbuild-std -p rarena-allocator --release --all-features --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_room --test mem_footprint --test mem_zero_on_free --test mem_at_hand --test mem_sync --test mem_threads --test mem_reentry --test mem_tls --test mem_tracing \
  --test offset_uninit_msan --test offset_slice --test offset_freelist --test offset_tracing --test offset_out_of_memory --test offset_pages --test offset_persistence --test offset_v0_compat

echo "=== MemorySanitizer ==="
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --features std,mem,serde,tracing --target "$TARGET" \
  --lib -- mem::
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --features std,mem,serde,tracing --target "$TARGET" \
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_room --test mem_footprint --test mem_zero_on_free --test mem_at_hand --test mem_sync --test mem_threads --test mem_reentry --test mem_tls --test mem_tracing
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --no-default-features --features offset,std,memmap --target "$TARGET" \
  --lib
RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins" \
  cargo test -Zbuild-std -p rarena-allocator --release --no-default-features --features offset,std,memmap --target "$TARGET" \
  --test offset_uninit_msan --test offset_slice --test offset_freelist

echo "=== MemorySanitizer negative control (offset_msan_neg) ==="
msan_log="$(mktemp)"
trap 'rm -f "$msan_log"' EXIT
if RUSTFLAGS="-Zsanitizer=memory -Zsanitizer-memory-track-origins --cfg rarena_msan_neg" \
  cargo test -Zbuild-std -p rarena-allocator --release --no-default-features \
  --features offset,std --target "$TARGET" --test offset_msan_neg > "$msan_log" 2>&1; then
  echo "::error::offset_msan_neg unexpectedly passed without MSan abort!" >&2
  cat "$msan_log" >&2
  exit 1
fi
if ! grep -Fq "MemorySanitizer: use-of-uninitialized-value" "$msan_log"; then
  echo "::error::offset_msan_neg failed without expected MSan diagnostic!" >&2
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
  --test mem_local --test mem_tlsf --test mem_slab --test mem_composite --test mem_room --test mem_footprint --test mem_zero_on_free --test mem_at_hand --test mem_sync --test mem_threads --test mem_reentry --test mem_tls --test mem_tracing \
  --test offset_uninit_msan --test offset_slice --test offset_freelist --test offset_tracing --test offset_out_of_memory --test offset_pages --test offset_persistence --test offset_v0_compat
