#!/usr/bin/env bash
# SPIKE: links the no-panic proofs with today's arenas, then with the composite in their place.
set -uo pipefail
shim=no-panic-shims/src/bin/shim_ok.rs
out="$RUNNER_TEMP/proofs"
mkdir -p "$out"
summary=""
for name in today composite; do
  if [ "$name" = composite ]; then python3 ci/spike/swap.py "$shim" SYNC INNER; fi
  for features in default tracing; do
    flag=(); [ "$features" = tracing ] && flag=(--features tracing)
    touch "$shim"
    start=$(date +%s)
    cargo rustc --release -p no-panic-shims --bin shim_ok "${flag[@]}" -- --emit=llvm-ir > "$out/build.txt" 2>&1
    code=$?
    seconds=$(( $(date +%s) - start ))
    failed=$(grep -oE 'detected panic in function `[a-z_]+`' "$out/build.txt" | sort -u | wc -l)
    summary+="$name, $features: exit $code, $failed proofs fail, $seconds s"$'\n'
    if [ "$code" != 0 ]; then
      echo "=================== $name, $features"
      grep -oE 'detected panic in function `[a-z_]+`' "$out/build.txt" | sort -u
      grep -E -A12 '^error' "$out/build.txt" | head -120
    fi
    if [ "$features" = default ]; then
      ll=$(find target -name '*.ll' -size +10k -printf '%T@ %p\n' | sort -n | tail -1 | cut -d' ' -f2-)
      [ -n "$ll" ] && python3 ci/spike/unwind.py "$ll" | tail -40
      [ "$code" = 0 ] && { target/release/shim_ok; echo "$name: the binary ran, exit $?"; }
    fi
  done
done
printf '\n=== PROOFS\n%s' "$summary"
