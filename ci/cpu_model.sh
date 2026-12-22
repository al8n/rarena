#!/usr/bin/env bash
# Prints the model of the CPU. Hosted runners differ, and a timing says nothing without it.
set -euo pipefail

if [ "$(uname)" = "Darwin" ]; then
  model="$(sysctl -n machdep.cpu.brand_string || true)"
else
  model="$(lscpu | sed -n 's/^[[:space:]]*Model name:[[:space:]]*//p' | head -n 1 || true)"
fi
echo "${model:-unknown}"
