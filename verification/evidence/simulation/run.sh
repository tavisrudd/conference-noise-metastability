#!/usr/bin/env bash
# Regenerate the illustrative switching data (deterministic given the seeds).
# Usage: ./run.sh [all|trace|figure]. Heavy: the smallest epsilon takes about 1.5 h on 12 cores.
set -euo pipefail
cd "$(dirname "$0")"
TARGET=${CARGO_TARGET_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/noise-six-sim-target}
B="$TARGET/release/noise-six-sim"
mode=${1:-all}
if [[ $mode != figure ]]; then
  cargo build --release --locked --target-dir "$TARGET"
fi
if [[ $mode == all ]]; then
  for eps in 0.01 0.005 0.0025 0.00125 0.000625 0.0003125; do
    RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-12} "$B" --eps "$eps" --h 0.005 --replicas 12 \
      --u-len 600 --u-burn 5 --seed 20261210 > "data/eps-$eps.json"
  done
fi
if [[ $mode == all || $mode == trace ]]; then
  "$B" --eps 0.0025 --h 0.005 --replicas 1 --u-len 30 --u-burn 5 --seed 20261210 \
    --trace-out data/trace/eps-0.0025-replica0.tsv > /dev/null
fi
uv run --no-project --with 'matplotlib==3.10.*' --with 'numpy>=2,<3' python -I figure.py data ../../../figures/switching.pdf summary.json
