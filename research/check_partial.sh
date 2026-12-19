#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/pc657
export LEAN_PATH="$PWD/.lake/diagonal:$PWD/$out:$PWD/.lake/one-diagonal:$PWD/.lake/center:$PWD/.lake/hybrid:$PWD/.lake/layers:$LEAN_PATH"
python3 research/partial_kernel.py >"$out/EdgePending.lean"
lean -j1 -DwarningAsError=true --root="$out" -o "$out/EdgePending.olean" "$out/EdgePending.lean" | tee "$out/EdgePending.log"
grep -Fxq "'pc657_of_pending' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/EdgePending.log"
