#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/one-diagonal
export LEAN_PATH="$PWD/.lake/pc657:$PWD/$out:$LEAN_PATH"
lean -j1 -DwarningAsError=true -o "$out/EdgeSingleClosed.olean" EdgeSingleClosed.lean | tee "$out/EdgeSingleClosed.log"
for decl in OneDiag.budget10322 Refined.after_single; do
  grep -Fxq "'PC000657.Edge.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/EdgeSingleClosed.log"
done
