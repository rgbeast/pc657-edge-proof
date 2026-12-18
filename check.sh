#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
lean --version
out=.lake/pc657
mkdir -p "$out"
export LEAN_PATH="$out:$LEAN_PATH"
for name in Transfer Solution Repair Mixing Balance Alternatives Envelope Suffix Domino Columns TwoRows Layers Arithmetic Joint Annuli Radial Overlap LayerCost Separator Square; do
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
