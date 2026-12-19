#!/usr/bin/env bash
# Build additional free pairs separately from the current proof frontier.
# Run after check_orbits.sh. The optional arguments are entry suffixes.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/active
mkdir -p "$out"
export LEAN_PATH=".lake/pc657:$LEAN_PATH"
if (( $# == 0 )); then
  set -- 213 212 1611 233 222 223 1613 1612 1622 1623 1633
fi
for id in "$@"; do
  [[ "$id" =~ ^(16|2)[123][123]$ ]]
  module=EdgePair$id
  python3 generate_active.py "$id" >"$out/$module.lean"
  echo "Checking $module.lean"
  if (cd "$out"; export LEAN_PATH="$(cd ../pc657 && pwd):${LEAN_PATH#*:}"
      lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean") >"$out/$module.log" 2>&1; then
    grep -F "PC000657.Edge.Pair.p$id' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$module.log"
  else
    head -25 "$out/$module.log"
    exit 1
  fi
done
