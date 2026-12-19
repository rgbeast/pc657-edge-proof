#!/usr/bin/env bash
# Generate and check additional linked pairs outside the current proof frontier.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/linked
mkdir -p "$out"
export LEAN_PATH="$PWD/.lake/pc657:$LEAN_PATH"
if (( $# == 0 )); then
  set -- 1611 212 213 1612 1613 222 223 233 1622 1623 1633
fi
for id in "$@"; do
  [[ "$id" =~ ^(16|2)[123][123]$ ]]
  module=EdgeLinked$id
  python3 generate_linked.py "$id" >"$out/$module.lean"
  echo "Checking $module.lean"
  if (cd "$out"; lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean") >"$out/$module.log" 2>&1; then
    grep -F "PC000657.Edge.Linked.linked$id' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$module.log"
  else
    head -25 "$out/$module.log"
    exit 1
  fi
done
