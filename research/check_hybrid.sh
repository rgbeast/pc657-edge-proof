#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/hybrid
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/.lake/pc657:$LEAN_PATH"
if (( $# == 0 )); then
  mapfile -t pairs < <(python3 research/generate_hybrid.py list)
  [[ ${#pairs[@]} == 50 ]]
  set -- "${pairs[@]}" all
fi
for id in "$@"; do
  case "$id" in
    all) name=EdgeHybridAll ;;
    types) name=HybridTypes ;;
    *) [[ $id =~ ^[0-9]+_[0-9]+$ ]]; name=EdgeHybridP$id ;;
  esac
  python3 research/generate_hybrid.py "$id" >"$out/$name.lean"
  echo "Checking $name"
  lean -j1 -DwarningAsError=true --root="$out" -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1 || { head -25 "$out/$name.log"; exit 1; }
  tail -1 "$out/$name.log"
done
