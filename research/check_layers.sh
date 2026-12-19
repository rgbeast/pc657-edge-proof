#!/usr/bin/env bash
# Run after check_refined.sh. Pass masks to check selected pieces only.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/layers
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/.lake/pc657:$LEAN_PATH"
python3 research/generate_layers.py params | cmp - EdgeLayerParams.lean
if (( $# == 0 )); then
  set -- 28 3 12 5 13 6 14 7 all
fi
for r in "$@"; do
  case "$r" in
    all) name=EdgeLayerAll ;;
    3|5|6|7|12|13|14|28) name=EdgeLayerR$r ;;
    *) echo "Unknown right mask $r" >&2; exit 1 ;;
  esac
  python3 research/generate_layers.py "$r" > "$out/$name.lean"
  echo "Checking $name"
  lean -j1 -DwarningAsError=true --root="$out" -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1 || { head -25 "$out/$name.log"; exit 1; }
  tail -1 "$out/$name.log"
done
