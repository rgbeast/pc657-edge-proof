#!/usr/bin/env bash
# Build selected pieces after check_refined.sh. With no arguments check all.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/center
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/.lake/pc657:$LEAN_PATH"
python3 research/generate_center.py params | cmp - EdgeCenterParams.lean
if (( $# == 0 )); then
  set -- 11 19 21 22 25 26 28 7 13 14 all
fi
for id in "$@"; do
  case "$id" in
    all) name=EdgeCenterAll ;;
    7|11|13|14|19|21|22|25|26|28) name=EdgeCenter$id ;;
    *) echo "Unknown mask $id" >&2; exit 1 ;;
  esac
  python3 research/generate_center.py "$id" > "$out/$name.lean"
  echo "Checking $name"
  lean -j1 -DwarningAsError=true --root="$out" -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1 || { head -25 "$out/$name.log"; exit 1; }
  tail -1 "$out/$name.log"
done
