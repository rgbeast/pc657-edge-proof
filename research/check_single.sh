#!/usr/bin/env bash
# Run after check_refined.sh. Use arguments for individual masks.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/one-diagonal
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/.lake/pc657:$LEAN_PATH"
verify_single_module() {
  local name=$1 path=$2
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true --root="$(dirname "$path")" -o "$out/$name.olean" "$path" >"$out/$name.log" 2>&1 ||
    { head -30 "$out/$name.log"; return 1; }
  cat "$out/$name.log"
}
for name in EdgeSharedTest EdgeSharedArm EdgeSharedRows EdgeSharedOrder EdgeRetainArm EdgeRetainRows EdgeRetainRead EdgeRetainMap EdgeRetainRoute EdgeRetainBudget EdgeSingleTest EdgeSingleOrder EdgeSingleRep EdgeSingleLayout; do
  verify_single_module "$name" "$name.lean"
done
python3 research/generate_single.py params | cmp - EdgeSingleParams.lean
verify_single_module EdgeSingleParams EdgeSingleParams.lean
if (( $# == 0 )); then
  set -- 23 27 29 30 15 all
fi
for id in "$@"; do
  case "$id" in
    all) name=EdgeSingleAll ;;
    15|23|27|29|30) name=EdgeSingle$id ;;
    *) echo "Unknown mask $id" >&2; exit 1 ;;
  esac
  python3 research/generate_single.py "$id" >"$out/$name.lean"
  verify_single_module "$name" "$out/$name.lean"
done
