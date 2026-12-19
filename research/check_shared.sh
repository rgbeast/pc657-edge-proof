#!/usr/bin/env bash
# Check selected pieces of the two-diagonal certificate after check_refined.sh.
# With no arguments build all ten pieces and combine them.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/diagonal
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/.lake/pc657:$LEAN_PATH"
verify_shared_module() {
  local name=$1 path=$2
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true --root="$(dirname "$path")" -o "$out/$name.olean" "$path" >"$out/$name.log" 2>&1 ||
    { head -30 "$out/$name.log"; return 1; }
  cat "$out/$name.log"
}
for name in EdgeSharedTest EdgeSharedArm EdgeSharedRows EdgeSharedOrder EdgeSharedRead EdgeSharedMap EdgeSharedScore EdgeSharedRoute EdgeSharedBudget EdgeSharedLayout; do
  verify_shared_module "$name" "$name.lean"
done
python3 research/generate_shared.py params | cmp - EdgeSharedParams.lean
verify_shared_module EdgeSharedParams EdgeSharedParams.lean
if (( $# == 0 )); then
  set -- 7 11 13 14 19 21 22 25 26 28 all
fi
for id in "$@"; do
  case "$id" in
    all) name=EdgeSharedAll ;;
    7|11|13|14|19|21|22|25|26|28) name=EdgeShared$id ;;
    *) echo "Unknown mask $id" >&2; exit 1 ;;
  esac
  python3 research/generate_shared.py "$id" >"$out/$name.lean"
  verify_shared_module "$name" "$out/$name.lean"
done
