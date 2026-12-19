#!/usr/bin/env bash
# After check_refined.sh. The second mode requires both completed diagonal families.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/intrinsic
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/.lake/diagonal:$PWD/.lake/pc657:$PWD/.lake/one-diagonal:$PWD/.lake/center:$PWD/.lake/hybrid:$PWD/.lake/layers:$LEAN_PATH"
case "${1:-base}" in
  base) modules=(EdgeIntrinsic EdgeInfluence EdgeIntrinsicTarget EdgeWalk) ;;
  shared) modules=(EdgeSharedClosed) ;;
  center) modules=(EdgeCenterClosed) ;;
  layers) modules=(EdgeLayerClosed) ;;
  final) modules=(EdgeWalkFinal) ;;
  *) echo 'Use base, shared, center, layers or final' >&2; exit 1 ;;
esac
for name in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean" | tee "$out/$name.log"
  test -s "$out/$name.log"
  if grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$name.log"; then exit 1; fi
done
