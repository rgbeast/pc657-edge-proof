#!/usr/bin/env bash
# Verify the analytic reduction and every additional entry in pair_modules.txt.
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
out=.lake/pc657
if [[ ! -f "$out/EdgeProgress.olean" ]]; then
  bash check_orbits.sh
fi
export LEAN_PATH="$out:$LEAN_PATH"
python3 generate_book.py --check
mapfile -t additional <pair_modules.txt
for name in "${additional[@]}"; do
  case "$name" in
    EdgePair*) python3 generate_active.py "${name#EdgePair}" | cmp - "$name.lean" ;;
    EdgeLinked*) python3 generate_linked.py "${name#EdgeLinked}" | cmp - "$name.lean" ;;
    *) echo "Unexpected module $name" >&2; exit 1;;
  esac
done
python3 generate_frontier.py | cmp - EdgeFrontier.lean
python3 research/generate_palette.py | cmp - EdgePalTest.lean
for d in 321; do python3 research/generate_private.py "$d" | cmp - "EdgePrivate$d.lean"; done
lean --version
for name in EdgeMatrix EdgeLinked EdgeCut EdgeRatio EdgeLoss EdgeSparse EdgeFibers EdgeParity EdgeThreeMass EdgeDeviation EdgeTrade EdgeNested EdgeThreeBudget EdgeBoth EdgeAM EdgeAMBound EdgePalTest EdgePalRows EdgePalScore EdgePalRead EdgePalRoute EdgePalBudget EdgePalLink EdgePrivateTest EdgePrivateFreeze EdgePrivateRows EdgePrivateOrder EdgePrivateRead EdgePrivateRoute EdgePrivateBudget EdgePrivateLayout EdgeChildTest EdgeChildFlexible EdgeChildScore EdgeChildLink EdgeChildBudget EdgeChildLayout EdgePrivate321 EdgeDense "${additional[@]}" EdgeFrontier EdgeAnalytic; do
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
lean -j1 -DwarningAsError=true EdgeCutTests.lean
