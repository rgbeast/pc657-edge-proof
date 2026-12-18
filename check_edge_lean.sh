#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
python3 generate_book.py --check
lean --version
out=.lake/pc657
mkdir -p "$out"
export LEAN_PATH="$out:$LEAN_PATH"
for name in Solution Repair EdgeDual EdgeLists EdgeInterval EdgeScale EdgeCoupling EdgePath EdgeCombine EdgePins EdgeDelete EdgeMass EdgeCavity EdgeBudget EdgeOrder EdgeCost EdgeBridge EdgeWords EdgeProject EdgeNormalize EdgeFreeze EdgeArity EdgeFactors EdgeLocal EdgeSlots EdgeDiagonal EdgeTriple EdgeShapes EdgeKeys EdgeMasks EdgeCoverage EdgePanels EdgeBook EdgeWitness EdgeStar EdgeArms EdgeSum EdgeCodes EdgeTables EdgePrices EdgeReduction EdgeIndex EdgeFixed EdgeAverage EdgeFinite EdgeRounding EdgeChecks EdgeInteger EdgeIntScore EdgeVerify; do
  echo "Checking $name.lean"
  lean -j"${LEAN_JOBS:-2}" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
