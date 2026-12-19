#!/usr/bin/env bash
# Rebuild the color reduction and pair proofs after check_kernel.sh.
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
out=.lake/pc657
if [[ ! -f "$out/EdgeKernel.olean" || ! -f "$out/EdgeMessages.olean" ]]; then
  bash check_kernel.sh
fi
export LEAN_PATH="$out:$LEAN_PATH"
python3 generate_book.py --check
python3 generate_pool.py | cmp - EdgePools.lean
python3 orbit_counts.py
cases=(201 1601 203 202 1603 1602)
for i in "${cases[@]}"; do
  python3 generate_pair.py "$i" | cmp - "EdgePair$i.lean"
done
python3 generate_active.py 211 | cmp - EdgePair211.lean
lean --version
for name in EdgeRelabel EdgeOrbit EdgeCanonical EdgeCompact EdgeCompactKernel EdgePool EdgePools EdgeDictionary EdgePair EdgePairFast EdgeCube EdgePairZero "${cases[@]/#/EdgePair}" EdgeRemaining EdgeMoments EdgePairSwap EdgePair211 EdgeProgress; do
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
lean -j1 -DwarningAsError=true EdgeOrbitTests.lean
