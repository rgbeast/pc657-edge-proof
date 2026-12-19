#!/usr/bin/env bash
# Compile the extension after check_edge_lean.sh has built the reduction.
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
out=.lake/pc657
if [[ ! -f "$out/EdgeVerify.olean" ]]; then
  bash check_edge_lean.sh
fi
python3 generate_book.py --check
python3 generate_singles.py | cmp - EdgeSingles.lean
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
for name in EdgeEnumerate EdgeSingle EdgeTraverse EdgeMessages EdgeSingles EdgeKernel; do
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
lean -j1 -DwarningAsError=true EdgeMessageTests.lean
