#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
out=.lake/pc657
export LEAN_PATH="$out:$LEAN_PATH"
if [[ ! -f "$out/Separator.olean" || ! -f "$out/Joint.olean" ]]; then ./check.sh; fi
lean --version
echo "Checking KernelTable.lean"
lean -j1 -DwarningAsError=true -o "$out/KernelTable.olean" -c "$out/KernelTable.c" KernelTable.lean
leanc -DLEAN_EXPORTING -O3 -shared -fPIC "$out/KernelTable.c" -o "$out/libKernelTable.so"
echo "Checking Certificate.lean with native_decide"
lean -j1 -DwarningAsError=true --plugin="$out/libKernelTable.so" -o "$out/Certificate.olean" Certificate.lean
for name in Tables FiberTable Verified Amplification Renaming Physical Frame Sharp; do
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
