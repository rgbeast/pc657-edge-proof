#!/usr/bin/env bash
# Run from an unpacked PC657-kernel archive.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
source ./lean_env.sh
lean --version | grep -F 'version 4.35.0'
out=$(mktemp -d "$PWD/build.XXXXXXXX")
echo "Build directory $out"
export LEAN_PATH="$out:$LEAN_PATH"
while IFS= read -r module; do
  echo "Checking $module"
  lean -j1 -DwarningAsError=true -o "$out/$module.olean" "$module.lean" | tee "$out/$module.log"
  if [[ $module == EdgeFinal || $module == EdgeWalkFinal ]]; then
    cmp "$module.log" "$out/$module.log"
  fi
done < modules.txt
grep -Fxq "'fiveColorStrongSpatialMixing' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/EdgeFinal.log"
