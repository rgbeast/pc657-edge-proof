#!/usr/bin/env bash
# Run after the five certificate builds. Do not import the challenge stub.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/pc657
export LEAN_PATH="$PWD/.lake/diagonal:$PWD/$out:$PWD/.lake/one-diagonal:$PWD/.lake/center:$PWD/.lake/hybrid:$PWD/.lake/layers:$LEAN_PATH"
python3 - <<'PY'
from pathlib import Path
decl = Path('Challenge.lean').read_text().split('open PC000657 in\ntheorem fiveColorStrongSpatialMixing :')
assert len(decl) == 2
statement = decl[1].rstrip().removesuffix(' := by sorry')
assert statement.strip().startswith('∃ C c') and 'sorry' not in statement
assert statement + ' :=' in Path('EdgeHybridTarget.lean').read_text()
Path('.lake/pc657/EdgeFinal.lean').write_text('''module
public import EdgeHybridTarget
public import EdgeSharedAll
public import EdgeSingleAll
public import EdgeCenterAll
public import EdgeLayerAll
public import EdgeHybridAll
@[expose] public section
open PC000657 PC000657.Edge in
theorem fiveColorStrongSpatialMixing :''' + statement + ''' :=
  Refined.hybrid_target Shared.Run.verified OneDiag.Run.verified Center.Run.verified
    Wing.Layers.Run.verified Wing.Layers.Hybrid.Run.verified

#print axioms fiveColorStrongSpatialMixing
''')
PY
cmp EdgeFinal.lean "$out/EdgeFinal.lean"
missing=0
for module in diagonal/EdgeSharedAll one-diagonal/EdgeSingleAll center/EdgeCenterAll layers/EdgeLayerAll hybrid/EdgeHybridAll; do
  if [[ ! -s .lake/$module.olean ]]; then
    echo "Missing $module.olean" >&2
    missing=1
  fi
done
(( missing == 0 )) || exit 1
lean -j1 -DwarningAsError=true --root="$out" -o "$out/EdgeFinal.olean" "$out/EdgeFinal.lean" | tee "$out/EdgeFinal.log"
grep -Fxq "'fiveColorStrongSpatialMixing' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/EdgeFinal.log"
