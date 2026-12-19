#!/usr/bin/env bash
# Check the reduction including experimental certificates as explicit hypotheses.
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
out=.lake/pc657
if [[ ! -f "$out/EdgeAnalytic.olean" ]]; then bash check_analytic.sh; fi
export LEAN_PATH="$PWD/$out:$LEAN_PATH"
python3 research/generate_private.py 321 | cmp - EdgePrivate321.lean
python3 research/generate_shared.py params | cmp - EdgeSharedParams.lean
python3 research/generate_single.py params | cmp - EdgeSingleParams.lean
python3 research/generate_center.py params | cmp - EdgeCenterParams.lean
python3 research/generate_layers.py params | cmp - EdgeLayerParams.lean
for name in EdgeChildTest EdgeChildFlexible EdgeChildScore EdgeChildLink EdgeChildBudget EdgeChildLayout \
 EdgeSharedTest EdgeSharedParams EdgeSharedArm EdgeSharedRows EdgeSharedOrder EdgeSharedRead EdgeSharedMap EdgeSharedScore EdgeSharedRoute EdgeSharedBudget EdgeSharedLayout \
 EdgeRetainArm EdgeRetainRows EdgeRetainRead EdgeRetainMap EdgeRetainRoute EdgeRetainBudget \
 EdgeSingleTest EdgeSingleParams EdgeSingleOrder EdgeSingleRep EdgeSingleLayout EdgeStageScore EdgeStageLink EdgeStageBudget EdgeCenterTest EdgeCenterParams EdgeCenterOrder EdgeCenterRep EdgeCenterLayout EdgeWingSwap EdgeWingOrder EdgeWingTest EdgeWingPrune EdgeWingLive EdgeNatScore EdgeNatBound EdgeNatRows EdgeNatWing EdgeNatCube EdgeCubeWing EdgeNatTimed EdgeCubeRows EdgeCubeTests EdgeWingLayers EdgeWingLayerCount EdgeLayerJensen EdgeLayerMix EdgeLayerTransfer EdgeLayerFixed EdgeWingLayerBound EdgeLayerTest EdgeLayerRight EdgeLayerParams EdgeLayerRelabel EdgeLayerRename EdgeLayerSwap EdgeLayerSound EdgeRefined EdgeKernelTarget EdgeLayerTarget EdgeHybridBound EdgeHybridTest EdgeHybridPerm EdgeHybridSymmetry EdgeHybridSound EdgeHybridTarget EdgeHybridExample; do
  echo "Checking $name.lean"
  lean -j1 -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
# Replay the combination tactics using each generated block type as a hypothesis.
python3 research/check_assembly.py > "$out/SlabTypes.lean"
lean -j1 -DwarningAsError=true "$out/SlabTypes.lean"
python3 research/check_layer_assembly.py > "$out/LayerTypes.lean"
lean -j1 -DwarningAsError=true "$out/LayerTypes.lean"
bash research/check_hybrid.sh types
