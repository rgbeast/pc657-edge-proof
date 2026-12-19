"""Build a deterministic local review archive from an explicit allowlist."""
import posixpath
from pathlib import Path
import hashlib
import re
import zipfile
from combine_lean import assemble

files = '''trace/README.md trace/codex.json trace/opencode_session1.json trace/opencode_session2.json
README.md edge_proof.md edge_proof.tex edge_proof.pdf proof.md strip_rates.md
two_rows.md width_limit.md boundary_growth.md literature.md review.md
lean_env.sh log.md edge_certificate.cpp edge_certificate.txt
edge_output.txt check_all_tables.sh table_count.py all_tables_output.txt edge_audit.cpp edge_audit_output.txt edge_review.py
edge_review_output.txt check_edge.sh check_edge_audit.sh paper.sh
check_analytic.sh analytic_output.txt analytic_counts.py sparse_bound.md pair_modules.txt
generate_linked.py generate_frontier.py research/check_linked.sh
check_orbits.sh orbit_output.txt orbit_counts.py generate_pool.py generate_pair.py generate_active.py
check_kernel.sh kernel_output.txt generate_singles.py check_edge_lean.sh check_book.sh check_combined.sh check.sh check_strips.sh
check_certificate.sh check_output.txt lean_output.txt strip_output.txt
edge_lean_output.txt combined_output.txt certificate_output.txt
audit.py audit_output.txt local_check.py strip_certificate.cpp
submission/Solution.lean generate_book.py combine_lean.py make_draft.py
research/README.md research/palette_limit.py research/palette_am.py research/palette_fit.py research/palette_hybrid.py research/palette_panels.txt
research/palette_certificate.py research/generate_palette.py palette_bound.md research/check_active.sh research/gen.cpp research/sample.py research/fit.py
research/child_fit.py research/private321.txt research/oneprivate.py research/private311.txt research/private320.txt research/generate_private.py private_bound.md
research/dual.py research/train.py research/pack.py research/refine.py
'''.split()
modules = '''Solution Transfer Arithmetic Alternatives Amplification Annuli Balance
Certificate Challenge Columns Domino EdgeCombine EdgeCoupling EdgeDelete EdgeMass EdgeCavity EdgeBudget EdgeOrder EdgeCost EdgeBridge EdgeWords EdgeProject EdgeNormalize EdgeFreeze EdgeArity EdgeFactors EdgeLocal EdgeSlots EdgeDiagonal EdgeTriple EdgeShapes EdgeKeys EdgeMasks EdgeCoverage EdgePanels EdgeBook EdgeWitness EdgeStar EdgeArms EdgeSum EdgeCodes EdgeTables EdgePrices EdgeReduction EdgeIndex EdgeFixed EdgeAverage EdgeFinite EdgeRounding EdgeChecks EdgeInteger EdgeIntScore EdgeVerify EdgeEnumerate EdgeSingle EdgeTraverse EdgeMessages EdgeMessageTests EdgeSingles EdgeKernel EdgeExamples
EdgeRelabel EdgeOrbit EdgeCanonical EdgeCompact EdgeCompactKernel EdgePool EdgePools EdgeDictionary
EdgePair EdgePairFast EdgePairZero EdgePair201 EdgePair202 EdgePair203 EdgePair1601 EdgePair1602 EdgePair1603
EdgeCube EdgeOrbitTests EdgeMatrix EdgeLinked EdgeCut EdgeCutTests EdgeRatio EdgeLoss EdgeSparse EdgeFibers EdgeParity EdgeThreeMass EdgeDeviation EdgeTrade EdgeNested EdgeThreeBudget EdgeBoth EdgeAM EdgeAMBound EdgePalTest EdgePalRows EdgePalScore EdgePalRead EdgePalRoute EdgePalBudget EdgePalLink EdgePrivateTest EdgePrivateFreeze EdgePrivateRows EdgePrivateOrder EdgePrivateRead EdgePrivateRoute EdgePrivateBudget EdgePrivateLayout EdgeChildTest EdgeChildFlexible EdgeChildScore EdgeChildLink EdgeChildBudget EdgeChildLayout EdgePrivate321 EdgeDense EdgeFrontier EdgeAnalytic EdgeRemaining EdgeMoments EdgePairSwap EdgePair211 EdgeProgress EdgeDual
EdgeInterval EdgeLists EdgePath EdgePins EdgeScale Envelope FiberTable Frame
Joint KernelTable LayerCost Layers Mixing Overlap Physical Radial Renaming
Repair Separator Sharp Square Suffix Tables TwoRows Verified'''.split()
files += """check_refined.sh refined_output.txt shared_bound.md
research/check_shared.sh research/generate_shared.py research/shared_check.py research/shared_fit.py
research/shared133.txt research/shared223.txt research/shared232.txt research/shared232_223.txt research/shared232_223_133.txt
research/stage_fit.py research/stage_check.py research/stage233.txt research/generate_center.py research/check_center.sh
PC657-kernel.zip clean_build.txt statement_output.txt StatementCheck.lean research/check_statement.sh research/check_statement.py research/statement_controls.py
official-submission/check_output_12h.json official-submission/README.md official-submission/Solution.lean official-submission/check_output.json research/official_single.py
EdgeFinal.lean kernel_result.md kernel_final_output.txt kernel_replay_output.txt check_complete.sh research/recheck_conclusion.sh
EdgeIntrinsic.lean EdgeInfluence.lean EdgeIntrinsicTarget.lean EdgeWalk.lean EdgeSharedClosed.lean EdgeCenterClosed.lean center_closed_output.txt EdgeLayerClosed.lean layer_closed_output.txt research/pack_kernel.py research/kernel_readme.md research/replay_kernel.sh EdgeWalkFinal.lean research/check_intrinsic.sh intrinsic.md intrinsic_output.txt
EdgeSingleClosed.lean research/check_single_closed.sh single_closed_output.txt research/resume_kernel.py research/partial_kernel.py research/check_partial.sh research/hybrid333.py research/generate_hybrid.py research/check_hybrid.sh
research/layer_certificate.py research/layer323.txt research/generate_layers.py research/check_layers.sh research/check_layer_assembly.py
research/wing_blocks.py research/check_wing_blocks.py research/check_wing_import.sh research/wing_work.py research/BenchCube.lean research/BenchWing.lean research/NatRowsSmoke.lean research/CubeSmoke.lean research/check_assembly.py research/link_kernel.sh research/wing_counts.py research/generate_wing.py research/check_wing.sh dense_checks.md
research/retain_fit.py research/check_single.sh research/generate_single.py research/single_shared.py research/single_shared.txt""".split()
refined = """EdgeChildTest EdgeChildFlexible EdgeChildScore EdgeChildLink EdgeChildBudget EdgeChildLayout EdgePrivate321
EdgeSharedTest EdgeSharedParams EdgeSharedArm EdgeSharedRows EdgeSharedOrder EdgeSharedRead EdgeSharedMap EdgeSharedScore EdgeSharedRoute EdgeSharedBudget EdgeSharedLayout
EdgeRetainArm EdgeRetainRows EdgeRetainRead EdgeRetainMap EdgeRetainRoute EdgeRetainBudget
EdgeSingleTest EdgeSingleParams EdgeSingleOrder EdgeSingleRep EdgeSingleLayout EdgeStageScore EdgeStageLink EdgeStageBudget EdgeCenterTest EdgeCenterParams EdgeCenterOrder EdgeCenterRep EdgeCenterLayout EdgeWingSwap EdgeWingOrder EdgeWingTest EdgeWingPrune EdgeWingLive EdgeNatScore EdgeNatBound EdgeNatRows EdgeNatWing EdgeNatCube EdgeCubeWing EdgeNatTimed EdgeCubeRows EdgeCubeTests EdgeWingLayers EdgeWingLayerCount EdgeLayerJensen EdgeLayerMix EdgeLayerTransfer EdgeLayerFixed EdgeWingLayerBound EdgeLayerTest EdgeLayerRight EdgeLayerParams EdgeLayerRelabel EdgeLayerRename EdgeLayerSwap EdgeLayerSound EdgeRefined EdgeKernelTarget EdgeLayerTarget EdgeHybridBound EdgeHybridTest EdgeHybridPerm EdgeHybridSymmetry EdgeHybridSound EdgeHybridTarget EdgeHybridExample""".split()
modules += [m for m in refined if m not in modules]
modules += Path('pair_modules.txt').read_text().split()
files += [m+'.lean' for m in modules]

with zipfile.ZipFile('PC657-kernel.zip') as kernel:
    for key in kernel.namelist():
        name = 'lean/' + key.split('/', 1)[1]
        assert Path(name).read_bytes() == kernel.read(key), name
        files.append(name)

def build():
    from generate_book import generate
    assert Path("EdgeBook.lean").read_text() == generate()
    assert Path('submission/Solution.lean').read_text()==assemble()
    assert len(files)==len(set(files))
    digest=[]
    data={}
    for name in sorted(files):
        path=Path(name)
        assert not path.is_symlink()
        blob=path.read_bytes()
        if path.suffix not in ('.pdf','.zip'):
            content=blob.decode()
            assert not re.search(r'/(home|Users|tmp)/|BEGIN .+PRIVATE[ ]KEY',content),name
            if path.suffix=='.lean' and name!='Challenge.lean':
                assert not re.search(r'\b(?:sorry|admit|axiom)\b',content),name
            if path.suffix=='.md':
                for url in re.findall(r'\]\(([^)]+)\)',content):
                    if not url.startswith('https://'):
                        assert posixpath.normpath(str(path.parent / url.split('#')[0])) in files,(name,url)
        data[name]=blob
        digest.append(hashlib.sha256(blob).hexdigest()+'  '+name+'\n')
    data['SHA256SUMS']=''.join(digest).encode()
    with zipfile.ZipFile('PC657-draft.zip','w') as z:
        for name,blob in data.items():
            entry=zipfile.ZipInfo('PC657/'+name,(2026,12,19,0,0,0))
            entry.external_attr=(0o100755 if name.endswith('.sh') else 0o100644)<<16
            z.writestr(entry,blob,compress_type=zipfile.ZIP_DEFLATED)
    print(len(data),'entries, including checksums')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    build()
