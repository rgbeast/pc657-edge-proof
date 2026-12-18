"""Build a deterministic local review archive from an explicit allowlist."""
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
check_edge_lean.sh check_book.sh check_combined.sh check.sh check_strips.sh
check_certificate.sh check_output.txt lean_output.txt strip_output.txt
edge_lean_output.txt combined_output.txt certificate_output.txt
audit.py audit_output.txt local_check.py strip_certificate.cpp
submission/Solution.lean generate_book.py combine_lean.py make_draft.py
research/README.md research/gen.cpp research/sample.py research/fit.py
research/dual.py research/train.py research/pack.py research/refine.py
'''.split()
modules = '''Solution Transfer Arithmetic Alternatives Amplification Annuli Balance
Certificate Challenge Columns Domino EdgeCombine EdgeCoupling EdgeDelete EdgeMass EdgeCavity EdgeBudget EdgeOrder EdgeCost EdgeBridge EdgeWords EdgeProject EdgeNormalize EdgeFreeze EdgeArity EdgeFactors EdgeLocal EdgeSlots EdgeDiagonal EdgeTriple EdgeShapes EdgeKeys EdgeMasks EdgeCoverage EdgePanels EdgeBook EdgeWitness EdgeStar EdgeArms EdgeSum EdgeCodes EdgeTables EdgePrices EdgeReduction EdgeIndex EdgeFixed EdgeAverage EdgeFinite EdgeRounding EdgeChecks EdgeInteger EdgeIntScore EdgeVerify EdgeExamples EdgeDual
EdgeInterval EdgeLists EdgePath EdgePins EdgeScale Envelope FiberTable Frame
Joint KernelTable LayerCost Layers Mixing Overlap Physical Radial Renaming
Repair Separator Sharp Square Suffix Tables TwoRows Verified'''.split()
files += [m+'.lean' for m in modules]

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
        if path.suffix!='.pdf':
            content=blob.decode()
            assert not re.search(r'/(home|Users|tmp)/|BEGIN .+PRIVATE[ ]KEY',content),name
            if path.suffix=='.lean' and name!='Challenge.lean':
                assert not re.search(r'\b(?:sorry|admit|axiom)\b',content),name
            if path.suffix=='.md':
                for url in re.findall(r'\]\(([^)]+)\)',content):
                    if not url.startswith('https://'):
                        assert url.split('#')[0] in files,(name,url)
        data[name]=blob
        digest.append(hashlib.sha256(blob).hexdigest()+'  '+name+'\n')
    data['SHA256SUMS']=''.join(digest).encode()
    with zipfile.ZipFile('PC657-draft.zip','w') as z:
        for name,blob in data.items():
            entry=zipfile.ZipInfo('PC657/'+name,(2026,12,18,0,0,0))
            entry.external_attr=(0o100755 if name.endswith('.sh') else 0o100644)<<16
            z.writestr(entry,blob,compress_type=zipfile.ZIP_DEFLATED)
    print(len(data),'entries, including checksums')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    build()
