"""Produce a self-contained partial formalization for the checker directory."""
from pathlib import Path
import sys

def assemble():
    names='Solution Repair EdgeDual EdgeLists EdgeInterval EdgeScale EdgeCoupling EdgePath EdgeCombine EdgePins EdgeDelete EdgeMass EdgeCavity EdgeBudget EdgeOrder EdgeCost EdgeBridge EdgeWords EdgeProject EdgeNormalize EdgeFreeze EdgeArity EdgeFactors EdgeLocal EdgeSlots EdgeDiagonal EdgeTriple EdgeShapes EdgeKeys EdgeMasks EdgeCoverage EdgePanels EdgeBook EdgeWitness EdgeStar EdgeArms EdgeSum EdgeCodes EdgeTables EdgePrices EdgeReduction EdgeIndex EdgeFixed EdgeAverage EdgeFinite EdgeRounding EdgeChecks EdgeInteger EdgeIntScore EdgeVerify'.split()
    imports=[]
    content=[]
    for name in names:
        text=Path(name+'.lean').read_text()
        head,body=text.split('@[expose] public section',1)
        for line in head.splitlines():
            if line.startswith('public import Mathlib') and line not in imports:
                imports.append(line)
        if name=='Repair':
            body+='\nend PC000657.Strip\n'
        content.append('-- '+name+'.lean\n'+body)
    return '\n'.join(['module',*imports,'@[expose] public section',
        '-- PC-657. Partial formalization. The local comparison remains a hypothesis.',
        '-- GigaChat 4 708B (cloud.ru) and OpenAI Codex GPT-6. See README for roles.',
        *content])

if __name__=='__main__':
    target=Path(sys.argv[1])/'Solution.lean'
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(assemble())
