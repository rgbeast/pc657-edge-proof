"""Emit an independently checkable part of the 10322 kernel certificate."""
from pathlib import Path
import sys
T=[x for x in range(32) if x.bit_count()==3]
Q=[x for x in range(32) if x.bit_count()==4]
P=[x for x in range(32) if x.bit_count()==2]
arg=sys.argv[1]
direct=sys.argv[2:]==['--direct']
assert direct or len(sys.argv)==2
data=Path('research/single_shared.txt').read_text().splitlines()
print('module')
if arg=='params':
    print('public import EdgeSingleTest')
elif arg=='all':
    for l in Q: print('public import EdgeSingle'+str(l))
else:
    assert int(arg) in Q
    print('public import EdgeSingleParams')
    if not direct: print('public import EdgeCubeTests')
    method='decide +kernel' if direct else 'apply NatCube.single_sound (a := {a}) (by decide); decide +kernel'
print('''@[expose] public section
namespace PC000657.Edge.OneDiag.Run
open Private (M)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option Elab.async false''')
def combine(name,items,expr,rules):
    label='Private.triples' if items==T else 'Private.pairs' if items==P else 'Shared.fours'
    print('theorem '+name+' : '+label+'.all ('+expr+') = true := by')
    print('  change (['+','.join(map(str,items))+'] : List M).all ('+expr+') = true')
    print('  simp only [List.all_cons,List.all_nil,'+','.join(rules)+',Bool.true_and]')
if arg=='params':
    print('def U : ℕ :=',int(data[0]))
    print('def bs : List Panel := [\n  '+',\n  '.join('⟨'+','.join(x.split())+'⟩' for x in data[1:])+']')
    result='covered'
    print('theorem covered : chain 0 bs = true := by decide +kernel')
elif arg=='all':
    result='verified'
    combine('complete',Q,'fun l => Private.triples.all fun t => Private.pairs.all fun r => Private.triples.all fun a => Private.pairs.all (test U bs l t r a)',[f'slab{l}' for l in Q])
    print('theorem verified : check U bs = true := complete')
else:
    l=int(arg)
    result=f'slab{l}'
    for t in T:
        for r in P:
            for a in T:
                print(f'theorem x{l}_{t}_{r}_{a} : Private.pairs.all (test U bs {l} {t} {r} {a}) = true := by {method.format(a=a)}')
            combine(f'y{l}_{t}_{r}',T,f'fun a => Private.pairs.all (test U bs {l} {t} {r} a)',[f'x{l}_{t}_{r}_{a}' for a in T])
        combine(f'z{l}_{t}',P,f'fun r => Private.triples.all fun a => Private.pairs.all (test U bs {l} {t} r a)',[f'y{l}_{t}_{r}' for r in P])
    combine(result,T,f'fun t => Private.pairs.all fun r => Private.triples.all fun a => Private.pairs.all (test U bs {l} t r a)',[f'z{l}_{t}' for t in T])
print('end PC000657.Edge.OneDiag.Run')
print('#print axioms PC000657.Edge.OneDiag.Run.'+result)
