"""Generate a single restartable slab, or the theorem combining all slabs."""
from pathlib import Path
import sys
T=[x for x in range(32) if x.bit_count()==3]
Q=[x for x in range(32) if x.bit_count()==2]
arg=sys.argv[1]
direct=sys.argv[2:]==['--direct']
assert direct or len(sys.argv)==2
data=Path('research/stage233.txt').read_text().splitlines()
print('module')
if arg=='params':
    print('public import EdgeCenterTest')
elif arg=='all':
    for l in T: print('public import EdgeCenter'+str(l))
else:
    assert int(arg) in T
    print('public import EdgeCenterParams')
    if not direct: print('public import EdgeCubeTests')
    method='decide +kernel' if direct else 'apply NatCube.center_sound (a := {a}) (by decide); decide +kernel'
print('''@[expose] public section
namespace PC000657.Edge.Center.Run
open Private (triples M)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option Elab.async false''')
def combine(name,items,expr,rules):
    print('theorem '+name+' : '+('Private.triples' if items==T else 'Private.pairs')+'.all ('+expr+') = true := by')
    print('  change (['+','.join(map(str,items))+'] : List M).all ('+expr+') = true')
    print('  simp only [List.all_cons,List.all_nil,'+','.join(rules)+',Bool.true_and]')
if arg=='params':
    u=data[0].split()
    assert len(u)==9
    print('def U : Timed.Rates := !['+', '.join('fun j => if j = 0 then '+x+' else if j = 1 then '+y+' else '+z for x,y,z in zip(u[::3],u[1::3],u[2::3]))+']')
    print('def bs : List Panel := [\n  '+',\n  '.join('⟨'+','.join(x.split())+'⟩' for x in data[1:])+']')
    result='covered'
    print('theorem covered : chain 0 bs = true := by decide +kernel')
elif arg=='all':
    result='verified'
    combine('complete',T,'fun l => Private.pairs.all fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs l t r a)',[f'slab{l}' for l in T])
    print('theorem verified : check U bs = true := complete')
else:
    l=int(arg)
    result=f'slab{l}'
    for t in Q:
        for r in T:
            for a in T:
                print(f'theorem x{l}_{t}_{r}_{a} : Private.triples.all (test U bs {l} {t} {r} {a}) = true := by {method.format(a=a)}')
            combine(f'y{l}_{t}_{r}',T,f'fun a => Private.triples.all (test U bs {l} {t} {r} a)',[f'x{l}_{t}_{r}_{a}' for a in T])
        combine(f'z{l}_{t}',T,f'fun r => Private.triples.all fun a => Private.triples.all (test U bs {l} {t} r a)',[f'y{l}_{t}_{r}' for r in T])
    combine(result,Q,f'fun t => Private.triples.all fun r => Private.triples.all fun a => Private.triples.all (test U bs {l} t r a)',[f'z{l}_{t}' for t in Q])
print('end PC000657.Edge.Center.Run')
print('#print axioms PC000657.Edge.Center.Run.'+result)
