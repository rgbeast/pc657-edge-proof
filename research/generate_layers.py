"""Generate the twenty-layer certificate for degree profile (3,2,3)."""
from pathlib import Path
import sys

pairs=[i for i in range(32) if i.bit_count()==2]
triples=[i for i in range(32) if i.bit_count()==3]
masks=pairs+triples
centers=sorted(sum(16**j for j in range(5) if j!=i) for i in range(5))

def ordered(r,b):
    x,y,z=[2*((r>>i)&1)+((b>>i)&1) for i in range(2,5)]
    return x>=y>=z

rights=[(r,b) for r in masks for b in triples if ordered(r,b)]
assert len(rights)==50
slabs=sorted(set(r for r,b in rights))
arg=sys.argv[1]
print('module')
if arg=='params':
    print('public import EdgeLayerRight')
elif arg=='all':
    for r in slabs:print('public import EdgeLayerR'+str(r))
else:
    assert int(arg) in slabs
    print('public import EdgeLayerParams')
print('''@[expose] public section
namespace PC000657.Edge.Wing.Layers.Run
open Private (M)
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false''')

def combine(name,goal,items,ty,expr,rules):
    print(f'theorem {name} : {goal} = true := by')
    print('  change (['+','.join(map(str,items))+'] : List '+ty+').all ('+expr+') = true')
    print('  simp only [List.all_cons,List.all_nil,'+','.join(rules)+',Bool.true_and]')

if arg=='params':
    data=Path('research/layer323.txt').read_text().splitlines()
    assert list(map(int,data[0].split()))==[170]*9
    print('def bs : List Panel := [\n  '+',\n  '.join('⟨'+','.join(t.split())+'⟩' for t in data[1:])+']')
    print('theorem covered : chain 0 bs = true := by decide +kernel')
    result='covered'
elif arg=='all':
    combine('complete','reduced bs',rights,'(M × M)','piece bs',[f'p{r}_{b}' for r,b in rights])
    result='verified'
    print('theorem verified : check bs = true := reduced_sound complete')
else:
    r=int(arg)
    for _,b in [p for p in rights if p[0]==r]:
        for y in centers:
            expr=f'test bs {r} {b} {y}'
            for l in masks:
                print(f'theorem x{r}_{b}_{y}_{l} : Private.triples.all ({expr} {l}) = true := by decide +kernel')
            combine(f'y{r}_{b}_{y}',f'masks.all (fun l => Private.triples.all ({expr} l))',
                    masks,'M',f'fun l => Private.triples.all ({expr} l)',[f'x{r}_{b}_{y}_{l}' for l in masks])
        result=f'p{r}_{b}'
        combine(result,f'piece bs ({r},{b})',centers,'ℕ',
                f'fun y => masks.all fun l => Private.triples.all (test bs {r} {b} y l)',
                [f'y{r}_{b}_{y}' for y in centers])
print('end PC000657.Edge.Wing.Layers.Run')
print('#print axioms PC000657.Edge.Wing.Layers.Run.'+result)
