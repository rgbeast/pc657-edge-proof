"""Split the hybrid certificate by the 50 ordered right mask pairs."""
from itertools import combinations
import sys

pairs = [i for i in range(32) if i.bit_count()==2]
triples = [i for i in range(32) if i.bit_count()==3]
masks = pairs + triples
centers = sorted(sum((2-(j in s))*16**j for j in range(5)) for s in combinations(range(5),2))

def ordered(r,b):
    x,y,z=[2*((r>>i)&1)+((b>>i)&1) for i in range(2,5)]
    return x>=y>=z

rights = [(r,b) for r in masks for b in triples if ordered(r,b)]
assert len(rights)==50

def join(name, goal, xs, ty, pred, proof):
    print(f'theorem {name} : {goal} = true := by')
    print('  change ([' + ','.join(map(str,xs)) + '] : List '+ty+').all ('+pred+') = true')
    print('  simp only [List.all_cons,List.all_nil,'+','.join(proof)+',Bool.true_and]')

def main(arg):
    if arg=='list':
        for r,b in sorted(rights,key=lambda p:(p[0]!=28,p)):
            print(f'{r}_{b}')
        return
    ns='PC000657.Edge.Wing.Layers.Hybrid.Run'
    print('module')
    if arg=='all':
        for r,b in rights:
            print(f'public import EdgeHybridP{r}_{b}')
    else:
        print('public import EdgeHybridTarget')
    print(f'''@[expose] public section
namespace {ns}
open Private (M)
open Refined (panels3)
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
set_option Elab.async false''')
    if arg in ('all','types'):
        if arg=='types':
            print('section')
            for r,b in rights:
                print(f'variable (p{r}_{b} : piece panels3 ({r},{b}) = true)')
                print(f'include p{r}_{b}')
        name='assembly' if arg=='types' else 'verified'
        join(name,'check panels3',rights,'(M × M)','piece panels3',[f'p{r}_{b}' for r,b in rights])
        if arg=='types':
            print('end')
    else:
        r,b=map(int,arg.split('_'))
        assert (r,b) in rights
        for y in centers:
            f=f'test panels3 {r} {b} {y}'
            for l in masks:
                print(f'theorem x{arg}_{y}_{l} : Private.triples.all ({f} {l}) = true := by decide +kernel')
            join(f'y{arg}_{y}',f'masks.all (fun l => Private.triples.all ({f} l))',masks,'M',
                 f'fun l => Private.triples.all ({f} l)',[f'x{arg}_{y}_{l}' for l in masks])
        name=f'p{arg}'
        join(name,f'piece panels3 ({r},{b})',centers,'ℕ',
             f'fun y => masks.all fun l => Private.triples.all (test panels3 {r} {b} y l)',
             [f'y{arg}_{y}' for y in centers])
    print(f'end {ns}\n#print axioms {ns}.{name}')

if __name__=='__main__':
    main(sys.argv[1])
