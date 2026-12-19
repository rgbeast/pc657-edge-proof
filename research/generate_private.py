"""Build the ordered four-mask test. Lean checks the mask sets and every test."""
from pathlib import Path
import sys
d=sys.argv[1]
assert d in ('311','320','321')
data=Path('research/private'+d+'.txt').read_text().splitlines()
P=[i for i in range(32) if i.bit_count()==2]
T=[i for i in range(32) if i.bit_count()==3]
module='EdgeChildTest' if d=='321' else 'EdgePrivateTest'
ns='PC000657.Edge.Private.'+('Child.' if d=='321' else '')+'C'+d
print('''module
public import '''+module+'''
@[expose] public section
namespace '''+ns+'''
open PC000657.Edge.Private
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option Elab.async false''')
print('abbrev k := Key',d[1],d[2])
if d=='321': print('def U : Fin 3 → ℕ := !['+','.join(data[0].split())+']')
else: print('def U : ℕ :=',int(data[0]))
print('def bs : List Panel := [\n  '+',\n  '.join('⟨'+','.join(x.split())+'⟩' for x in data[1:])+']')
print('theorem covered : chain 0 bs = true := by decide +kernel')
def combine(name,items,expr,rules):
    print('theorem '+name+' : '+('triples' if items==T else 'pairs')+'.all ('+expr+') = true := by')
    print('  change (['+','.join(map(str,items))+'] : List M).all ('+expr+') = true')
    print('  simp only [List.all_cons,List.all_nil,'+','.join(rules)+',Bool.true_and]')
for s in T:
    for a in P:
        for b in P:
            print(f'theorem t{s}_{a}_{b} : pairs.all (test k U bs {s} {a} {b}) = true := by decide +kernel')
        combine(f'block{s}_{a}',P,f'fun b => pairs.all (test k U bs {s} {a} b)',[f't{s}_{a}_{b}' for b in P])
    combine(f'slab{s}',P,f'fun a => pairs.all fun b => pairs.all (test k U bs {s} a b)',[f'block{s}_{a}' for a in P])
combine('complete',T,'fun s => pairs.all fun a => pairs.all fun b => pairs.all (test k U bs s a b)',[f'slab{s}' for s in T])
print('theorem verified : check k U bs = true := complete')
print('end '+ns)
print('#print axioms '+ns+'.verified')
