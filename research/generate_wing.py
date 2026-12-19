"""Generate kernel checks for one packed right wing, or combine all right wings.

The Python order test merely controls proof subdivision. Lean checks every skip.
"""
from orbit_counts import weights
import sys

def codes(n,d):
    return sorted(sum(x*16**i for i,x in enumerate(w)) for w in weights(n,d))

def digit(z,b,i):
    return 2*(z//16**i%16)+(b>>i&1)

def ordered(z,b,y=0):
    c=[32*digit(z,b,i)+digit(y,0,i) for i in (2,3,4)]
    return c[0]>=c[1]>=c[2]

def combine(name,seq,items,expr,rules,via=None):
    print(f'theorem {name} : {via or seq+".all ("+expr+")"} = true := by')
    if via:
        print('  apply Bool.or_eq_true_iff.mpr')
        print('  right')
    print('  change (['+','.join(map(str,items))+'] : List '+('Private.M' if items==masks else 'ℕ')+').all ('+expr+') = true')
    print('  simp only [List.all_cons,List.all_nil,'+','.join(rules)+',Bool.true_and]')

wings=codes(2,2)
masks=[i for i in range(32) if i.bit_count()==3]
if __name__=='__main__':
    h=int(sys.argv[1])
    assert h in (2,3)
    centers=codes(1,h-2)
    arg=sys.argv[2]
    live=[z for z in wings if any(ordered(z,b) for b in masks)]
    if arg=='list':
        print(*sorted(live,key=lambda z:sum(ordered(z,b,y) for b in masks for y in centers)))
        sys.exit()
    prefix=f'EdgeWing{h}Z'
    common=f'{h} 170 Refined.panels{h}'
    tree=f'pool1{h-2}'
    print('module')
    if arg=='all':
        print('public import EdgeWingLive')
        for z in live:print('public import '+prefix+str(z))
    else:print('public import EdgeKernelTarget\npublic import EdgeCubeWing')
    print('''@[expose] public section
namespace PC000657.Edge.Wing.Run'''+str(h)+'''
open Pool
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false''')
    if arg=='all':
        combine('complete','Wing.live',live,
                f'fun z => Private.triples.all (Wing.right {common} {tree} z)',
                [f'slab{z}' for z in live])
        result='verified'
        print(f'theorem verified : fast {common} {tree} = true := Wing.live_sound complete')
    else:
        z=int(arg)
        assert z in wings
        result=f'slab{z}'
        for b in masks:
            target=f'Wing.right {common} {tree} {z} {b}'
            if not ordered(z,b):
                print(f'theorem r{z}_{b} : {target} = true := by decide +kernel')
                continue
            for y in centers:
                mid=f'Wing.middle {common} {z} {b} {y}'
                if not ordered(z,b,y):
                    print(f'theorem m{z}_{b}_{y} : {mid} = true := by decide +kernel')
                    continue
                expr=f'core {common} {z} {b} {y}'
                for x in wings:
                    print(f'theorem x{z}_{b}_{y}_{x} : Private.triples.all ({expr} {x}) = true := by apply cubeCore_sound (b := {b}) (by decide); decide +kernel')
                combine(f'm{z}_{b}_{y}','pool22.values',wings,
                        f'fun x => Private.triples.all ({expr} x)',
                        [f'x{z}_{b}_{y}_{x}' for x in wings],mid)
            combine(f'r{z}_{b}',tree+'.values',centers,f'Wing.middle {common} {z} {b}',
                    [f'm{z}_{b}_{y}' for y in centers],target)
        combine(result,'Private.triples',masks,f'Wing.right {common} {tree} {z}',
                [f'r{z}_{b}' for b in masks])
    print('end PC000657.Edge.Wing.Run'+str(h))
    print('#print axioms PC000657.Edge.Wing.Run'+str(h)+'.'+result)
