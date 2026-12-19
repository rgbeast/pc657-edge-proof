"""Exact diagnostic for two retained diagonal sites. No Lean proof is inferred."""
from oneprivate import masks,ordered
from itertools import product,permutations
from math import isqrt
from palette_certificate import up,check,fit_panels
from pathlib import Path
import sys

def row(L,T,R,A,B,U):
    def count(bans):
        return sum(sum(len(A-{i,j}) for i in L-bans[0])*
                   sum(len(B-{k,j}) for k in R-bans[2]) for j in T-bans[1])
    mass=[count([{a}]*3) for a in range(5)]
    Z=sum(mass)
    fees=[[0,0,0]]
    for a in range(1,5):
        s=[0]*3
        for order in permutations(range(3)):
            bans=[{a}]*3
            x=mass[a]
            for i in order:
                bans[i]={0,a}
                m=count(bans)
                bans[i]={0}
                y=count(bans)
                s[i]+=50000*Z-U*isqrt(1000000*m*Z)+5*U*U*max(x,y)
                x=y
        fees.append(s)
    return mass,fees

def apply(raw,degrees):
    return [(m,[max(0,up(max(sum(i*j for i,j in zip(s,d)) for d in degrees),300))
                for s in fees]) for m,fees in raw]

if __name__=='__main__':
    fitting='--fit' in sys.argv
    U=150
    raw=[row(*sets,U) for sets in product(masks(3),masks(4),masks(3),masks(3),masks(3))
         if not fitting or ordered(sets)]
    profiles=[(2,3,2),(2,2,3),(1,3,3)]
    for ds in [[d] for d in profiles]+[profiles[:2],profiles]:
        name='_'.join(''.join(map(str,d)) for d in ds)
        path=Path(__file__).with_name('shared'+name+'.txt')
        rows=apply(raw,ds)
        if fitting:
            try: panels=list(fit_panels(rows))
            except ValueError:
                print(name,'fit failed',flush=True)
                continue
        elif path.exists():
            lines=path.read_text().splitlines()
            assert int(lines[0])==U
            panels=[tuple(map(int,s.split())) for s in lines[1:]]
        else: continue
        assert panels[0][0]==0 and panels[-1][1]==1000
        assert all(p[0]<p[1] for p in panels)
        assert all(p[1]==q[0] for p,q in zip(panels,panels[1:]))
        worst=max(v for r in rows for p in panels for v in check(r,p))
        print(name,len(rows),len(panels),worst,flush=True)
        if fitting:
            path.write_text(str(U)+'\n'+''.join(' '.join(map(str,p))+'\n' for p in panels))
