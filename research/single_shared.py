"""Exact checks for profile 10322 retaining a diagonal and one private neighbor."""
from oneprivate import masks,ordered
from itertools import product,permutations
from math import isqrt
from palette_certificate import up,check,fit_panels
from pathlib import Path
import sys

def row(L,T,R,A,D,U):
    def count(bans):
        return len(R-bans[2])*sum(len(D-{i})*len(A-{i,j})
                  for i in L-bans[0] for j in T-bans[1])
    mass=[count([{a}]*3) for a in range(5)]
    Z=sum(mass)
    fees=[0]
    for a in range(1,5):
        s=0
        for order in permutations(range(3)):
            bans=[{a}]*3
            x=mass[a]
            for i in order:
                bans[i]={0,a}
                m=count(bans)
                bans[i]={0}
                y=count(bans)
                s+=(3 if i==0 else 2)*(50000*Z-U*isqrt(1000000*m*Z)+5*U*U*max(x,y))
                x=y
        fees.append(max(0,up(s,300)))
    return mass,fees

if __name__=='__main__':
    fitting='--fit' in sys.argv
    path=Path(__file__).with_name('single_shared.txt')
    if fitting: U=int(sys.argv[2])
    else:
        lines=path.read_text().splitlines()
        U=int(lines[0])
        panels=[tuple(map(int,s.split())) for s in lines[1:]]
    rows=[row(*sets,U) for sets in product(masks(4),masks(3),masks(2),masks(3),masks(2))
          if not fitting or ordered(sets)]
    if fitting: panels=list(fit_panels(rows))
    assert panels[0][0]==0 and panels[-1][1]==1000
    assert all(p[0]<p[1] for p in panels)
    assert all(p[1]==q[0] for p,q in zip(panels,panels[1:]))
    worst=max(v for r in rows for p in panels for v in check(r,p))
    print(U,len(rows),len(panels),worst,flush=True)
    if fitting:
        path.write_text(str(U)+'\n'+''.join(' '.join(map(str,p))+'\n' for p in panels))
