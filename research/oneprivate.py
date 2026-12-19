"""Exact checks for the one-private-grandchild product reduction."""
from itertools import combinations,product,permutations
from pathlib import Path
from math import prod,isqrt
from palette_certificate import check,fit_panels,up
import sys

def masks(n):
    return [set(t) for t in combinations(range(5),n)]

def row(S,A,B,C,degrees,U):
    if isinstance(U,int): U=(U,)*3
    def count(bans):
        return sum(len(A-{c}) for c in S-bans[0])*len(B-bans[1])*len(C-bans[2])
    mass=[count([{c}]*3) for c in range(5)]
    Z=sum(mass)
    cost=[0]
    for c in range(1,5):
        s=0
        for order in permutations(range(3)):
            bans=[{c}]*3
            for i in order:
                x=count(bans)
                bans[i]={c,0}
                m=count(bans)
                bans[i]={0}
                y=count(bans)
                s+=degrees[i]*(50000*Z-U[i]*isqrt(10**6*m*Z)+5*U[i]*U[i]*max(x,y))
        cost.append(max(0,up(s,300)))
    return mass,cost

def ordered(sets):
    def key(i):
        return tuple(i in s for s in sets)
    return key(2)>=key(3)>=key(4)

def run(d,fit):
    path=Path(__file__).with_name('private'+d+'.txt')
    if fit: U=(138,134,179) if d=="321" else 155
    else:
        data=path.read_text().splitlines()
        U=tuple(map(int,data[0].split())) if d=="321" else int(data[0])
        panels=[tuple(map(int,x.split())) for x in data[1:]]
    degrees=tuple(map(int,d))
    rows=[row(*sets,degrees,U) for sets in product(masks(3),masks(2),masks(2),masks(2))
          if not fit or ordered(sets)]
    if fit:
        panels=list(fit_panels(rows))
    start=0
    for panel in panels:
        assert start==panel[0]<panel[1]<=1000
        start=panel[1]
    assert start==1000
    worst=max(val for x in rows for panel in panels for val in check(x,panel))
    print(d,U,len(rows),len(panels),worst,flush=True)
    if fit:
        path.write_text((" ".join(map(str,U)) if isinstance(U,tuple) else str(U))+'\n'+''.join(' '.join(map(str,p))+'\n' for p in panels))

if __name__=='__main__':
    for d in ['311','320','321']:
        run(d,'--fit' in sys.argv)
