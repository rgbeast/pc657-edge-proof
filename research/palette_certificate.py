"""Exact universal three-child two-color palette test. Optional --fit uses SciPy."""
from itertools import product, combinations, permutations
from math import isqrt, prod
from pathlib import Path
import sys

def up(x,y):
    return -(-x//y)

def row(A,U):
    def count(bans):
        return prod(len(s-b) for s,b in zip(A,bans))
    mass = [count([{c}]*3) for c in range(5)]
    Z = sum(mass)
    costs = [0]
    for c in range(1,5):
        total = 0
        for order in permutations(range(3)):
            bans = [{c}]*3
            for i in order:
                x = count(bans)
                bans[i] = {c,0}
                m = count(bans)
                bans[i] = {0}
                y = count(bans)
                total += 2*(50000*Z - U*isqrt(1000000*m*Z) + 5*U*U*max(x,y))
        costs.append(max(0,up(total,300)))
    return mass,costs

def check(row,panel):
    p,c = row
    lo,R,M,V,T,L,N = panel
    assert 0 < M and 0 < N
    Z = sum(p)
    P,S = sum(p[2:]),sum(c[2:])
    extra=up(R*1000*sum((N*(3*p[i]-P)+3*c[i]-S)**2 for i in range(2,5)),12*N*Z)
    for r in (lo,R):
        H=1000*p[0]-r*Z-(1000-r)*p[1]
        W=((1000-r)*Z+c[1]+M*p[1]-V*Z)*3000000-R*(2000-r)*S+T*H*3000
        G=(1000-r)*(R*S-3000000*Z)+V*p[1]*3000000+L*H*3000
        value=G+up(W*W,12000000*M*Z)+extra
        assert 125*value <= -3000000000*Z,(row,panel,r,value)
        yield value/(3000000000*Z)

def fit_panels(rows):
    from train import train
    import numpy as np
    X=np.array([[a/sum(m) for a in m]+[z/(1000*sum(m)) for z in c[1:]] for m,c in rows])
    for l,r,_,p in train(X,0,1000):
        yield (l,r,*map(int,p))

def main():
    path=Path(__file__).with_name('palette_panels.txt')
    U=142
    if '--fit' not in sys.argv:
        data=path.read_text().splitlines()
        U=int(data[0])
        panels=[tuple(map(int,x.split())) for x in data[1:]]
    sets=list(map(set,combinations(range(5),2)))
    rows=[row(A,U) for A in product(sets,repeat=3)]
    if '--fit' in sys.argv:
        panels=list(fit_panels(rows))
    start=0
    for panel in panels:
        assert start==panel[0]<panel[1]<=1000
        start=panel[1]
    assert start==1000
    worst=max(val for x in rows for panel in panels for val in check(x,panel))
    print(U,len(rows),len(panels),worst)
    if '--fit' in sys.argv:
        path.write_text(str(U)+'\n'+''.join(' '.join(map(str,p))+'\n' for p in panels))

if __name__=='__main__':
    main()
