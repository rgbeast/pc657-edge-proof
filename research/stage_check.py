"""Exact integer replay for two diagonal neighbors and a private center neighbor."""
from oneprivate import masks,ordered
from itertools import product,permutations
from math import isqrt
from palette_certificate import up,check
from pathlib import Path
import sys

def row(L,T,R,A,B,U):
    def wing(S,D):
        return [[sum(len(D-{i,j}) for i in S-{a}) for j in range(5)] for a in range(5)]
    l=wing(L,A)
    r=wing(R,B)
    t=[(2-int(j in T)) for j in range(5)]
    mass=[sum(l[a][j]*r[a][j]*t[j] for j in range(5) if j!=a) for a in range(5)]
    Z=sum(mass)
    fees=[0]
    for a in range(1,5):
        W=[[l[a],[l[a][j]-int(0 in L)*len(A-{0,j}) for j in range(5)],l[0]],
           [[t[j] if j not in bans else 0 for j in range(5)] for bans in ({a},{a,0},{0})],
           [r[a],[r[a][j]-int(0 in R)*len(B-{0,j}) for j in range(5)],r[0]]]
        def count(s):
            x,y,z=[w[i] for w,i in zip(W,s)]
            return sum(a*b*c for a,b,c in zip(x,y,z))
        memo={}
        fee=0
        for pi in permutations(range(3)):
            s=[0,0,0]
            x=mass[a]
            for k,i in enumerate(pi):
                s[i]=1
                if tuple(s) not in memo: memo[tuple(s)]=count(s)
                m=memo[tuple(s)]
                s[i]=2
                if tuple(s) not in memo: memo[tuple(s)]=count(s)
                y=memo[tuple(s)]
                u=U[3*i+k]
                fee+=(2 if i==0 else 3)*(50000*Z-u*isqrt(1000000*m*Z)+5*u*u*max(x,y))
                x=y
        fees.append(max(0,up(fee,300)))
    return mass,fees

def search(rows):
    import numpy as np
    from fit import fit,trial
    from dual import costs
    X=np.array([[a/sum(m) for a in m]+[z/(1000*sum(m)) for z in c[1:]] for m,c in rows])
    def train(l,r):
        top,x,_=fit(X,l/1000,r/1000)
        p=np.rint(x*1000).astype(int)
        val=costs(trial(X,l/1000,r/1000),p/1000).max()
        if val < -.00802:
            yield (l,r,*map(int,p))
            return
        if r-l<=1: raise ValueError((l,r,val))
        a=(l+r)//2
        yield from train(l,a)
        yield from train(a,r)
    return list(train(0,1000))

if __name__=='__main__':
    fitting='--fit' in sys.argv
    path=Path(__file__).with_name('stage233.txt')
    if fitting: U=tuple(map(int,sys.argv[2:]))
    else:
        lines=path.read_text().splitlines()
        U=tuple(map(int,lines[0].split()))
        panels=[tuple(map(int,s.split())) for s in lines[1:]]
    assert len(U)==9
    rows=[row(*sets,U) for sets in product(masks(3),masks(2),masks(3),masks(3),masks(3))
          if not fitting or ordered(sets)]
    if fitting: panels=search(rows)
    assert panels[0][0]==0 and panels[-1][1]==1000
    assert all(p[0]<p[1] for p in panels)
    assert all(p[1]==q[0] for p,q in zip(panels,panels[1:]))
    worst=max(v for r in rows for p in panels for v in check(r,p))
    print(U,len(rows),len(panels),worst,flush=True)
    if fitting:
        path.write_text(' '.join(map(str,U))+'\n'+''.join(' '.join(map(str,p))+'\n' for p in panels))
