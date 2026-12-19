"""Integer diagnostic for the equal-weight three-layer expansion of a wing."""
from itertools import combinations, product, permutations
from math import isqrt
from pathlib import Path
from palette_certificate import up, check
import sys

def subsets(k):
    return [frozenset(s) for s in combinations(range(5), k)]

def layer(s):
    return tuple(1+3*(i in s) for i in range(5))

def row(L,T,R,A,B,h,U,weight=layer):
    def wing(s,d):
        w=weight(s)
        return [[sum(w[i]*len(d-{i,j}) for i in range(5) if i!=a) for j in range(5)] for a in range(5)]
    left,right=wing(L,A),wing(R,B)
    t=[(h-2)+int(i not in T) for i in range(5)]
    mass=[sum(left[a][j]*t[j]*right[a][j] for j in range(5) if j!=a) for a in range(5)]
    Z=sum(mass)
    assert Z>0
    fees=[0]
    for a in range(1,5):
        def data(mat,s,d):
            return [mat[a],[mat[a][j]-weight(s)[0]*len(d-{0,j}) for j in range(5)],mat[0]]
        W=[data(left,L,A),[[t[j] if j not in bans else 0 for j in range(5)] for bans in ({a},{a,0},{0})],data(right,R,B)]
        memo={}
        def count(i,j,k):
            if (i,j,k) not in memo:
                memo[i,j,k]=sum(x*y*z for x,y,z in zip(W[0][i],W[1][j],W[2][k]))
            return memo[i,j,k]
        cost=0
        for pi in permutations(range(3)):
            s=[0,0,0]
            x=mass[a]
            for k,i in enumerate(pi):
                s[i]=1
                m=count(*s)
                s[i]=2
                y=count(*s)
                u=U[3*i+k]
                cost+=(h if i==1 else 3)*(50000*Z-u*isqrt(1000000*m*Z)+5*u*u*max(x,y))
                x=y
        fees.append(max(0,up(cost,300)))
    return mass,fees

def ordered(L,T,R,A,B):
    def label(s,a):
        return (1 in a,0 in a,1 in s,0 in s)
    keys=[(i in R,i in B,i not in T,i in L,i in A) for i in (2,3,4)]
    return label(L,A)<=label(R,B) and keys[0]>=keys[1]>=keys[2]

def cases(h):
    w=subsets(2)+subsets(3)
    return product(w,subsets(h-1),w,subsets(3),subsets(3))

if __name__=='__main__':
    h=2
    fitting='--fit' in sys.argv
    path=Path(__file__).with_name('layer323.txt')
    if fitting: U=[170]*9
    else:
        lines=path.read_text().splitlines()
        U=list(map(int,lines[0].split()))
        panels=[tuple(map(int,s.split())) for s in lines[1:]]
    assert len(U)==9 and U[:3]==U[6:]
    rows=[row(*c,h,U) for c in cases(h) if "--all" in sys.argv or ordered(*c)]
    print('rows',len(rows),flush=True)
    if fitting:
        from stage_check import search
        panels=search(rows)
    assert panels[0][0]==0 and panels[-1][1]==1000
    assert all(p[0]<p[1] for p in panels)
    assert all(p[1]==q[0] for p,q in zip(panels,panels[1:]))
    worst=max(v for r in rows for p in panels for v in check(r,p))
    print('panels',len(panels),'worst',worst,flush=True)
    if fitting:
        path.write_text(' '.join(map(str,U))+'\n'+''.join(' '.join(map(str,p))+'\n' for p in panels))
