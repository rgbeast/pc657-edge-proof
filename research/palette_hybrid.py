"""Exploratory product relaxations. Scores use floating point and do not prove coverage."""
from itertools import product,permutations
import numpy as np
from fit import fit
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from orbit_counts import weights

def rows(u, retained, degrees):
    arms = [list(weights(3,d)) if d else [v for v in weights(3,0) if sum(v)==2] for d in retained]
    W = np.array(list(product(*arms)),dtype=float)
    E = W.sum(2)[:,:,None]-W
    m=E.prod(1)
    ok=(m[:,2]>=m[:,3])&(m[:,3]>=m[:,4])
    W,E,m=W[ok],E[ok],m[ok]
    Z=m.sum(1)
    cost=np.zeros((len(m),4))
    for c in range(1,5):
        for order in permutations(range(3)):
            f=E[:,:,c].copy()
            for i in order:
                x=f.prod(1)
                f[:,i]-=W[:,i,0]
                inter=f.prod(1)
                f[:,i]=E[:,i,0]
                y=f.prod(1)
                cost[:,c-1]+=degrees[i]*(1-2*u*np.sqrt(inter/Z)+u*u*np.maximum(x,y)/Z)
    return np.hstack([m/Z[:,None],cost/6])

if __name__=='__main__':
    for d in [(3,1,0),(3,2,0),(3,1,1),(3,2,1),(3,2,2)]:
        for t in [1,2,3]:
            X=rows(1.55,(t,0,0),d)
            print(d,t,len(X),[round(float(fit(X,x,x+.001)[0]),4) for x in [0,.1,.2,.3]],flush=True)
