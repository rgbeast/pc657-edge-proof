"""Candidate dual scores for mixtures of arbitrary two-color child palettes.
Run with OPENBLAS_NUM_THREADS=1 python3 research/palette_fit.py from the project root.
"""
from itertools import combinations, product, permutations
import numpy as np
from fit import fit

def rows(u, degrees, average=True):
    choices = list(combinations(range(5),2))
    masks = np.array([[int(i in a) for i in range(5)] for a in choices])
    p = masks[np.array(list(product(range(10),repeat=3)))]
    w = 2-p
    m = w.prod(axis=1)
    Z = m.sum(1)
    cost = np.zeros((len(p),4))
    orders = list(permutations(range(3))) if average else [(0,1,2)]
    for c in range(1,5):
        for order in orders:
            factors = w[:,:,c].copy()
            for i in order:
                x = factors.prod(1)
                factors[:,i] = 2-p[:,i,c]-p[:,i,0]
                inter = factors.prod(1)
                factors[:,i] = w[:,i,0]
                y = factors.prod(1)
                cost[:,c-1] += degrees[i]*(1-2*u*np.sqrt(inter/Z)+u*u*np.maximum(x,y)/Z)
    return np.hstack([m/Z[:,None],cost/len(orders)])

if __name__=='__main__':
    for d in [(2,2,2),(2,2,1),(3,1,0)]:
        for u in [1.3,1.4,1.45,1.5]:
            X=rows(u,d)
            print(d,u,[round(float(fit(X,x,x+.001)[0]),5) for x in [0,.05,.1,.15,.2,.25,.3,.35]],flush=True)
