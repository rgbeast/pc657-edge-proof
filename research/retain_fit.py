"""Floating-point screen for retaining selected private and shared neighbors."""
from shared_fit import masks,evaluate,tensor,fit,np,product
from itertools import islice

def arms(n,d):
    return np.unique([s*np.prod([2-x for x in xs],axis=0) for s in masks(n+d)
                      for xs in product(masks(2),repeat=d)],axis=0)

def build(both,t):
    rows=product(arms(3,t[0]),arms(3+both,t[1]),arms(2+both,t[2]),masks(3),masks(3 if both else 0))
    raw=[]
    while batch:=list(islice(rows,5000)):
        raw.append(evaluate(*(np.array(a) for a in zip(*batch)),both))
    return np.vstack([r[0] for r in raw]),np.concatenate([r[1] for r in raw],axis=1)

if __name__=='__main__':
    for both,t,ds in [(False,(1,0,0),[(3,2,2)]),(False,(0,1,0),[(3,2,2)]),
                      (True,(0,1,0),[(2,3,3),(3,3,3)]),(True,(1,0,0),[(3,2,3),(3,3,2)])]:
        m,c=build(both,t)
        for d in ds:
            for u in [1.55,1.65]:
                X=tensor(m,c,d,u)
                print(both,t,d,u,len(X),[round(float(fit(X,r,r+.001)[0]),5) for r in (.15,.2,.1)],flush=True)
