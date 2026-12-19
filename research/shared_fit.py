"""Exploratory relaxation retaining both shared diagonals and no private sites."""
from itertools import combinations,product,permutations
from fit import fit
import numpy as np

def masks(n):
    return np.array([[i in s for i in range(5)] for s in combinations(range(5),n)],float)

def shared(both=True):
    S,T,V,A,B=(np.array(x) for x in zip(*product(masks(3),masks(3+both),masks(2+both),masks(3),masks(3 if both else 0))))
    return evaluate(S,T,V,A,B,both)

def evaluate(S,T,V,A,B,both):
    def wing(W,D):
        # Color i at wing, j at center. Remove each distinct color once.
        M=W[:,:,None]*(3-D[:,:,None]-D[:,None,:]+np.eye(5)*D[:,:,None])
        if not both and not D.any(): M=M/3
        return M.sum(axis=1)[:,None,:]-M,M
    L,X=wing(S,A)
    R,Y=wing(V,B)
    def count(a,b,c):
        return (a*b*c).sum(1)
    m=(L*R*T[:,None,:]*(1-np.eye(5))).sum(2)
    ok=(m[:,2]>=m[:,3])&(m[:,3]>=m[:,4])
    m=m[ok]
    Z=m.sum(1)
    costs=np.zeros((3,len(m),4,2))
    for a in range(1,5):
        W=[[L[:,a],L[:,a]-X[:,0],L[:,0]],
           [T*(1-np.eye(5)[a]),T*(1-np.eye(5)[a]-np.eye(5)[0]),T*(1-np.eye(5)[0])],
           [R[:,a],R[:,a]-Y[:,0],R[:,0]]]
        for order in permutations(range(3)):
            w=[x[0] for x in W]
            x=m[:,a]
            for i in order:
                w[i]=W[i][1]
                inter=count(*w)[ok]
                w[i]=W[i][2]
                y=count(*w)[ok]
                costs[i,:,a-1,0]+=-2*np.sqrt(inter/Z)/6
                costs[i,:,a-1,1]+=np.maximum(x,y)/Z/6
                x=y
    return m/Z[:,None],costs


def tensor(m,c,d,u):
    return np.column_stack([m,np.einsum('i,ijk->jk',d,1+u*c[:,:,:,0]+u*u*c[:,:,:,1])])

if __name__=='__main__':
    import child_fit
    for both,ds in [(False,[(3,2,2),(2,2,3),(3,3,1)]),(True,[(2,3,3),(3,2,3)])]:
        m,c=shared(both)
        child_fit.rows=lambda u,ret,d:tensor(m,c,d,u)
        for d in ds:
            for r in (.17,.22,.10):
                print(both,d,r,child_fit.optimize(d,r),flush=True)
