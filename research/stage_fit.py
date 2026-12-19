"""Test step-dependent envelope parameters on the three densest geometries."""
from retain_fit import arms, masks, product, islice, np
from itertools import permutations
from fit import fit,trial
from dual import costs
from scipy.optimize import minimize

def stages(S,T,V,A,B,both):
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
    costs=np.zeros((9,len(m),4,2))
    for a in range(1,5):
        W=[[L[:,a],L[:,a]-X[:,0],L[:,0]],
           [T*(1-np.eye(5)[a]),T*(1-np.eye(5)[a]-np.eye(5)[0]),T*(1-np.eye(5)[0])],
           [R[:,a],R[:,a]-Y[:,0],R[:,0]]]
        for order in permutations(range(3)):
            w=[x[0] for x in W]
            x=m[:,a]
            for k,i in enumerate(order):
                w[i]=W[i][1]
                inter=count(*w)[ok]
                w[i]=W[i][2]
                y=count(*w)[ok]
                costs[3*i+k,:,a-1,0]+=-2*np.sqrt(inter/Z)/2
                costs[3*i+k,:,a-1,1]+=np.maximum(x,y)/Z/2
                x=y
    return m/Z[:,None],costs



def get(t):
    it=product(arms(3,t[0]),arms(4,t[1]),arms(3,t[2]),masks(3),masks(3))
    raw=[]
    while batch:=list(islice(it,4000)):
        raw.append(stages(*(np.array(a) for a in zip(*batch)),True))
    return np.vstack([r[0] for r in raw]),np.concatenate([r[1] for r in raw],axis=1)

def mat(m,c,d,u):
    u=np.array(u).reshape(9,1,-1)
    return np.column_stack([m,np.einsum('i,ijk->jk',np.repeat(d,3)/3,1+u*(c[:,:,:,0]+u*c[:,:,:,1]))])

def optimize(m,c,d,r,groups):
    def score(x,idx):
        return costs(trial(mat(m[idx],c[:,idx],d,x[5:][groups]),r,r+.001),x[:5])
    n=groups.max()+1
    x=np.r_[fit(mat(m,c,d,np.full(9,1.60)),r,r+.001)[1],np.full(n,1.60)]
    ids=[]
    vals=score(x,slice(None))
    for it in range(100):
        j=vals.argmax()%len(m)
        if j in ids:break
        ids.append(j)
        opt=minimize(lambda p:p[-1],np.r_[x,vals.max()],method='SLSQP',bounds=[(.3,100),(-30,30),(-60,60),(-30,30),(.3,100)]+[(.5,3)]*n+[(-20,100)],constraints={'type':'ineq','fun':lambda p:p[-1]-score(p[:-1],ids)},tol=1e-9)
        x=opt.x[:-1];vals=score(x,slice(None))
        if abs(vals.max()-opt.x[-1])<1e-7:break
    return vals.max(),x[5:].round(3)
if __name__=='__main__':
    m,c=get((0,1,0))
    for group in [np.arange(9),np.arange(3).repeat(3)[:,None]*2+np.array([0,1,1,1]),np.arange(9)[:,None]*2+np.array([0,1,1,1])]:
        for r in [.16,.12,.2]:
            print(r, optimize(m,c,(2,3,3),r,group),flush=True)
