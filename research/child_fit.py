"""Search for one separate AM-GM parameter per child. Diagnostic only."""
from palette_hybrid import *
from fit import trial
from dual import costs
from scipy.optimize import minimize

def optimize(d,r,ret=(1,0,0)):
    X=rows(0,ret,d)
    M=np.array([np.array([rows(t,ret,np.eye(3)[j]*d) for t in [0,1,2]])[:,:,5:] for j in range(3)])
    C=(M[:,2]+M[:,0]-2*M[:,1])/2
    B=M[:,1]-M[:,0]-C
    def score(x,idx):
        u=x[5:,None,None]
        T=X[idx].copy()
        T[:,5:]+=np.sum(u*(B[:,idx]+u*C[:,idx]),0)
        return costs(trial(T,r,r+.001),x[:5])
    x=np.r_[fit(rows(1.42,ret,d),r,r+.001)[1],np.full(3,1.42)]
    ids=[]
    c=score(x,slice(None))
    for it in range(100):
        j=c.argmax()%len(X)
        if j in ids:break
        ids.append(j)
        opt=minimize(lambda p:p[-1],np.r_[x,c.max()],method='SLSQP',bounds=[(.3,100),(-30,30),(-60,60),(-30,30),(.3,100)]+[(.5,3)]*3+[(-20,100)],constraints={'type':'ineq','fun':lambda p:p[-1]-score(p[:-1],ids)},tol=1e-9)
        x=opt.x[:-1];c=score(x,slice(None))
        if abs(c.max()-opt.x[-1])<1e-7:break
    return c.max(),x[5:].round(3)
if __name__=='__main__':
 for d in [(3,2,1),(3,2,2)]:
    for r in [.15,.1,.2,.05,.25]:
        print(d,r,*optimize(d,r),flush=True)
