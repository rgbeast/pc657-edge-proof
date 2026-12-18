from dual import *
from sample import cases
def trial(X,lo,R):
 ids=np.flatnonzero(X[0,2:5])+2
 a,b=X[:,:2].T; c=X[:,5]
 d=X[:,ids+4].mean(1)
 P=X[:,ids]-X[:,ids].mean(1,keepdims=True)
 C=X[:,ids+4]-d[:,None]
 def make(r):
  z=1-r+c-R*(2-r)*d
  h=a-r-(1-r)*b
  return np.array([b,z,h,(1-r)*(R*d-1),(P*P).sum(1)*R/4,(C*C).sum(1)*R/4,(P*C).sum(1)*R/2])
 return np.column_stack([make(lo),make(R)])
def fit(X,lo,R,x=None):
 Y=trial(X,lo,R)
 if x is None:x=np.array([10.,1.,0.,2.,10.])
 B=[]
 for it in range(80):
  c=costs(Y,x);j=c.argmax()
  if c[j]<-.055:break
  if j in B:break
  B.append(j)
  A=Y[:,B]
  def f(p):return p[-1]-costs(A,p[:5])
  opt=minimize(lambda p:p[-1],np.r_[x,c[j]],method='SLSQP',bounds=[(.3,100),(-30,30),(-60,60),(-30,30),(.3,100),(-20,100)],constraints={'type':'ineq','fun':f},tol=1e-9)
  x=opt.x[:5]
  if abs(c[j]-opt.x[-1])<1e-7:break
 k=costs(Y,x)
 return k.max(),x,X[k.argmax()%len(X)]
if __name__=='__main__':
 for k,m in cases():
  X=np.fromfile(f'.lake/data{k}_{m}.bin').reshape(-1,9)
  if k==3:X=np.vstack([X,np.fromfile('.lake/full.bin').reshape(-1,9)[::9]])
  print(k,m,flush=True)
  for r in np.arange(0,.5,.05):
   top,x,y=fit(X,r,r+.005)
   print(round(r,4),round(top,5),np.round(x,2),flush=True)
