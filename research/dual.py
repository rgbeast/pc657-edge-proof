import numpy as np
from scipy.optimize import minimize
import sys
def data(X,r):
 a,b=X[:,:2].T
 c=X[:,5];d=X[:,6:].mean(1)
 P=X[:,2:5]-X[:,2:5].mean(1,keepdims=True)
 C=X[:,6:]-d[:,None]
 z=1-r+c-r*(2-r)*d
 h=a-r-(1-r)*b
 return np.array([b,z,h,(1-r)*(r*d-1),(P*P).sum(1)*r/4,(C*C).sum(1)*r/4,(P*C).sum(1)*r/2])
def costs(Y,x):
 m,v,t,l,n=x
 b,z,h,g,P,C,R=Y
 return g+b*(z+t*h)+(m*b-z-t*h+v)**2/(4*m)+l*h+P*n+C/n+R
def solver(X,r,x=None):
 Y=data(X,r)
 if x is None:x=np.array([6.,1.,0.,2.,10.])
 B=[]
 for it in range(55):
  c=costs(Y,x)
  j=c.argmax()
  if j in B:break
  B.append(j)
  A=Y[:,B]
  def f(p):return np.r_[p[-1]-costs(A,p[:5])]
  opt=minimize(lambda p:p[-1],np.r_[x,c[j]],method='SLSQP',bounds=[(.005,100),(-30,30),(-100,100),(-30,30),(.005,100),(-10,10)],constraints={'type':'ineq','fun':f},tol=1e-10)
  x=opt.x[:5]
  if c[j]-opt.x[-1]<2e-6:break
 k=costs(Y,x)
 return k.max(),x,X[k.argmax()]
if __name__=='__main__':
 X=np.fromfile(sys.argv[1]).reshape(-1,9)
 x=None
 for r in [0,.05,.10,.14,.2,.25,.3,.35,.4,.45,.5,.55]:
  top,x,y=solver(X,r,x)
  print(r,round(top,6),np.round(x,4),flush=True)
