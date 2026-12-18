import sys,subprocess
import numpy as np
from fit import fit,trial
from dual import costs
from sample import types,cases

def gen(k,m,g,f,u):
 return np.frombuffer(subprocess.check_output(['.lake/gen',*map(str,(*g,u,m,f,k))],stderr=subprocess.DEVNULL),dtype=float).reshape(-1,9)

def train(X,l,r):
 top,pars,y=fit(X,l/1000,r/1000)
 p=np.rint(pars*1000).astype(int)
 val=costs(trial(X,l/1000,r/1000),p/1000)
 top=val.max()
 if top < -.009 or r-l<=2 and top<-.0003:
  return [(l,r,top,p)]
 if r-l==1:
  if top > -.00002: raise ValueError((l,r,top,p,y))
  return [(l,r,top,p)]
 a=(l+r)//2
 return train(X,l,a)+train(X,a,r)
if __name__=='__main__':
 for k,m in cases():
  for g in types(k):
   key=str(k)+'_'+str(m)+'_'+''.join(map(str,g))
   if len(sys.argv)>1 and key not in sys.argv[1:]:continue
   u={3:170,2:154,1:140}[k]
   f={3:120,2:1,1:1}[k]
   X=gen(k,m,g,f,u/100)
   if not len(X):X=gen(k,m,g,1,u/100)
   try: results=train(X,0,1000)
   except ValueError as e:
    print('failed',key,e,flush=True);continue
   print(key,len(X),len(results),max(z[2] for z in results),flush=True)
   with open('.lake/'+key+'.dual','w') as out:
    print(k,m,*g,u,len(results),file=out)
    for l,r,top,p in results:print(l,r,*p,file=out)
