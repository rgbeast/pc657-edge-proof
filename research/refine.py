from train import *
from collections import defaultdict
data=defaultdict(list)
for line in open('.lake/extra'):
 key,*row=line.split()
 data[key].append(list(map(float,row)))
for key in sorted(set(line.split()[0] for line in open('.lake/failed'))):
 k,m,g=key.split('_')
 k,m,g=int(k),int(m),tuple(map(int,g))
 u={3:170,2:154,1:140}[k]
 X=np.vstack([gen(k,m,g,120,u/100),data[key]])
 results=train(X,0,1000)
 print(key,len(X),len(results),max(z[2] for z in results),flush=True)
 with open('.lake/'+key+'.dual','w') as out:
  print(k,m,*g,u,len(results),file=out)
  for l,r,top,p in results: print(l,r,*p,file=out)
