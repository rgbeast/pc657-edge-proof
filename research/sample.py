from itertools import product
import subprocess,sys
def types(k):
 if k==3:
  for e,f in [(1,1),(1,0),(0,0)]:
   for d in range(e,4):
    for h in range(e+f,4):
     for l in range(f,4):
      if e==f and l<d: continue
      if d>2+e or h>1+e+f or l>2+f:continue
      if d+h+l==0:continue
      yield (e,f,d,h,l)
 if k==2:
  for e in [1,0]:
   for d in range(e,4):
    for h in range(d,4):
     if d+h:yield (e,0,d,h,0)
 if k==1:
  for d in range(1,4):yield (0,0,d,0,0)
def cases():
 for k,misses in [(3,[0]),(2,[16,2]),(1,[16,2,24,18])]:
  for m in misses:
   yield k,m
if __name__=='__main__':
 for k,m in cases():
  freq={3:700,2:6,1:1}[k]
  u={3:1.70,2:1.54,1:1.40}[k]
  with open(f'.lake/data{k}_{m}.bin','wb') as out:
   for g in types(k):
    subprocess.run(['.lake/gen',*map(str,(*g,u,m,freq,k))],stdout=out,stderr=subprocess.DEVNULL,check=True)
   print(k,m,out.tell()//72,flush=True)
