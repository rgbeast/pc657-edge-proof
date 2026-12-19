"""Count the two symmetric key families before and after orientation."""
from itertools import combinations,product
from collections import Counter
from orbit_counts import weights

def wings():
    for w,s in product(weights(2,2),combinations(range(5),3)):
        yield w[0]+16*w[1]+256*(0 in s)+512*(1 in s),tuple(2*w[i]+(i in s) for i in range(2,5))

def counts(h):
    raw=accepted=0
    mid=Counter(tuple(2*w[i] for i in range(2,5)) for w in weights(1,h-2))
    for (u,x),(v,y) in product(wings(),repeat=2):
        for t,n in mid.items():
            a,b,c=[p+32*q+1024*r for p,q,r in zip(x,t,y)]
            if a>=b>=c:
                raw+=n
                if u<=v: accepted+=n
    return raw,accepted
if __name__=='__main__':
    for h in [2,3]:
        print(h,counts(h),flush=True)
