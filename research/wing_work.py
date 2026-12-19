"""Count surviving rows by right arm and diagonal mask for scheduling."""
from generate_wing import codes, digit, wings, masks
from collections import Counter
from itertools import product

def label(x,a):
    return x % 256 + 256*(a % 4)

def frequencies(h):
    rows = Counter()
    left = [(label(x,a), tuple(digit(x,a,i) for i in (2,3,4))) for x,a in product(wings,masks)]
    centers = Counter(tuple(32*digit(y,0,i) for i in (2,3,4)) for y in codes(1,h-2))
    for z,b in product(wings,masks):
        t = label(z,b)
        q,r,s = (1024*digit(z,b,i) for i in (2,3,4))
        if q < r or r < s:
            continue
        for (d,e,f),k in centers.items():
            for u,(a1,a2,a3) in left:
                if u <= t and q+d+a1 >= r+e+a2 >= s+f+a3:
                    rows[z,b] += k
    return rows

if __name__ == '__main__':
    for h in (2,3):
        freq = frequencies(h)
        for z in sorted(set(z for z,_ in freq)):
            print(h,z,sum(freq[z,b] for b in masks),[(b,freq[z,b]) for b in masks if freq[z,b]])
        print('total',h,sum(freq.values()))
