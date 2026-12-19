"""Independent count of ordered tables after arm compression by Burnside's lemma."""
from itertools import permutations, combinations, combinations_with_replacement as multisets
from math import prod, factorial
from functools import lru_cache
from collections import Counter
from pathlib import Path

@lru_cache(None)
def weights(n, d):
    return {tuple(0 if i in pins else 2**sum(i not in p for p in pairs)
                  for i in range(5))
            for pins in multisets(range(5), n-d)
            for pairs in multisets(list(combinations(range(5),2)), d)}

@lru_cache(None)
def fixed(n, d, perm):
    return sum(all(w[i] == w[perm[i]] for i in range(5)) for w in weights(n,d))

def counts():
    rows = iter(Path("edge_certificate.txt").read_text().splitlines())
    for row in rows:
        k,m,e,f,d,h,l,_,panels = map(int,row.split())
        for _ in range(panels):
            next(rows)
        free = [i for i in range(2,5) if not m & (1 << i)]
        total = 0
        for xs in permutations(free):
            p = list(range(5))
            for x,y in zip(free,xs):
                p[x] = y
            p = tuple(p)
            arms = prod(fixed(3-s,r-s,p) for r,s in zip((d,h,l)[:k], (e,e+f,f)))
            diag = sum({p[i] for i in t} == set(t) for t in combinations(range(5),3))
            total += arms * diag**(e+f)
        assert total % factorial(len(free)) == 0
        yield k,m,e,f,d,h,l,panels,total//factorial(len(free))

if __name__ == "__main__":
    c = Counter()
    for k,m,e,f,d,h,l,b,n in counts():
        c[k,'entries'] += 1
        c[k,'tables'] += n
        c[k,'tests'] += b*n
    for k in (1,2,3):
        print(k,c[k,'entries'],c[k,'tables'],c[k,'tests'])
