"""Exact diagnostic of layer rows and inverse images for the degree-three center."""
from layer_certificate import row, cases, ordered, subsets
from palette_certificate import up
from pathlib import Path
from collections import Counter
from orbit_counts import weights


def passes(data, panels):
    p,c = data
    Z = sum(p)
    P,S = sum(p[2:]),sum(c[2:])
    for lo,R,M,V,T,L,N in panels:
        extra=up(R*1000*sum((N*(3*p[i]-P)+3*c[i]-S)**2 for i in range(2,5)),12*N*Z)
        for r in (lo,R):
            H=1000*p[0]-r*Z-(1000-r)*p[1]
            W=((1000-r)*Z+c[1]+M*p[1]-V*Z)*3000000-R*(2000-r)*S+T*H*3000
            G=(1000-r)*(R*S-3000000*Z)+V*p[1]*3000000+L*H*3000
            if 125*(G+up(W*W,12000000*M*Z)+extra)>-3000000000*Z:
                return False
    return True


def inverse(s):
    return [w for w in sorted(weights(2,2)) if
            all((w[i]!=4 or i in s) and (w[i]!=1 or i not in s) for i in range(5))]


if __name__=='__main__':
    data=Path('edge_certificate.txt').read_text().split('3 0 1 1 3 3 3 170 35\n')[1].splitlines()[:35]
    panels=[tuple(map(int,s.split())) for s in data]
    assert len(panels)==35
    pre={s: inverse(s) for s in subsets(2)+subsets(3)}
    print('inverse sizes',Counter(map(len,pre.values())),flush=True)
    total=0
    bad=Counter()
    extra=0
    for args in cases(3):
        if not ordered(*args): continue
        total+=1
        if not passes(row(*args,3,[170]*9),panels):
            l,t,r,a,b=args
            bad[len(l),len(r)]+=1
            for x in pre[l]:
                for z in pre[r]:
                    assert passes(row(x,t,z,a,b,3,[170]*9,weight=tuple),panels), (x,t,z,a,b)
                    extra+=1
    print('layer rows',total,'failed',bad,'fallback rows',extra,flush=True)
