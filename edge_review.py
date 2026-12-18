"""Independent local coverage, a one-step obstruction and regression checks."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from fractions import Fraction
import subprocess

def around(x):
    return {x+1,x-1,x+1j,x-1j}

def coverage():
    # Determine the incidences from coordinates without classifying diagonals.
    cert=set()
    for line in Path('edge_certificate.txt').read_text().splitlines():
        row=list(map(int,line.split()))
        if len(row)==9:
            cert.add(tuple(row[:7]))
    used=set()
    tested=0
    ring=[1,1j,-1,-1j,2,-2,2j,-2j,1+1j,1-1j,-1+1j,-1-1j]
    for bits in product([False,True],repeat=12):
        region={x for x,b in zip(ring,bits) if b}
        active=region & around(0)
        k=len(active)
        if not 1<=k<=3:
            continue
        children={x:around(x)&region for x in active}
        if not any(children.values()):
            continue
        options=set()
        for order in permutations(active):
            groups=[children[x] for x in order]+[set()]*(3-k)
            a,b,c=groups
            if a&c:
                continue
            options.add((len(a&b),len(b&c),*map(len,groups)))
        for pins in product(range(5),repeat=3-k):
            excluded=set(pins)
            if 0 in excluded:
                continue
            # Relabel present colors in {2,3,4} first.
            missing=(2 if 1 in excluded else 0)+sum(1<<i for i in range(5-len(excluded-{1}),5))
            matches=cert & {(k,missing,*x) for x in options}
            assert matches,(active,children,pins)
            tested+=1
            used.update(matches)
    assert used==cert and len(cert)==83
    print(tested,'coordinate-mask and pin cases covered, all 83 headers used')

def one_step():
    region={0,1j,1,-1j}
    boundary={-1+1j:4,-1-1j:4,1+1j:0,1-1j:1,2j:1,-2j:0,2:4}
    assert set.union(*(around(x) for x in region))-region == set(boundary)|{-1}
    def counts(pin):
        fixed=boundary.copy()
        if pin is not None:
            fixed[-1]=pin
        masses=Counter()
        for word in product(range(5),repeat=4):
            assignment=dict(zip(region,word))
            assignment.update(fixed)
            if all(assignment[y]!=a for x,a in assignment.items() for y in around(x)&assignment.keys()):
                masses[assignment[0]]+=1
        return masses
    assert [counts(None)[j] for j in range(5)]==[8,8,1,1,8]
    a,b=map(counts,[0,1])
    assert sum(a.values())==sum(b.values())==18
    tv=sum(Fraction(abs(a[j]-b[j]),36) for j in range(5))
    assert 3*tv==Fraction(4,3)
    print('Physical one-generation charge',3*tv)

def reports():
    main=Path('edge_output.txt').read_text().splitlines()
    second=Path('edge_audit_output.txt').read_text().splitlines()
    assert main[-1]=='83 cases, 12137115 rows, 0 failed'
    assert second[-1]=='Total 9661250'
    assert len(main)==len(second)==84
    err=0
    for i,j in zip(main[:-1],second[:-1]):
        assert i.split()[0]==j.split()[0] and ' 0 failed,' in i
        err=max(err,abs(float(i.split()[-1])-float(j.split()[-1])))
    assert err<5.1e-10
    print('Independent maxima agree, largest discrepancy %.4g'%err)

def corruptions():
    cert=Path('edge_certificate.txt').read_text().splitlines()
    for i,j,v in [(0,0,2),(1,0,1),(1,2,0),(1,6,-1)]:
        lines=cert[:]
        parts=lines[i].split()
        parts[j]=str(v)
        lines[i]=' '.join(parts)
        run=subprocess.run(['.lake/edge-check'],input='\n'.join(lines),capture_output=True,text=True)
        assert run.returncode==2
    lines=cert[:1+int(cert[0].split()[-1])]
    fields=lines[1].split()
    fields[3]='99999'
    lines[1]=' '.join(fields)
    run=subprocess.run(['.lake/edge-check'],input='\n'.join(lines),capture_output=True,text=True)
    assert run.returncode and '0 failed,' not in run.stderr and 'failed,' in run.stderr
    print('Rejected four invalid headers or interval parameters and detected a false inequality')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    coverage()
    one_step()
    reports()
    corruptions()
