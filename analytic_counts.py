"""External bookkeeping for the current proof frontier. No output is a proof input."""
from collections import Counter
from pathlib import Path
from orbit_counts import counts
from table_count import expected

def grouped():
    modules = set(Path('pair_modules.txt').read_text().split()) | {'EdgePair211'}
    cases = list(counts())
    old = list(expected())
    assert len(cases) == len(old) == 83
    for (k,m,e,f,d,h,l,b,n),(name,original) in zip(cases,old):
        assert name==f"{k}_{m}_{e}{f}{d}{h}{l}"
        if k==1:
            group='single'
        elif k==2:
            module=('EdgeLinked' if e else 'EdgePair')+f'{m}{d}{h}'
            group='pair-checked' if d==0 or module in modules else 'pair-open'
        else:
            group='triple-analytic' if d+h+l<=3 else 'triple-palette' if max(d,h,l)<=2 else 'triple-open'
            if max(d,h,l)==3 and d+h+l<=6:
                group='triple-private'
        yield group,original,b*original,n,b*n

if __name__=='__main__':
    c=Counter()
    for group,*values in grouped():
        for i,v in enumerate([1]+values):
            c[group,i]+=v
    print('class entries original_tables original_tests ordered_tables ordered_tests')
    for group in sorted({g for g,_ in c}):
        print(group,*(c[group,i] for i in range(5)))
