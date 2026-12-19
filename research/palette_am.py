"""Exact finite diagnostics for a single product of three child palettes.
The layer constraints by themselves do not imply lattice realizability.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import prod

def test(A):
    t = [prod(len(B - {c}) for B in A) for c in range(5)]
    T,U = t[:2]
    P,Q = sum(t)-T,sum(t)-U
    B = prod(map(len,A))
    assert 7*B + 2*T <= 4*Q + 2*U
    if P > Q:
        return
    assert 9*T <= 4*Q+2*U
    assert F(9,10)*P*Q - (F(13,50)*T+F(6,5)*U)*Q - F(19,10)*T*(T-U) >= (
        F((75*U-22*T)**2,15000)+F(839*T*T,60000))
    cost = F(0)
    for c in range(1,5):
        excess = F(t[c],P) - (0 if c==1 else F(t[c],Q))
        charge = sum(2*(1-F(len(B-{0,c}),max(len(B-{0}),len(B-{c})))) for B in A)
        if all(0 not in B for B in A):
            r = F(3,5) if c==1 else F(3,4)
            assert t[c]*charge <= 2*r**4*T+(6-8*r)*t[c]
        cost += excess*charge
    return cost

def main():
    palettes = [set(A) for k in range(2,6) for A in combinations(range(5),k)]
    best = {}
    count = 0
    for A in combinations_with_replacement(palettes,3):
        count += 1
        value = test(A)
        if value is None:
            continue
        n = sum(0 in B for B in A)
        if n not in best or value > best[n][0]:
            best[n] = value,A
    print(count, 'unordered palette triples')
    for k in sorted(best):
        print(k, 'palettes admitting 0, maximum charge', *best[k])
    assert best[0][0] <= F(9,10)
    assert all(v[0] < F(9,10) for v in best.values())

if __name__=='__main__':
    main()
