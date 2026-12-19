"""Exhaust all two-element palettes avoiding a=0 on three nonadjacent children.
This checks a limitation of a color-independent bound, not lattice feasibility.
"""
from fractions import Fraction
from itertools import combinations, product
from math import prod

def counts(palettes):
    return tuple(prod(len(A) - (c in A) for A in palettes) for c in range(5))

def main():
    rows = []
    for palettes in product(combinations(range(1,5), 2), repeat=3):
        t = counts(palettes)
        zp, zq = sum(t) - t[0], sum(t) - t[1]
        assert zp <= zq
        assert 4*zq >= 5*8 + 2*t[0]
        rows.append((Fraction(t[0],zq), palettes, t))
    ratio, palettes, t = max(rows)
    assert ratio == Fraction(4,7)
    assert 2*ratio > Fraction(124,125)
    assert t[0] == t[1] == 8
    print(len(rows), palettes, t, ratio, 2*ratio)

if __name__ == '__main__':
    main()
