"""Finite adversarial checks for the separate steps of boundary_growth.md.

No sampling or external library. This does not verify the large-block input.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def neighbors(p):
    x, y = p
    return {(x+1, y), (x-1, y), (x, y+1), (x, y-1)}


def rim(w):
    return set().union(*(neighbors(p) for p in w)) - w


def dist(x, y):
    return abs(x[0]-y[0]) + abs(x[1]-y[1])


def extensions(w, pins):
    """Crossing-edge convention. Ignore edges joining two fixed colors."""
    order = sorted(w, key=lambda z: (len(neighbors(z) & w), z))
    earlier = {z: neighbors(z) & (set(pins) | set(order[:i])) for i, z in enumerate(order)}
    a = pins.copy()

    def fill(i):
        if i == len(order):
            yield a
            return
        v = order[i]
        used = {a[p] for p in earlier[v]}
        for color in range(5):
            if color not in used:
                a[v] = color
                yield from fill(i+1)

    yield from fill(0)


def layers(w, pins, groups):
    counts = [Counter() for _ in groups]
    for a in extensions(w, pins):
        for row, group in zip(counts, groups):
            row[tuple(a[z] for z in group)] += 1
    assert all(counts)
    return counts


def verify_ratios(counts):
    """Group all pairs of supported words differing at a single site."""
    best = Fraction(1)
    for i in range(len(next(iter(counts)))):
        ranges = {}
        for word, mass in counts.items():
            key = word[:i] + word[i+1:]
            lo, hi = ranges.get(key, (mass, mass))
            ranges[key] = min(lo, mass), max(hi, mass)
        for lo, hi in ranges.values():
            best = max(best, Fraction(hi, lo))
    assert best <= 5**4
    return best


def tv(a, b):
    s, t = sum(a.values()), sum(b.values())
    return Fraction(sum(abs(t*a[k]-s*b[k]) for k in a.keys() | b.keys()), 2*s*t)


def check_masks():
    sites = list(product(range(3), repeat=2))
    best = Fraction(1)
    cases = failed_support_near = 0
    for mask in range(1, 1 << len(sites)):
        w = {v for i, v in enumerate(sites) if mask >> i & 1}
        e = rim(w)
        # Choose an exterior site of maximum incidence, stressing interior holes.
        y = min(e, key=lambda v: (-len(w & neighbors(v)), v))
        groups = [tuple(sorted(x for x in w if dist(x, y) == r))
                  for r in range(1, max(dist(x, y) for x in w)+1)]
        for trial in range(2):
            u = {z: ((z[0]+z[1]) % 2 if not trial else (2*z[0]+z[1]**2) % 5) for z in e}
            v = dict(u)
            v[y] = (u[y]+2) % 5
            p, q = layers(w, u, groups), layers(w, v, groups)
            failed_support_near += p[0].keys() != q[0].keys()
            last = Fraction(1)
            for r, (group, a, b) in enumerate(zip(groups, p, q), 1):
                diff = tv(a, b)
                assert diff <= last, (w, y, r)
                last = diff
                if r == 1:
                    continue
                assert a.keys() == b.keys()
                sizes = [5-len({u[t] for t in neighbors(z) & e}) for z in group]
                expected = 1
                for k in sizes:
                    expected *= k
                assert len(a) == expected
                best = max(best, verify_ratios(a), verify_ratios(b))
                cases += 1
    print(f"511 masks, 1022 pin comparisons, {cases} distant layers, largest one-site mass ratio {best}")
    print(f"Negative control, layers next to the defect with different supports = {failed_support_near}")


def check_charges():
    sites = list(product(range(3), repeat=2))
    worst = [0, 0]
    for m in (1, 2, 3, 4):
        squares = [{(a+i, b+j) for i, j in product(range(m), repeat=2)}
                   for a, b in product(range(1-m, 3), repeat=2)]
        for mask in range(1, 1 << len(sites)):
            w = {v for i, v in enumerate(sites) if mask >> i & 1}
            cover, charges = Counter(), Counter()
            for q in squares:
                cover.update(q & w)
                charges.update(rim(q & w))
            assert all(cover[v] == m*m for v in w)
            assert all(charges[v] <= 4*m for v in w)
            assert all(charges[v] <= m*m+4*m for v in rim(w))
            worst[0] = max(worst[0], max(charges[v] for v in w))
            worst[1] = max(worst[1], max(charges[v] for v in rim(w)))
    print(f"2044 clipped-square collections, largest active and exterior charge counts {worst}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check_masks()
    check_charges()
