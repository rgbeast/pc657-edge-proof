"""Independent finite check of the local compensation inequality in Alternatives.lean."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from fractions import Fraction

colors = range(5)


@cache
def count(c, d, i, j, x, y):
    # Enumerate the two middle colors directly, with no symmetry reductions.
    return sum(
        a != b and a not in (c, i, x) and b not in (d, j, y)
        for a, b in product(colors, repeat=2)
    )


def slack(f, g):
    return 7 * g - f - 4 * abs(f - 2 * g)


def main():
    checked = bad = partners = 0
    minimum = None
    for c, d, i, j, k, l, x, y in product(colors, repeat=8):
        f, g = count(c, d, i, j, x, y), count(c, d, k, l, x, y)
        checked += 1
        if slack(f, g) >= 0:
            continue
        bad += 1
        assert sorted((f, g)) == [2, 7]
        for r in colors:
            if x == r:
                continue
            a, b = count(c, d, i, j, r, y), count(c, d, k, l, r, y)
            total = slack(f, g) + slack(a, b)
            assert total >= 0, (c, d, i, j, k, l, x, y, r)
            minimum = total if minimum is None else min(minimum, total)
            partners += 1
    print(f"{checked} tuples, {bad} negative terms, {partners} alternatives")
    print(f"Minimum combined slack = {minimum}")


def square():
    """Maximize output-column TV over all proper 2x2 rims with only the left rail varied."""
    pairs = list(permutations(colors, 2))
    best = Fraction()
    checks = 0
    # Rename the first top cap 0. The first bottom cap is then 0 or, up to symmetry, 1.
    for d, top, bottom, (u, v) in product((0, 1), colors, colors, pairs):
        if top == 0 or d == bottom:
            continue
        outputs = [(x, y) for x, y in pairs if x not in (top, u) and y not in (bottom, v)]
        rows = {a: [count(0, d, *a, x, y) for x, y in outputs] for a in pairs}
        for a, b in combinations(pairs, 2):
            checks += 1
            f, g = rows[a], rows[b]
            F, G = sum(f), sum(g)
            tv = Fraction(sum(abs(G*p - F*q) for p, q in zip(f, g)), 2*F*G)
            if tv > best:
                best = tv
                witness = ((0, top), (d, bottom), (u, v), a, b, outputs, f, g)
    assert best == Fraction(11, 31)
    print(f"{checks} square comparisons, maximum TV = {best}")
    print("Top, bottom, right, two left pins, outputs, counts", witness)


def independent_components(n):
    """Check the product example by enumerating proper lattice extensions."""
    sites = [(x, 2*j) for j in range(n) for x in (0, 1)]
    exterior = {(x+dx, y+dy) for x, y in sites
                for dx, dy in ((0, 1), (0, -1), (1, 0), (-1, 0))} - set(sites)
    scope = exterior | set(sites)
    edges = [(u, v) for u, v in combinations(scope, 2)
             if abs(u[0]-v[0]) + abs(u[1]-v[1]) == 1]
    rows = []
    for incoming in (3, 4):
        pins = {(x, 2*j-1): (x+j) % 2 for x in (0, 1) for j in range(n+1)}
        for j in range(n):
            pins[-1, 2*j] = incoming
            pins[2, 2*j] = 2
        assert pins.keys() == exterior
        counts = Counter()
        for assignment in product(colors, repeat=len(sites)):
            c = pins | dict(zip(sites, assignment))
            if all(c[u] != c[v] for u, v in edges):
                counts[assignment[1::2]] += 1
        assert counts == {out: 2**out.count(incoming) for out in product((3, 4), repeat=n)}
        rows.append(counts)
    tv = Fraction(sum(abs(rows[0][x]-rows[1][x]) for x in rows[0]), 2*3**n)
    assert tv >= 1 - Fraction(17, 18)**n
    print(f"{n} independent components, {3**n} extensions per boundary, TV = {tv}")


if __name__ == "__main__":
    main()
    square()
    for n in range(1, 4):
        independent_components(n)
