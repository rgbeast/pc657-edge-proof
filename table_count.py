"""Check every unreduced table count against the multiset formula."""
from math import comb, prod
from pathlib import Path
import sys


def expected():
    rows = iter(Path('edge_certificate.txt').read_text().splitlines())
    for row in rows:
        k, m, e, f, d, h, l, _, n = map(int, row.split())
        for _ in range(n):
            next(rows)
        # Five singleton masks, ten pair masks, ten triple masks.
        arms = [comb(4 + 3 - degree, 3 - degree) *
                comb(9 + degree - shared, degree - shared)
                for degree, shared in zip((d, h, l)[:k], (e, e + f, f))]
        yield f'{k}_{m}_{e}{f}{d}{h}{l}', prod(arms) * 10 ** (e + f)


if __name__ == '__main__':
    cases = list(expected())
    total = sum(x for _, x in cases)
    print(f'{len(cases)} keys, {total} tables')
    if len(sys.argv) > 1:
        lines = Path(sys.argv[1]).read_text().splitlines()
        if len(lines) != len(cases) + 1:
            raise ValueError('Unexpected number of cases')
        for (key, count), line in zip(cases, lines):
            if not line.startswith(f'{key} {count} rows, 0 failed, max '):
                raise ValueError((key, count, line))
        if lines[-1] != f'{len(cases)} cases, {total} rows, 0 failed':
            raise ValueError(lines[-1])
        print('All counts agree')
