"""Small direct check of the integer definitions in MaximalRecords.lean.
Terra Mathematica, 29 December 2026. Prepared with extensive assistance from OpenAI's ChatGPT 6.3.
This checks finite identities only. No inference about escape or convergence is made.
"""
from itertools import product


def check(limit=512):
    starts = [set() for _ in range(2*limit + 1)]
    for x in range(1, 2*limit+1):
        p, q, v = 1, 1, x
        u, d = 0, 1
        for t in range(2*limit):
            if p*d >= q*u:
                u, d = p, q
                if x <= v <= 2*limit and t < v:
                    starts[v].add(x)
            b = v % 2
            v = (3*v+1)//2 if b else v//2
            p *= 3 if b else 1
            q *= 2
    total_pairs = 0
    repeated = 0
    for y in range(1, limit+1):
        roots = range(y+1, 2*y+1)
        dominated = {n for m in roots for n in starts[m] if y < n < m}
        maximal = set(roots) - dominated
        pairs = set()
        for n in roots:
            pairs.update(product(starts[n], repeat=2))
        survivors = {p for n in maximal for p in product(starts[n], repeat=2)}
        assert survivors == pairs
        assert sum(len(starts[n]) for n in maximal) <= 2*y
        assert sum(len(starts[n])**2 for n in maximal) == len(pairs)
        total_pairs += len(pairs)
        repeated += sum(len(starts[n])**2 for n in roots) - len(pairs)
    print(f'Checked all {limit} intervals (Y,2Y] with 1 <= Y <= {limit}.')
    print(f'Sum of distinct ordered pair counts across intervals: {total_pairs}')
    print(f'Extra counts from summing over all roots without removal: {repeated}')


if __name__ == '__main__':
    check()
