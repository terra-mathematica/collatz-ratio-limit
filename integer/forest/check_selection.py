"""Cross-check the single-tree selector against a forward search.
Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3.
No assumption on boundedness is used. All arithmetic is integral.
"""
from pathlib import Path
import csv


def pick(y):
    # At time zero y+1 qualifies. Reaching a smaller label prevents
    # a first eligible x from making any later record in the interval.
    for x in range(1, y+2):
        v, numerator, denominator, root = x, 1, 1, 0
        seen = set()
        while x <= v <= 2*y and v not in seen:
            seen.add(v)
            if numerator >= denominator:
                if v > y:
                    root = max(root, v)
                numerator = denominator = 1
            if v % 2:
                numerator *= 3
                v = (3*v+1)//2
            else:
                v //= 2
            denominator *= 2
        if root:
            return x, root
    raise AssertionError('missing source')


def verify_tree(n):
    # Independent gap expansion, integer powers only.
    stack = [(n, 0, 1)]
    count, depth, least = 0, 0, n
    while stack:
        v, t, p3 = stack.pop()
        least = min(least, v)
        while 2**t <= p3:
            assert 0 < v <= n
            count += 1
            depth = max(depth, t)
            if v % 3 == 2:
                stack.append(((2*v-1)//3, t+1, 3*p3))
            t += 1
            v *= 2
    return count, depth, least


def main():
    here = Path(__file__).parent
    with (here/'forest.csv').open() as f:
        rows = list(csv.DictReader(f))
    for a, raw in enumerate(rows, 1):
        row = {k: int(v) for k, v in raw.items()}
        y = 2**(a-1)
        assert row['Y'] == y and row['a'] == a
        x, n = pick(y)
        assert (x, n) == (row['pick_start'], row['pick_root'])
        assert verify_tree(n) == (row['pick_size'], row['pick_depth'], x)
        assert row['deep_pairs'] <= row['pairs'] <= (2*y)**2
        assert row['pick_size']**2 <= row['pairs']
    assert len(rows) == 30
    print('Forward single-tree selection and independent gap counts agree on all 30 dyadic intervals.')


if __name__ == '__main__':
    main()
