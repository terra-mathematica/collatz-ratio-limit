"""Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3.

Exact arithmetic checks of a few model interfaces in PositiveGapAudit.lean.
Run with standard Python 3.10+ and assertions enabled. These finite checks
test the conventions only. No limiting assertion is inferred.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache


@lru_cache(maxsize=None)
def binary(n, y):
    """One edge at a time, retaining path multiplicity on returns."""
    assert n > 0 and 0 < y <= 1
    count, exit_mass = 1, Q(0)
    if 2*y <= 1:
        m, r = binary(2*n, 2*y)
        count += m
        exit_mass += r/2
    else:
        # Among the gaps with an initial doubling, no further gaps pass.
        # At the doubled label v all legal gaps sum to 0,1,2 by v mod 3.
        exit_mass += Q(2*n % 3, 2)
    if n % 3 == 2:
        m, r = binary((2*n-1)//3, 2*y/3)
        count += m
        exit_mass += 3*r/2
    return count, exit_mass


def positive_gaps(n, y):
    """Enumerate chronological gap lists using a single affine congruence."""
    count, exit_mass = 0, Q(0)
    balance = Q(1)
    stack = [(1, 1, 0)]  # 3^k, 2^(sum of k gaps), offset numerator
    while stack:
        p, q, num = stack.pop()
        v, rem = divmod(q*n-num, p)
        assert not rem and v > 0
        balance += Q(p, q)*(v % 3-1)
        h = y*q/p
        assert h <= 1
        power = 2
        while h*power <= 2:
            count += 1
            if (power*q*n-(power*num+p)) % (3*p) == 0:
                stack.append((3*p, power*q, power*num+p))
            power *= 2
        # The first rejected exponent has power 2^a = power. If either
        # congruence holds, later rejected legal exponents advance by two.
        for b in (power, 2*power):
            if (b*q*n-(b*num+p)) % (3*p) == 0:
                exit_mass += Q(3*p, b*q)*Q(4, 3)
    assert exit_mass == balance
    return count, exit_mass


def digit_law(k):
    """Direct cumulative-exponent law, folded over the order of 2 mod 3^k."""
    if k == 0:
        return [Q(1)]
    m, order = 3**k, 2*3**(k-1)
    assert pow(2, order, m) == 1
    weights = [(a, Q(2**(order-a), 2**order-1)) for a in range(1, order+1)]
    states = {(0, 0): Q(1)}
    for j in range(k):
        new = defaultdict(Q)
        for (z, s), v in states.items():
            for a, w in weights:
                t = (s+a) % order
                new[((z+3**j*pow(2, -t, m)) % m, t)] += v*w
        states = new
    density = [Q(0)]*m
    for (z, _), v in states.items():
        density[z] += m*v
    return density


def digit_inverse(prev):
    """Recursive positive-gap transfer over the first legal inverse gap."""
    m = 3*len(prev)
    order = 2*len(prev)
    current = [Q(0)]*m
    for n in range(m):
        for a in range(1, order+1):
            t = (pow(2, a, m)*n-1) % m
            if t % 3 == 0:
                current[n] += 3*Q(2**(order-a), 2**order-1)*prev[t//3]
    return current


def main():
    if not __debug__:
        raise RuntimeError('Run without the -O option')
    heights = sorted({Q(i, j) for j in range(1, 13) for i in range(1, j+1)}
                     | {Q(1, 2**k) for k in range(1, 7)})
    for n in range(1, 65):
        for y in heights:
            m, r = binary(n, y)
            assert (m, r) == positive_gaps(n, y)
            if n % 3 == 0:
                assert r == 0
            else:
                assert 0 < r <= 2*y*m and y*m <= 40*r
    print(f'Binary and chronological-gap counts, full exits and signed balances agree '
          f'on {64*len(heights)} cases (roots 1 to 64 and {len(heights)} heights).')
    for n, y in ((1, Q(1)), (1, Q(1, 2)), (5, Q(5, 6)), (3, Q(1, 4))):
        m, r = binary(n, y)
        print(f'n={n} y={y} M={m} R={r}')
    density = digit_law(0)
    assert density == [Q(1)]
    for k in range(1, 5):
        d = digit_law(k)
        assert d == digit_inverse(density)
        assert sum(d) == 3**k
        assert all((v > 0) == (n % 3 != 0) for n, v in enumerate(d))
        assert all(sum(d[n::len(density)]) == 3*v for n, v in enumerate(density))
        density = d
        print(f'k={k}: {len(d)} normalized densities agree. '
              f'Total mass 1. First unit density {d[1]}')


if __name__ == '__main__':
    main()
