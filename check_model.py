#!/usr/bin/env python3
"""Exact finite checks for the dictionary in MODEL-AUDIT.md.

Python 3.8+ with no external packages. Two independent enumerations of the
model, neither calling Lean. A depth bound counts odd steps (including an exit
letter for the front). All terminal even steps and all last overshoots count.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

DEPTH = 6


def direct_tree(y, z, depth):
    """Traverse the two inverse edges from (y,z), omitting no even tails."""
    kept, front = 0, Q(0)
    stack = [(y, z, depth)]
    while stack:
        h, x, left = stack.pop()
        kept += 1
        if 2*h <= 1:
            stack.append((2*h, 2*x, left))
        elif left and x % 3:
            # At the last retained vertex on this doubling run, count every
            # possible odd step after one or more forbidden doublings.
            # 2^j x = 2 mod 3 first at j=1 or 2, and then every two steps.
            # The first weight is 3y/(2^(j+1) h). Sum the ratio-1/4 tail.
            front += y/h if x % 3 == 1 else y/(2*h)
        if left and x % 3 == 2:
            stack.append((2*h/3, (2*x-1)//3, left-1))
    return kept, front


def compressed(y, depth):
    """Enumerate chronological words, tabulating their congruences at once."""
    size = 3**depth
    kept, front = [0]*size, [Q(0)]*size
    surviving_probability = Q(0)
    stack = [(0, 0, 0)]  # number of odd letters, total edge count, numerator
    while stack:
        n, d, b = stack.pop()
        m = 3**n
        z0 = b * pow(2**d, -1, m) % m if n else 0
        # The number of integers k >= 0 with 2^k <= 1/Y.
        run = ((m*y.denominator)//((2**d)*y.numerator)).bit_length()
        for z in range(z0, size, m):
            kept[z] += run
        if n == depth:
            surviving_probability += Q(1, 2**d)
            continue
        a = 1
        while y * 2**(d+a) / (3*m) <= Q(2, 3):
            stack.append((n+1, d+a, (2**a)*b+m))
            a += 1
        # After the first rejected gap a, the cylinder for gap a+2k is
        # constant. The same holds for a+1+2k. Sum both families exactly.
        for gap in (a, a+1):
            t = (2**gap)*b + m
            residue = t * pow(2**(d+gap), -1, 3*m) % (3*m)
            weight = Q(3*m, 2**(d+gap)) * Q(4, 3)
            for z in range(residue, size, 3*m):
                front[z] += weight
    if sum(front)/size + surviving_probability != 1:
        raise ValueError(f'Incorrect exit probability at y={y}')
    return kept, front


def check_sources():
    """When run inside the project, identify the exact Lean source set."""
    root = Path(__file__).resolve().parent / 'analytic'
    if not (root / 'RatioLimit' / 'Analytic.lean').is_file():
        print('Standalone mode. No local Lean source comparison.')
        return
    files = [root / 'RatioLimit.lean', root / 'Audit.lean']
    for lib in ('RatioLimit', 'TaoCollatz'):
        files.extend((root / lib).rglob('*.lean'))
    entries = [sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix()+'\n'
               for p in sorted(files)]
    digest = sha256(''.join(entries).encode('utf-8')).hexdigest()
    print(f'Lean source set ({len(files)} files): {digest}')
    if digest != '2f90fbd2439c55f3b5a06e8ad63cdb2c629b9331c7c1bc607268ea252b5c93bc':
        raise ValueError('Different Lean source set. Recheck the comparison for this version.')


def main():
    check_sources()
    heights = {Q(3**k, 2**m) for k in range(7) for m in range(13)
               if Q(1, 16) <= Q(3**k, 2**m) <= 1}
    heights.update([Q(2, 3), Q(1, 7), Q(1, 9)])
    for y in sorted(heights):
        kept, front = compressed(y, DEPTH)
        for z, pair in enumerate(zip(kept, front)):
            direct = direct_tree(y, z, DEPTH)
            if direct != pair:
                raise ValueError(f'y={y}, z={z}: tree {direct} vs words {pair}')
    print(f'Agreed for M and R in {len(heights)*3**DEPTH:,} cases '
          f'({len(heights)} heights, {3**DEPTH} residues, at most {DEPTH} odd steps).')
    for y, z, expected in [(Q(1), 5, (2, Q(1, 2))), (Q(1, 2), 7, (3, Q(1, 4))),
                           (Q(1, 2), 3, (2, Q(0)))]:
        if direct_tree(y, z, DEPTH) != expected:
            raise ValueError(f'Boundary check failed at y={y}, z={z}')
    print('Cap equality, overshoot tails and nonunit test passed.')
    # The first two geometric gaps determine the Syracuse residue modulo 9.
    # Gap 1 is periodic mod 6, gap 2 mod 2. Sum each infinite class.
    masses = [Q(0)]*9
    for a in range(1, 7):
        for b in (1, 2):
            r = (pow(2**a, -1, 9) + 3*pow(2**(a+b), -1, 9)) % 9
            masses[r] += Q(1, 2**(a+b)) * Q(64, 63) * Q(4, 3)
    if sum(masses) != 1 or 9*masses[5] != Q(4, 7):
        raise ValueError('Syracuse residue check failed')
    print('On 5 mod 9 at y=1: R=1/2, conditional mean of rho=4/7.')


if __name__ == '__main__':
    main()
