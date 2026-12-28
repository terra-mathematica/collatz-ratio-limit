"""Optional arithmetic companion to RL.walk_constant_error. Outside Lean.

Let W_n be the average minimum prefix product for factors 2 and 2/3.
Partition the words by the first time t that the running product drops
strictly below one. If it never does, the minimum is 1. At a first drop
with k factors of 2/3 the minimum is the product 2^t / 3^k times the
minimum on the remaining n-t letters (including their empty prefix).
A given prefix has probability 2^(-t). This gives an integer recursion
for 6^n W_n with a term 2^t 3^(t-k) per first-dropping prefix of length t.
"""

from fractions import Fraction as Q
from itertools import product


def scaled_means(n):
    powers = [3**i for i in range(n + 1)]
    surviving = [1]  # counts by number of 2/3 factors
    drop = []  # nonzero pairs (t, scaled contribution per suffix)
    means = [1]
    for t in range(1, n + 1):
        next_counts = [0] * (len(surviving) + 1)
        for k, count in enumerate(surviving):
            next_counts[k] += count  # multiplier 2
            if (1 << t) >= powers[k+1]:
                next_counts[k+1] += count  # multiplier 2/3
            elif count:
                drop.append((t, (count << t) * powers[t-k-1]))
        surviving = next_counts
        means.append(sum(surviving) * powers[t] +
                     sum(a * means[t-j] for j, a in drop))
    return means


def brute(n):
    total = Q(0)
    for word in product((Q(2), Q(2, 3)), repeat=n):
        height = lowest = Q(1)
        for factor in word:
            height *= factor
            lowest = min(height, lowest)
        total += lowest
    return total / (1 << n)


def log_bounds(m):
    # log(4/3) = 2 atanh(1/7). Bound the tail by a geometric series.
    x = Q(1, 7)
    lower = sum(2 * x**j / j for j in range(1, 2*m, 2))
    tail = 2 * x**(2*m+1) / ((2*m+1) * (1 - x*x))
    return lower, lower + tail


def bounds(n):
    means = scaled_means(n)
    for j in range(min(n, 10) + 1):
        if Q(means[j], 6**j) != brute(j):
            raise ArithmeticError(f"Failed direct enumeration at n={j}")
    # q^2 = (2 + sqrt(3))/4. The following rational is an upper bound.
    r = Q(29, 30)
    s = 4*r*r - 2
    if not (s > 0 and s*s > 3 and r < 1):
        raise ArithmeticError("Invalid bound on q")
    lo, hi = log_bounds(24)
    w = Q(means[n], 6**n)
    return 2 * max(Q(0), w - 2*r**n) / hi, 2 * w / lo


def decimal(i, digits):
    return f"{i // 10**digits}.{i % 10**digits:0{digits}d}"


if __name__ == "__main__":
    n, digits = 1500, 20
    a, b = bounds(n)
    low = (10**digits * a) // 1
    high = -((-10**digits * b) // 1)
    print("Optional rational calculation outside Lean")
    print(f"Direct enumeration agrees for lengths 0 to 10. Horizon {n}.")
    print(f"{decimal(low,digits)} <= cStar <= {decimal(high,digits)}")
