#!/usr/bin/env python3
"""Independent exact checks and first-exit values for the height-one census.

Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3.
Run from the folder containing height_one.csv. Python 3 standard library.
"""
from csv import DictReader, writer
from fractions import Fraction


def records(N):
    """Integer forward records via direct cross-multiplication of gains."""
    out = [[] for _ in range(N+1)]
    for x in range(1, N+1):
        v, t, num = x, 0, 1
        best_num, best_t = 0, 0
        seen = set()
        while v <= N and v not in seen:
            seen.add(v)
            if (num << best_t) > (best_num << t):
                best_num, best_t = num, t
                out[v].append((x, t))
            if v % 2:
                num *= 3
                v = (3*v+1)//2
            else:
                v //= 2
            t += 1
    return out


def binary(n):
    """Each binary edge extends the inverse path by a single shortcut step."""
    pending = [(n, 0, 1)]
    visits = []
    R = Fraction()
    while pending:
        v, t, num = pending.pop()
        visits.append((v, t))
        assert 1 <= v <= n and 1 << t <= num
        if 2 << t <= num:
            pending.append((2*v, t+1, num))
        elif v % 3:
            R += Fraction(num, 1 << (t+(v % 3 == 2)))
        if v % 3 == 2:
            pending.append(((2*v-1)//3, t+1, 3*num))
    return sorted(visits), R


def gaps(n):
    """Direct runs of doublings and all legal gaps, including the rejected tail."""
    pending = [(n, 0, 1)]
    visits = []
    R = Fraction()
    while pending:
        v, t, num = pending.pop()
        q = num.bit_length()-1-t
        assert q >= 0
        visits.extend((v << j, t+j) for j in range(q+1))
        if v % 3 == 0:
            continue
        a = 1
        while True:
            if (v << a) % 3 == 1:
                if (1 << (t+a)) > 2*num:
                    R += Fraction(4*num, 1 << (t+a))
                    break
                pending.append((((v << a)-1)//3, t+a, 3*num))
            a += 1
    return sorted(visits), R


def examine(n):
    visits, R = gaps(n)
    assert binary(n) == (visits, R)
    assert len(set(x for x, _ in visits)) == len(visits)
    d = (n-1).bit_length()
    age = max(t for _, t in visits)
    at_d = any(t == d for _, t in visits)
    assert at_d == (age >= d)
    return visits, R, age, at_d and n%27 in (17, 26)


def check_small(rows):
    a0 = min(12, len(rows)-1)
    fwd = records(2**a0)
    for a in range(a0+1):
        hi = 2**a
        stats = {"pair": 0, "watch": 0, "watch17": 0, "watch26": 0,
                 "all_M_sum": 0, "max_depth": 0}
        best = {"all": Fraction(), "off": Fraction()}
        for n in range(hi//2+1, hi+1):
            visits, R, age, watch = examine(n)
            assert fwd[n] == visits
            stats["pair"] += n%27 in (17, 26)
            stats["watch"] += watch
            stats["watch17"] += watch and n%27 == 17
            stats["watch26"] += watch and n%27 == 26
            M = len(visits)
            stats["all_M_sum"] += M
            stats["max_depth"] = max(stats["max_depth"], age)
            for prefix in ("all", "off"):
                if prefix == "off" and watch:
                    continue
                if Fraction(M, n) > best[prefix]:
                    best[prefix] = Fraction(M, n)
                    stats[prefix+"_argmax"] = n
        for key, value in stats.items():
            assert int(rows[a][key]) == value, (a, key)
    print(f"Forward, inverse binary and gap records agree for every root 1..{2**a0}.")
    print(f"First-exit masses and census fields checked for octaves 0..{a0}.")


def report(rows):
    count = 0
    with open("selected_R.csv", "w", newline="") as stream:
        w = writer(stream, lineterminator="\n")
        w.writerow(["a", "sample", "n", "M", "depth", "watch", "R_numerator",
                    "R_denominator", "R_over_n", "M_over_n"])
        for a, row in enumerate(rows):
            assert int(row["a"]) == a and int(row["upper"]) == 2**a
            for key in ("all", "off"):
                n = int(row[key+"_argmax"])
                visits, R, age, watch = examine(n)
                assert len(visits) == int(row[key+"_M"])
                assert age == int(row[key+"_depth"])
                assert key == "all" or not watch
                w.writerow([a, key, n, len(visits), age, int(watch), R.numerator,
                            R.denominator, f"{float(R/n):.12f}", f"{len(visits)/n:.12f}"])
                count += 1
    print(f"Binary and gap counts, maximum age and exact R agree in {count} selected rows.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    with open("height_one.csv", newline="") as stream:
        rows = list(DictReader(stream))
    check_small(rows)
    report(rows)
