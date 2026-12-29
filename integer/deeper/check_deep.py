#!/usr/bin/env python3
"""Compare the deeper census with the original and audit its depth thresholds.

Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3.
Standard Python 3, with assertions enabled.
"""
from csv import DictReader
from fractions import Fraction
from pathlib import Path
from sys import argv

here = Path(__file__).resolve().parent
reference = Path(argv[1]) if len(argv) > 1 else here.parent / "census" / "height_one.csv"
table = here / "deep_sieve.csv"


def binary(n):
    """Direct binary test using exact integer powers, with no logarithms."""
    stack = [(n, 0, 1)]
    count, depth = 0, 0
    while stack:
        x, t, num = stack.pop()
        assert 1 <= x <= n and 1 << t <= num
        count += 1
        depth = max(t, depth)
        if (2 << t) <= num:
            stack.append((x*2, t+1, num))
        if x % 3 == 2:
            stack.append(((2*x-1)//3, t+1, num*3))
    return count, depth


def audit(rows, original):
    assert 1 <= len(rows) <= len(original)
    names = ("candidate3", "candidate13over2")
    for a, r in enumerate(rows):
        for k, v in original[a].items():
            if k.endswith("_over_n"):
                assert abs(Fraction(r[k])-Fraction(v)) <= Fraction(1, 10**12)
            else:
                assert r[k] == v, (a, k)
        data = {k:int(v) for k,v in r.items() if not k.endswith("_over_n")}
        assert data["a"] == a and data["upper"] == 2**a
        assert data["candidate13over2"] <= data["candidate3"] <= data["watch"]
        expected = (3*a, (13*a+1)//2)
        for key in ("all", "off", "off_candidate3", "off_candidate13over2"):
            n = data[key+"_argmax"]
            m, age = binary(n)
            assert n <= 2**a < 2*n
            assert data[key+"_M"] == m and data[key+"_depth"] == age
            assert abs(Fraction(m,n)-Fraction(r[key+"_M_over_n"])) <= Fraction(1,10**12)
            if key != "all":
                cut = a if key == "off" else data[key[4:]+"_cut"]
                assert n%27 not in (17,26) or age < cut
        for key, d in zip(names, expected):
            assert data[key+"_cut"] == d
            assert data[key+"_17"] + data[key+"_26"] == data[key]
            qual = data["all_argmax"]%27 in (17,26) and data["all_depth"] >= d
            assert data["all_argmax_in_"+key] == qual
            ties = data["all_ties_in_"+key]
            assert int(qual) <= ties <= data["all_ties"]-int(not qual)
            best = Fraction(data["all_M"],data["all_argmax"])
            off = Fraction(data["off_"+key+"_M"],data["off_"+key+"_argmax"])
            assert off <= best and (off < best) == (ties == data["all_ties"])
            if not qual:
                assert data["off_"+key+"_argmax"] == data["all_argmax"]
        if a > 15:
            continue
        pop = []
        for n in range(2**a//2+1, 2**a+1):
            m, age = binary(n)
            pop.append((n,m,age))
        best = max(Fraction(m,n) for n,m,_ in pop)
        ties = [x for x in pop if Fraction(x[1],x[0]) == best]
        assert len(ties) == data["all_ties"]
        for key,d in zip(names,expected):
            def hit(n,m,t):
                return n%27 in (17,26) and t >= d
            for z in (17,26):
                assert sum(n%27 == z and t >= d for n,m,t in pop) == data[key+"_"+str(z)]
            assert sum(hit(*x) for x in ties) == data["all_ties_in_"+key]
            cand = (x for x in pop if not hit(*x))
            n,m,t = max(cand,key=lambda x:Fraction(x[1],x[0]))
            assert n == data["off_"+key+"_argmax"]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    with reference.open(newline="") as stream:
        old = list(DictReader(stream))
    with table.open(newline="") as stream:
        rows = list(DictReader(stream))
    audit(rows, old)
    print(f"Compared all {len(old[0])} common fields over {len(rows)} octaves with height_one.csv.")
    print("Independently checked selected roots and both depth cuts in every row.")
    print(f"Enumerated all roots up to {2**min(15,len(rows)-1)} again by binary inversion in Python.")
    counts = [0]*len(rows)
    previous = 0
    with (here/"deep_list.csv").open(newline="") as stream:
        for record in DictReader(stream):
            a,n,z,m,t = (int(record[k]) for k in ("a","n","residue","M","depth"))
            assert previous < n and n <= 2**a < 2*n
            assert z == n%27 and z in (17,26) and 2*t >= 13*a
            assert binary(n) == (m,t)
            counts[a] += 1
            previous = n
    assert counts == [int(r["candidate13over2"]) for r in rows]
    print(f"Checked all {sum(counts)} individually listed roots with the deeper cutoff.")
