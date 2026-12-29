# Exact height-one census

Terra Mathematica · 29 December 2026 · Computational supplement

OpenAI's ChatGPT 6.3 was used extensively to develop, test and explain this computation. It concerns the height-one model in the [ratio-limit repository](https://github.com/terra-mathematica/collatz-ratio-limit) and the companion UniformSieve.lean. These finite checks give no asymptotic conclusion.

## Recorded run

* The inverse count covers every integer $1\le n\le2^{30}$.
* A forward sweep gives the same count and largest age for every $n\le2^{24}$.
* Three Python methods give identical full lists of sources and ages through $2^{12}$. Two independent summations of $R_1(n)$ also agree there and at all 62 reported maximizers, with possible duplicates across samples.

The rows of height_one.csv are octaves $2^{a-1}<n\le2^a$ starting with the singleton $n=1$. The pair columns concern residues 17 and 26 modulo 27. The watch test requires one of these residues and an admitted path of length $a$. The watch17 and watch26 columns split this count. The fields all_M_sum and max_depth are the octave total of $M(1,n)$ and the greatest admitted depth anywhere in that octave.

The all and off groups maximize $M(1,n)/n$ over the whole octave and over its complement of the watch set, respectively. Ties use the smallest root. Each group reports that root, its count, its greatest admitted depth and the rounded ratio. The file selected_R.csv gives exact first-exit numerator and denominator at those same roots, plus rounded ratios. It does not maximize $R_1(n)/n$.

In the last octave, 305,632 roots pass the watch test, out of 536,870,912. The maximum ratio is $69362/827370449$ and the maximum outside the watch set is $217/536996222$. The octave maxima fluctuate. For example, the maximum grows from octave 25 to 26.

## Why the enumerations agree

Write $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. For $t$ shortcut steps with $p$ odd departures the gain is $G_t=3^p/2^t$. Each source is counted at time zero and at each new gain record, assigning the count to the terminal label. Distinct times cannot tie, by coprimality. A gain record is a label record, because the exact suffix map is its gain times the previous label plus a nonnegative correction. Thus no start above $N$ contributes to roots at most $N$, and a forward path can stop at the first label above $N$ or at its first repeat. After a repeat all future labels were already seen.

In reverse order, begin at $n$ with height one. The current height at depth $t$ is $2^t/3^p$. Inverting an even departure doubles both the label and the height, admissible when the new height is at most one. The odd inverse at $v$ exists for $v\equiv2\bmod3$, has label $(2v-1)/3$ and multiplies height by $2/3$, so is always admissible then. The height constraint on every reverse prefix says that every corresponding forward suffix has gain at least one. This is precisely the forward record condition. Every reverse path uses distinct positive labels at most $n$, hence the finite trees terminate. The largest depth is at least $a$ precisely when some node is at depth $a$, by truncating a reverse path. The code checks both versions.

The link to the original gap words is exact. Each odd inverse ends a block of $a-1$ doublings followed by one odd inverse, with block length $a\ge1$. The block sends a label $v$ to $(2^a v-1)/3$ and multiplies the height by $2^a/3$. Its final height being at most $2/3$ is equivalent to all intermediate heights being at most one. A remaining run of doublings may have length zero. Counting all allowed lengths is exactly the run-length factor in $M(1,n)$.

## First-exit summation

At a block start $v$ of depth $t$, with $p$ completed odd inverses, put $q=\lfloor\log_2(3^p)\rfloor-t$. The final allowed doubling goes to $w=2^q v$. For $3\mid v$ there is no legal next gap. Otherwise let $a$ be the first rejected legal length. It is the smallest integer at least $q+2$ with $2^a v\equiv1\bmod3$. The full tail of rejected lengths contributes

$$
 \sum_{j\ge0}3^{p+1}2^{-t-a-2j}=4\cdot3^p2^{-t-a}.
$$

Equivalently one can work directly at the binary boundary vertex $w$. Add $3^p/2^{t+q}$ for $w\equiv1\bmod3$, half that for $w\equiv2\bmod3$, and zero otherwise. The Python check uses both summations and compares exact fractions.

## Reproduce

Run in this directory with a C++17 compiler and standard Python 3.

~~~bash
set -euo pipefail
g++ -std=c++17 -Wall -Wextra -O3 -o height_one height_one.cpp
./height_one 30 24 > height_one.csv 2> height_one.txt
python3 check_height_one.py > check_height_one.txt
~~~

For a smaller run use the arguments 20 12. The two arguments set the largest inverse octave and the largest octave also checked forward. Forward storage is roughly twelve bytes per possible root, about 192 MiB at exponent 24. C++ computes comparison thresholds using integer powers of three in base $2^{32}$, and compares ratios by exact 64-bit cross products. The largest supported exponent is 30. The Python forward check uses direct big-integer comparisons. Only decimal output is rounded.
