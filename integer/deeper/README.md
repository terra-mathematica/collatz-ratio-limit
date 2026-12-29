# Two deeper tests at height one

Terra Mathematica · 29 December 2026 · Computational supplement. OpenAI's ChatGPT 6.3 was used extensively to develop, test and explain this computation.

In the octave $2^{a-1}<n\le2^a$, write $L(n)$ for the greatest admitted inverse depth, including time zero. We require $n\bmod27\in\{17,26\}$ and compare two thresholds.

* candidate3 requires $L(n)\ge 3a$.
* candidate13over2 requires $L(n)\ge\lceil13a/2\rceil$.

The census covers all $1\le n\le2^{30}$. The first 16 columns of deep_sieve.csv reproduce height_one.csv in the companion census. Each additional group records the depth cutoff, number passing, split into the two residues, whether the smallest global maximizer qualifies, number of qualifying maximizers including ties, and the maximum outside the test. The field all_ties counts all maximizers including the first. Ratios always mean $M(1,n)/n$ and use integer cross multiplication before decimal display. Maximizers refer to a single octave.

In the last octave, 2,197 roots pass the first test and five pass the second. The overall maximizer is 827370449 at depth 198. The off-test maxima are respectively $3668/589687766$ and $37880/621849635$. In deep_list.csv there are 12 roots passing the second test across all 31 octaves. These finite results give no asymptotic conclusion.

## Independent traversal

The original program descends one binary edge at a time. This C++17 run iterates legal gaps instead. At a block start $v$ after $t$ steps with $p$ odd inverses, put $b=\lfloor\log_2(3^p)\rfloor$. A run of doublings contributes all depths $t$ through $b$. Each possible next odd inverse ends a gap of length $g\in[1,b-t+1]$ with $2^g v\equiv1\bmod3$. It leads to $(2^g v-1)/3$. This partitions the binary tree exactly. We check that encountering a run covering the tested depth agrees with the greatest depth test. The code checks the label at the end of each run is at most $n$, hence $2^g v\le2n\le2^{31}$ in all shifts. The powers used for logarithms have integer limbs.

The Python check compares all shared fields against the original CSV and recomputes selected roots by binary inversion using exact integer powers. It also recomputes the full census independently through $2^{15}$. Use a C++17 compiler and Python 3, from this directory. The argument to check_deep.py is the location of the original census table.

~~~bash
set -euo pipefail
g++ -std=c++17 -Wall -Wextra -O3 -o deep_sieve deep_sieve.cpp
./deep_sieve 30 deep_list.csv > deep_sieve.csv 2> deep_sieve.txt
python3 check_deep.py ../census/height_one.csv > check_deep.txt
~~~

For a shorter run use 20 in place of 30. This recomputes the first 21 rows. The comparison accepts a prefix of the original table.
