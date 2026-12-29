# Tests of the integer definitions

Terra Mathematica · 29 December 2026

Run `bash integer/forest/check.sh` at the repository root with Bash, Python 3 and g++ supporting C++17. The script compares fresh output with the stored text files. GitHub Actions runs the same tests. The tables illustrate the definitions. They do not prove any asymptotic estimate. OpenAI’s ChatGPT 6.3 was used extensively to develop and check these calculations.

## What is compared

1. [check_positive_gaps.py](check_positive_gaps.py) compares binary inversion and chronological words with exact rational arithmetic. It checks full failed-gap tails, signed balances and 3,136 cases. Cylinder probabilities are checked through depth four. [Output](check-positive-gaps.txt).
2. [check_maximal.py](check_maximal.py) takes explicit unions of ordered pairs in every interval $(Y,2Y]$ for $1\le Y\le512$. They agree with the disjoint squares at maximal roots. Adding squares over **all** roots gives 2,038,253 extra pair occurrences across those intervals. [Output](check-maximal.txt).
3. [check_selection.py](check_selection.py) searches positive starts in increasing order going forwards. It then expands the chosen tree with an independent integer gap calculation. The least start, chosen endpoint, size and depth agree with the inverse forest scan on all 30 dyadic intervals. [Output](check-selection.txt). Search stops on a repeat, after an overshoot above $2Y$, or below the proposed least start. Earlier labels cannot exceed a later record label. A smaller intermediate start would inherit the record by taking a suffix. A repeated positive label closes a cycle whose gain is strictly below one, precluding a new record after the repeat.
4. [forest.cpp](forest.cpp) scans decreasing target labels. Each maximal tree suppresses the endpoints it already covers. The binary height comparison uses the exact bit length of powers of three. Continuous integration reruns the first 21 rows. To repeat **all 30 rows**, use

~~~bash
(
  set -euo pipefail
  cd integer/forest
  work="$(mktemp -d)"
  trap 'rm -rf -- "$work"' EXIT
  g++ -std=c++17 -O3 -Wall -Wextra -Werror forest.cpp -o "$work/forest"
  "$work/forest" 30 > "$work/forest.csv"
  diff -u forest.csv "$work/forest.csv"
)
~~~

## Reading [forest.csv](forest.csv)

For each $a$, $Y=2^{a-1}$, the interval is $(Y,2Y]$. The columns `maximal`, `covered` and `pairs` are the number of maximal roots, the sum of their sizes and the sum of their squared sizes. The last equals the number of distinct ordered pairs, including the diagonal, with a common record endpoint in the interval. The columns `deep` and `deep_pairs` apply the residue and depth test to the maximal roots. In this interval the depth threshold is $3a$.

`pick_start` is the least positive start making any record in the interval, counting time zero. `pick_root` is its largest record endpoint there. `pick_size` and `pick_depth` give the size and maximum inverse depth of that tree. For example, at $a=30$ the least start is 77,671 and the selected endpoint is 785,412,368. Its tree has 46,660 starts. The largest relative tree in the [separate census](../census/README.md) occurs at a different endpoint.
