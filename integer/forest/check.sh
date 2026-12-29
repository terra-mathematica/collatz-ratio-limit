#!/usr/bin/env bash
# From the repository root run bash integer/forest/check.sh
set -euo pipefail
cd "$(dirname -- "$0")"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
unset PYTHONOPTIMIZE
for test in positive_gaps maximal selection; do
    python3 "check_$test.py" | tee "$work/output"
    diff -u "check-${test//_/-}.txt" "$work/output"
done
g++ -std=c++17 -O3 -Wall -Wextra -Werror forest.cpp -o "$work/forest"
"$work/forest" 21 > "$work/short.csv"
head -n 22 forest.csv | diff -u - "$work/short.csv"
echo 'The C++ scan agrees through 2^21.'
