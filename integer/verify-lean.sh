#!/usr/bin/env bash
set -euo pipefail
lean --version
export LEAN_PATH="$PWD:$LEAN_PATH"
while IFS= read -r f; do
    echo "Checking $f.lean"
    lean -DwarningAsError=true -o "$f.olean" "$f.lean" </dev/null
done <modules.txt
echo "Printing the public statements"
lean -DwarningAsError=true Statements.lean
