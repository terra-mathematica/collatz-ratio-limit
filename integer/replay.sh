#!/usr/bin/env bash
# Use after verify-lean.sh in the same project environment.
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mapfile -t targets < targets.txt
echo "Exporting ${#targets[@]} theorems with their proof dependencies"
leanexport AuditIntegerTrace -- "${targets[@]}" > "$work/proofs.ndjson"
python3 validate.py targets.txt "$work/proofs.ndjson"
sha256sum "$work/proofs.ndjson" | cut -d ' ' -f1
echo "Replaying with leanchecker"
leanchecker --from-export "$work/proofs.ndjson"
echo "Replaying with con-leche"
con-leche --verified "$work/proofs.ndjson"
echo "Replaying with con-ron"
con-ron --verified "$work/proofs.ndjson"
echo "All three proof checkers exited successfully."
