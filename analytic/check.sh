#!/usr/bin/env bash
# Run in analytic with 'lake env bash check.sh' after 'lake build'.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean -DwarningAsError=true Audit.lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mapfile -t targets < targets.txt
echo "Exporting ${#targets[@]} theorems with their proof dependencies"
leanexport RatioLimit -- "${targets[@]}" > "$work/proofs.ndjson"
python3 validate.py targets.txt "$work/proofs.ndjson"
sha256sum "$work/proofs.ndjson"
echo "Replaying with leanchecker"
leanchecker --from-export "$work/proofs.ndjson"
echo "Replaying with con-leche"
con-leche --verified "$work/proofs.ndjson"
echo "Replaying with con-ron"
con-ron --verified "$work/proofs.ndjson"
echo "All three proof checkers exited successfully."
