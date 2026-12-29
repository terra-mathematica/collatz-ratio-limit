#!/usr/bin/env bash
# From the repository root run bash integer/check.sh
# Optionally pass the path to another build of this exact analytic tree.
set -euo pipefail
HERE="$(cd -- "$(dirname -- "$0")" && pwd)"
cd "${1:-$HERE/../analytic}"
lake build RatioLimit
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cp "$HERE"/*.lean "$HERE"/{modules.txt,targets.txt,validate.py,verify-lean.sh,replay.sh} "$work/"
lake env bash -eu -c '
  # Preserve Lake search paths after changing directory.
  IFS=: read -r -a dirs <<< "$LEAN_PATH"
  paths=()
  for d in "${dirs[@]}"; do
    case "$d" in
      /*) paths+=("$d") ;;
      *) paths+=("$PWD/$d") ;;
    esac
  done
  export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
  cd "$1"
  bash verify-lean.sh
  bash replay.sh
' _ "$work"
