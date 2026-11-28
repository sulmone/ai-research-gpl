#!/usr/bin/env bash
# Check that the vendored DirichletSmoothing files are byte-identical to the received files
# (code/DirichletSmoothing/SOURCE-SHA256SUMS lists the SHA-256 of the received files).
# usage: scripts/check-vendored-smoothing.sh      exit 0 only if all eight Lean files and LICENSE match.
set -euo pipefail
C=$(cd "$(dirname "$0")/../code" && pwd)
L=$C/DirichletSmoothing/SOURCE-SHA256SUMS
n=0
while read -r sum name; do
  case $name in
    optional/ConcreteBridge.lean) here=DirichletSmoothing/ConcreteBridge.lean ;;
    LICENSE) here=DirichletSmoothing/LICENSE ;;
    *) here=$name ;;
  esac
  got=$(sha256sum "$C/$here" | cut -d' ' -f1)
  if [[ $got != "$sum" ]]; then echo "FAIL: $here differs from received $name"; exit 1; fi
  n=$((n+1))
done < "$L"
if [[ $n != 9 ]]; then echo "FAIL: expected 9 entries, found $n"; exit 1; fi
echo "DirichletSmoothing: $n vendored files match SOURCE-SHA256SUMS"
