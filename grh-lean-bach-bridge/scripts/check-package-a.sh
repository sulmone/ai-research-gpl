#!/usr/bin/env bash
# Check that a package A tree (grh-lean-consequences/code) has exactly the Lean sources and Lake
# files this bridge was built and checked against (docs/package-a.SHA256SUMS, full SHA-256).
# usage: scripts/check-package-a.sh PACKAGE_A_CODE_DIR      exit 0 only on an exact match.
set -euo pipefail
D=${1:?usage: check-package-a.sh PACKAGE_A_CODE_DIR}
L=$(cd "$(dirname "$0")/.." && pwd)/docs/package-a.SHA256SUMS
cd "$D"
# the same file set as the manifest: Lean files and Lake files, never anything under .lake
diff <(find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name lakefile.toml \
          -o -name lake-manifest.json -o -name lean-toolchain \) -print | LC_ALL=C sort) \
     <(awk '{print $2}' "$L") \
  || { echo "FAIL: file list differs from docs/package-a.SHA256SUMS"; exit 1; }
sha256sum --quiet -c "$L" || { echo "FAIL: content differs"; exit 1; }
echo "package A matches docs/package-a.SHA256SUMS ($(wc -l < "$L") files)"
