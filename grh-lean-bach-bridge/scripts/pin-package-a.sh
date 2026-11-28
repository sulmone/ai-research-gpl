#!/usr/bin/env bash
# Fill in package A's commit (the ai-research repository commit that holds
# grh-lean-consequences/code) in code/lakefile.toml and code/lake-manifest.json.
# usage: scripts/pin-package-a.sh COMMIT      (a full 40-hex commit hash)
set -euo pipefail
C=${1:?usage: pin-package-a.sh COMMIT}
[[ $C =~ ^[0-9a-f]{40}$ ]] || { echo "need a full 40-character commit hash" >&2; exit 2; }
D=$(cd "$(dirname "$0")/../code" && pwd)
grep -q PACKAGE_A_COMMIT "$D/lakefile.toml" || { echo "no placeholder in lakefile.toml" >&2; exit 1; }
sed -i "s/PACKAGE_A_COMMIT/$C/" "$D/lakefile.toml"
sed -i "s/PACKAGE_A_COMMIT/$C/g" "$D/lake-manifest.json"
if grep -q PACKAGE_A_COMMIT "$D/lakefile.toml" "$D/lake-manifest.json"; then echo "placeholder left" >&2; exit 1; fi
echo "package A pinned at $C"
