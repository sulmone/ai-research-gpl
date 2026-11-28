#!/usr/bin/env bash
# Start with a fresh project and use the pinned Mathlib cache.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
out=$(realpath -m "${1:?usage: reproduce-conditional.sh NEW_DIRECTORY}")
case "$out/" in "$root/code/"*) echo "Choose an output directory outside code/" >&2; exit 2 ;; esac
mkdir -- "$out"
mkdir "$out/code"
# Copy just the source tree, including when the input already has a Lake build.
tar -C "$root/code" --exclude=.lake -cf - . | tar -C "$out/code" -xf -
cd "$out/code"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
[[ $(lean --version) == 'Lean (version 4.35.0,'* ]]
if [[ -n ${MATHLIB_PACKAGES:-} ]]; then
  mkdir .lake
  ln -s "$(realpath -e "$MATHLIB_PACKAGES")" .lake/packages
else
  lake exe cache get
fi
python3 -I - <<'PY'
import json
import subprocess
from pathlib import Path

for entry in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    directory = Path(".lake/packages") / entry["name"]
    head = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
    if head != entry["rev"]:
        raise SystemExit(f"{entry['name']}: expected {entry['rev']}, got {head}")
    print(entry["name"], head)
PY
lake build --old
exec lake env bash "$root/scripts/check.sh" conditional "$out/checks"
