#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Part of grh-lean-bach-bridge. New file.
# Regenerate the certificate data from scratch and compare it with code/J2Cert/Data/.
# Nothing here is trusted by the proof (the kernel checks the data); this only shows where the
# data comes from. Needs a C compiler (cc) and python3.
#
# usage: certgen/regen.sh [WORKDIR]     JOBS=8 parallel generator processes by default
# Exit 0 only if every regenerated file is byte-identical to the one in code/J2Cert/Data/.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=${1:-$(mktemp -d)}; mkdir -p "$W"
JOBS=${JOBS:-8}
cc -O2 -o "$W/gen" "$ROOT/certgen/gen.c"
N=131072; P=32; step=$((N / P))
"$W/gen" 0 0 "$W/primes.txt" > /dev/null          # the prime table only
seq 0 $((P - 1)) | xargs -P "$JOBS" -I{} sh -c \
  '"$1/gen" $(($2 * $3)) $((($2 + 1) * $3)) > "$1/part$2.txt"' sh "$W" {} "$step"
for i in $(seq 0 $((P - 1))); do cat "$W/part$i.txt"; done > "$W/cert.txt"
if grep -q FAIL "$W/cert.txt"; then echo "FAIL: the generator found no certificate for some q"; exit 1; fi
python3 -I "$ROOT/certgen/check_cert.py" "$W/cert.txt" "$W/primes.txt"
python3 -I "$ROOT/certgen/gen_lean.py" "$W/Data" "$W/cert.txt" "$W/primes.txt"
diff -r "$W/Data" "$ROOT/code/J2Cert/Data" > "$W/diff.txt" || { echo "FAIL: regenerated data differs (see $W/diff.txt)"; exit 1; }
echo "regenerated data: $(ls "$W/Data" | wc -l) files, byte-identical to code/J2Cert/Data/"
echo "cert.txt sha256 $(sha256sum < "$W/cert.txt" | cut -d' ' -f1)"
echo "primes.txt sha256 $(sha256sum < "$W/primes.txt" | cut -d' ' -f1)"
