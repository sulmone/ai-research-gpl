#!/usr/bin/env bash
# Runs INSIDE the sandbox (called by sbx-build.sh): MODE CODE_DIR AXIOMS_FILE OUT_DIR CHECKERS.
# Every failure gives a nonzero exit; no command's status is masked.
set -euo pipefail
ulimit -s unlimited            # one grh-lean module needs more than the default 8 MB stack
MODE=$1 CODE=$2 AX=$3 OUT=$4 CHECKERS=$5 K2_JOBS=${6:-4}
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$CODE"

if [[ $MODE == build ]]; then
  # Lean occasionally crashes (exit 139) on a large module under memory pressure; a second
  # attempt rebuilds only the failed modules. Two failures stop the run.
  ok=0
  for i in 1 2; do
    if lake build; then ok=1; break; fi
    echo "lake build failed (attempt $i)"
  done
  if [[ $ok != 1 ]]; then echo "FAIL: lake build"; exit 1; fi
fi

if [[ $MODE == build || $MODE == axioms ]]; then
  rc=0
  lake env lean "$AX" > "$OUT/axioms.txt" 2>&1 || rc=$?
  cat "$OUT/axioms.txt"
  if [[ $rc != 0 ]]; then echo "FAIL: axiom command ($AX) exit $rc"; exit 1; fi
  # (a) the records printed by `#print axioms`
  python3 -I "$HERE/check_axioms.py" "$AX" "$OUT/axioms.txt" --compare "$OUT/axioms.txt"
  # (b) the same records computed from the imported environment, with no command elaborated,
  #     plus the environment audits (coverage, every theorem of ours, the generated modules)
  rc=0
  lake env lean --run "$HERE/AxiomsEnv.lean" "$AX" > "$OUT/axioms-env.txt" 2>&1 || rc=$?
  grep -v "^'" "$OUT/axioms-env.txt" || true
  if [[ $rc != 0 ]]; then echo "FAIL: environment audit (AxiomsEnv.lean) exit $rc"; exit 1; fi
  # the two reports must give the same axiom set for every listed declaration
  python3 -I "$HERE/check_axioms.py" "$AX" "$OUT/axioms-env.txt" --compare "$OUT/axioms.txt"
  # (c) source coverage: every theorem or lemma in the sources is listed
  python3 -I "$HERE/check_axioms.py" "$AX" "$OUT/axioms.txt" --sources "$CODE/GrhBachBridge" \
    --sources "$CODE/J2Cert" --exclude "$CODE/J2Cert/Data"
fi

if [[ $MODE == lean ]]; then
  # one Lean file in the sandbox (the negative tests of the certificate checker); exit = Lean's
  rc=0
  lake env lean "$AX" > "$OUT/lean.txt" 2>&1 || rc=$?
  cat "$OUT/lean.txt"
  if [[ $rc != 0 ]]; then echo "FAIL: lean $AX exit $rc"; exit 1; fi
fi

if [[ $MODE == build || $MODE == kernel ]]; then
  { echo DirichletSmoothing.lean; find Vendor Erdos985 Ankeny Miller DirichletSmoothing J2Cert GrhBachBridge -name '*.lean'; } | sed 's/\.lean$//; s|/|.|g' | sort \
    > "$OUT/modules.txt"
  # one leanchecker process per module; each job's own exit status is recorded
  xargs -a "$OUT/modules.txt" -P "$CHECKERS" -I{} sh -c \
    'if lake env leanchecker "$1" > /dev/null 2>&1; then echo "$1 rc=0"; else echo "$1 FAILED rc=$?"; fi' sh {} \
    | sort > "$OUT/leanchecker.txt"
  n=$(wc -l < "$OUT/modules.txt"); k=$(grep -c ' rc=0$' "$OUT/leanchecker.txt" || true)
  echo "leanchecker: $k of $n modules accepted"
  if grep -q FAILED "$OUT/leanchecker.txt"; then grep FAILED "$OUT/leanchecker.txt"; echo "FAIL: leanchecker"; exit 1; fi
  if [[ $k != "$n" || $n == 0 ]]; then echo "FAIL: leanchecker count"; exit 1; fi
fi
if [[ $MODE == kernel-deps ]]; then
  xargs -a "$OUT/deps-modules.txt" -P "$CHECKERS" -I{} sh -c \
    'if lake env leanchecker "$1" > /dev/null 2>&1; then echo "$1 rc=0"; else echo "$1 FAILED rc=$?"; fi' sh {} \
    | sort > "$OUT/deps-leanchecker.txt"
  n=$(wc -l < "$OUT/deps-modules.txt"); k=$(grep -c ' rc=0$' "$OUT/deps-leanchecker.txt" || true)
  echo "leanchecker (dependencies): $k of $n modules accepted"
  if grep -q FAILED "$OUT/deps-leanchecker.txt"; then grep FAILED "$OUT/deps-leanchecker.txt"; echo "FAIL: leanchecker"; exit 1; fi
  if [[ $k != "$n" || $n == 0 ]]; then echo "FAIL: leanchecker count"; exit 1; fi
fi
if [[ $MODE == kernel2 || $MODE == kernel2-negative ]]; then
  # provenance: the toolchain's own binaries, nothing from elsewhere on PATH
  TCB=$(dirname "$(command -v lean)")
  for b in lean4lean leanexport; do
    p=$(command -v "$b"); if [[ $(dirname "$p") != "$TCB" ]]; then echo "FAIL: $b is $p, not in $TCB"; exit 1; fi
    echo "$b: $p sha256 $(sha256sum < "$p" | cut -d' ' -f1)"
  done
fi
if [[ $MODE == kernel2-negative ]]; then
  # lean4lean must reject a copy of one export with one exponent field of one data literal changed
  lake env leanexport J2Cert.Data.Q0127 -- J2.Q0127_ok > /tmp/q.ndjson
  python3 -I "$HERE/j2-negative.py" --tamper-export /tmp/q.ndjson /tmp/q-bad.ndjson "$CODE"
  if lean4lean --import /tmp/q.ndjson > /tmp/ok.out 2>&1; then echo "unchanged export: $(tail -1 /tmp/ok.out)"; else echo "FAIL: unchanged export rejected"; exit 1; fi
  if lean4lean --import /tmp/q-bad.ndjson > /tmp/bad.out 2>&1; then echo "FAIL: lean4lean accepted the changed export"; exit 1; fi
  grep -q "J2.q04095_ok" /tmp/bad.out && echo "changed export: lean4lean rejects it at J2.q04095_ok (as required)"
fi
if [[ $MODE == kernel2 ]]; then
  # A second kernel, lean4lean (bundled with the toolchain), on the certificate data: each data
  # module is exported with `leanexport` (closure of its range or table theorem) and re-checked.
  # These modules import only J2Cert.Check (core Lean), so the exports are small.
  { for i in $(seq 0 127); do printf 'J2Cert.Data.Q%04d J2.Q%04d_ok\n' "$i" "$i"; done
    for i in $(seq 0 31); do printf 'J2Cert.Data.Tab%03d J2.tab%03d_ok\n' "$i" "$i"; done; } > "$OUT/kernel2-modules.txt"
  xargs -a "$OUT/kernel2-modules.txt" -P "$K2_JOBS" -L 1 sh -c \
    'f=/tmp/$1.ndjson; if lake env leanexport "$1" -- "$2" > "$f" 2>/dev/null && grep -q "\"str\":\"${2##*.}\"" "$f" && lean4lean --import "$f" > "$f.out" 2>&1 && grep -Eq "^checked [0-9]{3,} declarations" "$f.out"; then echo "$1 $2 $(tail -1 "$f.out") rc=0"; else echo "$1 FAILED"; fi; rm -f "$f" "$f.out"' sh \
    | sort > "$OUT/kernel2.txt"
  n=$(wc -l < "$OUT/kernel2-modules.txt"); k=$(grep -c ' rc=0$' "$OUT/kernel2.txt" || true)
  echo "lean4lean (second kernel) on the certificate data: $k of $n modules accepted"
  if grep -q FAILED "$OUT/kernel2.txt"; then grep FAILED "$OUT/kernel2.txt"; echo "FAIL: lean4lean"; exit 1; fi
  if [[ $k != "$n" ]]; then echo "FAIL: lean4lean count"; exit 1; fi
fi
if [[ $MODE == modules ]]; then
  for t in Statement Full; do
    lake env lean "$HERE/ModuleCount$t.lean" > "$OUT/modules-$t.txt" 2>&1
    echo "== import closure ($t)"; cat "$OUT/modules-$t.txt"
  done
fi
echo "OK: $MODE"
