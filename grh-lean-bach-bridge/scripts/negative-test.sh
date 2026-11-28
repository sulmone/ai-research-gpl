#!/usr/bin/env bash
# Negative tests: show that the checks fail when they should. Run after a successful
# `scripts/sbx-build.sh build` (the build is then cached; the same environment variables
# MATHLIB_PKGS, GRH_LAKE, OUT apply).
#
# usage: scripts/negative-test.sh [CODE_DIR]
#
#  1. Token scan: a clean copy of the sources passes; the same copy with one planted token
#     (sorry, admit, native_decide, an axiom declaration, implemented_by, extern,
#     debug.skipKernelTC, ofReduceBool, decide +kernel, decide +native, macro, elab_rules,
#     initialize, @[command_elab]) in GrhBachBridge/Final.lean fails, once per token; so does a
#     string literal holding a comment marker (an attempt to confuse the comment stripper).
#     `decide +kernel` fails in J2Cert/Sound.lean, in a new file J2Cert/Data/Extra.lean and in
#     Ankeny/J2Cert/Data/Q0000.lean (it is allowed only in the generated files directly under
#     J2Cert/Data/); `native_decide` and an extra `def` fail in a J2Cert/Data/ file.
#  2. Axiom check, real Lean output: scripts/Axioms.lean plus scripts/negative/PlantedSorry.snippet
#     (a theorem proved with `sorry`), and plus PlantedAxiom.snippet (a theorem using an extra
#     `axiom`), run in the sandbox in place of scripts/Axioms.lean; sbx-build.sh must exit
#     nonzero, and the planted declaration must be the only failure.
#  2b. A false `#guard` (millerTest1100 561 = true) appended to Axioms.lean makes the run fail,
#     so the sanity checks in GrhBachBridge/MillerTest.lean are really evaluated.
#  2c. kernel-deps with an expected dependency that does not exist must fail.
#  2d. check-package-a.sh must reject a package A tree with one changed file (PACKAGE_A_DIR).
#  2e. The certificate checker, run by the kernel in the sandbox (scripts/j2-negative.py writes
#     the files from the real data): a changed exponent of a word, a generator above yOf, a
#     generator not coprime to q, a chain prime not in the table, a chain that does not end at q,
#     one modulus more than the data covers, and a wrong factorization of p - 1 in the prime
#     table must each evaluate to false; the unchanged range and table data, re-encoded by the
#     same script, must pass.
#  2g. lean4lean accepts an export of J2Cert.Data.Q0127 and rejects a copy with one changed
#     exponent field (so the second kernel really checks the data); its binaries must be the
#     toolchain's.
#  2f. The environment audit (scripts/AxiomsEnv.lean) rejects an axiom script that omits one
#     theorem (J2.qOK_sound), although every `#print axioms` record of that script is fine.
#  3. Coverage: a theorem added to a copy of GrhBachBridge/, or of J2Cert/Sound.lean, but not
#     listed in Axioms.lean makes check_axioms.py fail.
#  4. Positive control: check_axioms.py accepts the real output of the build.
# Exit code 0 only if every expectation holds.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
CODE=$(cd "${1:-$ROOT/code}" && pwd)
OUT=${OUT:-$CODE/.lake/checks}
S=$ROOT/scripts
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

echo "== 1. token scan"
mkdir "$T/src"
for d in Vendor Erdos985 Ankeny Miller DirichletSmoothing J2Cert GrhBachBridge DirichletSmoothing.lean; do cp -r "$CODE/$d" "$T/src/"; done
python3 -I "$S/scan_tokens.py" "$T/src" > "$T/scan-clean.txt"
echo "clean copy: $(head -1 "$T/scan-clean.txt") (exit 0, as required)"
F=$T/src/GrhBachBridge/Final.lean
cp "$F" "$T/Final.orig"
plant() {  # name, line to append [, file relative to the copy (default GrhBachBridge/Final.lean)]
  local G=$T/src/${3:-GrhBachBridge/Final.lean}
  cp "$G" "$T/plant.orig"
  printf '\n%s\n' "$2" >> "$G"
  local rc=0
  python3 -I "$S/scan_tokens.py" "$T/src" > "$T/scan-$1.txt" || rc=$?
  cp "$T/plant.orig" "$G"
  if [[ $rc == 0 ]]; then echo "FAIL: scan accepted a planted $1"; exit 1; fi
  grep -q "HIT .*${3:-GrhBachBridge/Final.lean}" "$T/scan-$1.txt"
  echo "planted $1${3:+ in $3}: scan exit $rc, hit reported (as required)"
}
plant sorry          'theorem GrhBachBridge.p1 : False := sorry'
plant admit          'theorem GrhBachBridge.p2 : False := by admit'
plant native_decide  'theorem GrhBachBridge.p3 : 2 + 2 = 4 := by native_decide'
plant axiom          'axiom GrhBachBridge.p4 : False'
plant private_axiom  'private axiom p5 : False'
plant implemented_by '@[implemented_by id] def GrhBachBridge.p6 (n : Nat) : Nat := n'
plant extern         '@[extern "p7"] opaque GrhBachBridge.p7 : Nat → Nat'
plant skipKernelTC   'set_option debug.skipKernelTC true in theorem GrhBachBridge.p8 : True := trivial'
plant ofReduceBool   'theorem GrhBachBridge.p9 : True := by have := Lean.ofReduceBool; trivial'
plant decide_kernel  'theorem GrhBachBridge.p10 : 2 + 2 = 4 := by decide +kernel'
plant decide_native  'theorem GrhBachBridge.p13 : 2 + 2 = 4 := by decide +native'
plant macro          'macro "p14" : term => `(0)'
plant elab_rules     'elab_rules : command | `(#print axioms $_) => pure ()'
plant initialize     'initialize p15 : IO.Ref Nat ← IO.mkRef 0'
plant command_elab   '@[command_elab Lean.Parser.Command.printAxioms] def p16 : Lean.Elab.Command.CommandElab := fun _ => pure ()'
plant string_marker  'def GrhBachBridge.p17 : String := "/-"'
plant split_token    $'theorem GrhBachBridge.p19 : 2 + 2 = 4 := by decide\n  +native'
plant guillemets     'def GrhBachBridge.«p20» : Nat := 0'
plant attribute_cmd  'attribute [command_elab Lean.Parser.Command.printAxioms] GrhBachBridge.p16'
plant decide_kernel  'theorem J2.p11 : 2 + 2 = 4 := by decide +kernel' J2Cert/Sound.lean
plant native_decide  'theorem J2.p12 : 2 + 2 = 4 := by native_decide' J2Cert/Data/Q0000.lean
plant data_grammar   'def evil : Nat := 1' J2Cert/Data/Q0000.lean
printf 'namespace J2\ntheorem p18 : 2 + 2 = 4 := by\n  decide +kernel\nend J2\n' > "$T/src/J2Cert/Data/Extra.lean"
plant decide_kernel  '' J2Cert/Data/Extra.lean
rm "$T/src/J2Cert/Data/Extra.lean"
mkdir -p "$T/src/Ankeny/J2Cert/Data"; cp "$T/src/J2Cert/Data/Q0000.lean" "$T/src/Ankeny/J2Cert/Data/Q0000.lean"
plant decide_kernel  '' Ankeny/J2Cert/Data/Q0000.lean
rm -r "$T/src/Ankeny/J2Cert"
python3 -I "$S/scan_tokens.py" "$T/src" > /dev/null   # the copy is clean again
cmp -s "$T/Final.orig" "$F"

echo "== 2. axiom check on real Lean output (sandbox)"
for t in PlantedSorry PlantedAxiom; do
  # the full axiom list plus one planted declaration, so the planted one is the only defect
  cat "$S/Axioms.lean" "$S/negative/$t.snippet" > "$T/$t.lean"
  rc=0
  AXIOMS=$T/$t.lean OUT=$T "$S/sbx-build.sh" axioms "$CODE" > "$T/neg-$t.log" 2>&1 || rc=$?
  cp "$T/neg-$t.log" "$OUT/negative-$t.log"
  if [[ $rc == 0 ]]; then echo "FAIL: sbx-build.sh axioms accepted $t"; exit 1; fi
  case $t in
    PlantedSorry) grep -q "FAIL GrhBachBridge.planted_sorry: .*sorryAx" "$T/neg-$t.log" ;;
    PlantedAxiom) grep -q "FAIL GrhBachBridge.planted_axiom: .*GrhBachBridge.plantedAxiom" "$T/neg-$t.log" ;;
  esac
  # every reported failure is about the planted declaration ...
  if grep "  FAIL " "$T/neg-$t.log" | grep -v planted; then echo "FAIL: unexpected failure lines"; exit 1; fi
  # ... and all genuine records are still exactly the standard three (lines marked
  # `-- fewer` may use a subset, so they are not counted here)
  N=$(grep '^#print axioms ' "$S/Axioms.lean" | grep -vc -- '-- fewer')
  grep -q "exactly \[propext, Classical.choice, Quot.sound\]: $N;" "$T/neg-$t.log"
  echo "$t: sbx-build.sh exit $rc; only the planted declaration fails; $N genuine records standard (as required)"
done

echo "== 2b. the #guard sanity checks are evaluated"
cat "$S/Axioms.lean" "$S/negative/PlantedGuard.snippet" > "$T/PlantedGuard.lean"
rc=0
AXIOMS=$T/PlantedGuard.lean OUT=$T "$S/sbx-build.sh" axioms "$CODE" > "$T/neg-PlantedGuard.log" 2>&1 || rc=$?
cp "$T/neg-PlantedGuard.log" "$OUT/negative-PlantedGuard.log"
if [[ $rc == 0 ]]; then echo "FAIL: a false #guard was accepted"; exit 1; fi
grep -q "FAIL: axiom command" "$T/neg-PlantedGuard.log"
grep -q "decide (GrhBachBridge.millerTest1100 561 = true)" "$T/neg-PlantedGuard.log"
grep -q "did not evaluate to \`true\`" "$T/neg-PlantedGuard.log"
echo "PlantedGuard (millerTest1100 561 = true): Lean reports the failed #guard, sbx-build.sh exit $rc (as required)"

echo "== 2c. kernel-deps fails when an expected dependency is missing"
rc=0
DEPS_EXPECTED="grh_lean_consequences SubexponentialDeterministicFactoring NoSuchPackage" OUT=$T \
  "$S/sbx-build.sh" kernel-deps "$CODE" > "$T/neg-deps.log" 2>&1 || rc=$?
cp "$T/neg-deps.log" "$OUT/negative-missing-dependency.log"
if [[ $rc == 0 ]]; then echo "FAIL: kernel-deps accepted a missing dependency"; exit 1; fi
grep -q "FAIL: dependency NoSuchPackage" "$T/neg-deps.log"
echo "missing dependency: sbx-build.sh kernel-deps exit $rc, names it (as required)"

echo "== 2d. check-package-a.sh rejects a changed package A file"
if [[ -n ${PACKAGE_A_DIR:-} ]]; then
  cp -r "$PACKAGE_A_DIR" "$T/pa"; rm -rf "$T/pa/.lake"
  "$S/check-package-a.sh" "$T/pa" > /dev/null
  printf '\n-- changed\n' >> "$T/pa/GrhConsequences/Miller/Bach.lean"
  rc=0; "$S/check-package-a.sh" "$T/pa" > "$T/neg-pa.log" 2>&1 || rc=$?
  if [[ $rc == 0 ]]; then echo "FAIL: check-package-a.sh accepted a changed file"; exit 1; fi
  echo "changed package A file: check-package-a.sh exit $rc (as required)"
else
  echo "skipped (set PACKAGE_A_DIR to a package A code directory)"
fi

echo "== 2e. the certificate checker rejects changed data (kernel, sandbox)"
python3 -I "$S/j2-negative.py" "$CODE" "$T/j2"
for t in NegExponent NegGenBound NegGenCoprime NegChainPrime NegChainEnd NegBeyond NegFactor PosControl PosTable; do
  rc=0
  AXIOMS=$T/j2/$t.lean OUT=$T "$S/sbx-build.sh" lean "$CODE" > "$T/neg-$t.log" 2>&1 || rc=$?
  cp "$T/neg-$t.log" "$OUT/negative-$t.log"
  if [[ $t == Pos* ]]; then
    if [[ $rc != 0 ]]; then echo "FAIL: the unchanged certificate data was rejected (exit $rc)"; exit 1; fi
    echo "$t: the unchanged data passes the kernel check (as required)"
  else
    if [[ $rc == 0 ]]; then echo "FAIL: the kernel accepted $t"; exit 1; fi
    grep -q "FAIL: lean" "$T/neg-$t.log"
    grep -q "Tactic \`decide\` proved that the proposition" "$T/neg-$t.log"
    grep -q "^is false" "$T/neg-$t.log"
    echo "$t: the kernel evaluates it to false (\`decide\` reports it), sbx-build.sh exit $rc (as required)"
  fi
done

echo "== 2g. the second kernel (lean4lean) rejects a changed certificate export (sandbox)"
rc=0
OUT=$T "$S/sbx-build.sh" kernel2-negative "$CODE" > "$T/neg-k2.log" 2>&1 || rc=$?
cp "$T/neg-k2.log" "$OUT/negative-kernel2.log"
if [[ $rc != 0 ]]; then cat "$T/neg-k2.log" | tail -5; echo "FAIL: kernel2-negative"; exit 1; fi
grep -q "lean4lean rejects it at J2.q04095_ok" "$T/neg-k2.log"
grep "lean4lean: \|leanexport: \|unchanged export\|changed export" "$T/neg-k2.log"

echo "== 2f. the environment audit rejects an axiom script that omits a theorem"
grep -v '^#print axioms J2.qOK_sound$' "$S/Axioms.lean" > "$T/Omit.lean"
rc=0
AXIOMS=$T/Omit.lean OUT=$T "$S/sbx-build.sh" axioms "$CODE" > "$T/neg-omit.log" 2>&1 || rc=$?
cp "$T/neg-omit.log" "$OUT/negative-omitted-theorem.log"
if [[ $rc == 0 ]]; then echo "FAIL: the environment audit accepted an omitted theorem"; exit 1; fi
grep -q "AUDIT FAIL: theorem J2.qOK_sound .* is not listed" "$T/neg-omit.log"
grep -q "FAIL: environment audit" "$T/neg-omit.log"
echo "omitted J2.qOK_sound: the environment audit names it, sbx-build.sh exit $rc (as required)"

echo "== 3. coverage of exported theorems"
mkdir "$T/cov"; cp -r "$CODE/GrhBachBridge" "$CODE/J2Cert" "$T/cov/"
COV=(--sources "$T/cov/GrhBachBridge" --sources "$T/cov/J2Cert" --exclude "$T/cov/J2Cert/Data")
python3 -I "$S/check_axioms.py" "$S/Axioms.lean" "$OUT/axioms.txt" "${COV[@]}" > /dev/null
for f in GrhBachBridge/Final.lean J2Cert/Sound.lean; do
  cp "$T/cov/$f" "$T/cov.orig"
  ns=${f%%/*}; ns=${ns/J2Cert/J2}
  printf '\nnamespace %s\ntheorem unlisted_theorem : True := trivial\nend %s\n' "$ns" "$ns" >> "$T/cov/$f"
  rc=0
  python3 -I "$S/check_axioms.py" "$S/Axioms.lean" "$OUT/axioms.txt" "${COV[@]}" > "$T/cov.txt" || rc=$?
  cp "$T/cov.orig" "$T/cov/$f"
  if [[ $rc == 0 ]]; then echo "FAIL: check_axioms.py accepted an unlisted theorem in $f"; exit 1; fi
  grep -q "not listed: $ns.unlisted_theorem" "$T/cov.txt"
  echo "unlisted theorem in $f: check_axioms.py exit $rc, names $ns.unlisted_theorem (as required)"
done

echo "== 4. positive control"
python3 -I "$S/check_axioms.py" "$S/Axioms.lean" "$OUT/axioms.txt" --sources "$CODE/GrhBachBridge" \
  --sources "$CODE/J2Cert" --exclude "$CODE/J2Cert/Data"
echo "NEGATIVE TESTS PASSED"
