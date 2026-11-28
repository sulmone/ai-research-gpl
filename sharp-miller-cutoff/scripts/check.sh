#!/usr/bin/env bash
# Modified 2026-11-28 to audit the standalone project and replay every local module.
# Run in a Lean environment that contains the compiled project.
set -euo pipefail
scripts=$(cd "$(dirname "$0")" && pwd -P)
out=$(realpath -m "${2:?supply a new directory for check logs}")
mkdir -- "$out"
audits=(Axioms)
mapfile -t modules < "$scripts/modules.txt"
case ${1:-} in
  conditional) pin=4.35.0 ;;
  closed) pin=4.34.1; audits+=(ClosedAxioms); modules+=(MillerSharp.Closed) ;;
  *) echo "usage: check.sh {conditional|closed} NEW_LOG_DIR" >&2; exit 2 ;;
esac
[[ $(lean --version) == "Lean (version $pin,"* ]]
audit() {
  local source=$1 log=$2
  lean "$source" > "$log"
  python3 -I "$scripts/check_axioms.py" "$source" "$log"
}
for name in "${audits[@]}"; do
  audit "$scripts/$name.lean" "$out/$name.log"
done
lean "$scripts/ProofTheoremNames.lean" > "$out/proof-names.txt"
grep -q '^#print axioms Miller.primeWitness_of_ne_nine$' "$out/proof-names.txt"
{
  echo 'import MillerSharp.Applications'
  LC_ALL=C sort -u "$out/proof-names.txt"
} > "$out/ProofTheorems.lean"
audit "$out/ProofTheorems.lean" "$out/ProofTheorems.log"
for module in "${modules[@]}"; do
  [[ $module =~ ^(Vendor|Erdos985|Ankeny|Miller|DirichletSmoothing|GrhConsequences|QuasiRH|Sharp|MillerSharp)\.[[:alnum:]_.]+$ ]]
  leanchecker --verbose "$module" > "$out/check-$module.log" 2>&1
  grep -Fxq "replaying $module" "$out/check-$module.log"
  echo "kernel checked $module"
done
lean "$scripts/Examples.lean"
echo "Executable examples passed."
