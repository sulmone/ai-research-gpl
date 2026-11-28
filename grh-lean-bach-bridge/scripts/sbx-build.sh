#!/usr/bin/env bash
# Build and check grh-lean-bach-bridge. The bridge compiles third-party Lean code (the
# vendored ankeny-grh / erdos-985 files, grh-lean, Rudich-Rousseau), so every build step runs
# inside bubblewrap with no network and read-only sources.
#
# Usage: scripts/sbx-build.sh MODE [CODE_DIR]
#   MODE      fetch   network, outside the sandbox: clones each git dependency at its pinned
#                     commit with plain git and verifies it (scripts/fetch_deps.py,
#                     scripts/verify_pins.py), then runs Mathlib's cache tool (see below).
#                     No file of grh-lean, Rudich-Rousseau, package A or code/ is compiled.
#             build   sandbox: lake build, then the `axioms` and `kernel` steps below.
#             axioms  sandbox: `lake env lean scripts/Axioms.lean`, then scripts/check_axioms.py.
#             kernel  sandbox: leanchecker on every module of the bridge (GrhBachBridge, J2Cert)
#                     and the vendored tree.
#             kernel-deps  sandbox: leanchecker on every module of package A and Rudich-Rousseau
#                     that the build compiled (grh-lean and Mathlib are not included).
#             kernel2-negative  sandbox: lean4lean must reject a changed certificate export.
#             kernel2 sandbox: a second kernel (lean4lean, bundled with the toolchain) on the
#                     160 certificate data modules (leanexport of each, then lean4lean --import).
#             modules sandbox: count, by package, the modules that the headline statements
#                     (Statement.lean) and their proofs (MillerTest.lean, Smoothed.lean,
#                     Sharp.lean) import.
#             lean    sandbox: `lake env lean $AXIOMS` only (any one Lean file; used by the
#                     negative tests of the certificate checker); exit 0 only if Lean succeeds.
#             all     fetch, then build.
#   CODE_DIR  the Lake project (default: ../code next to this script).
#
# Environment (all optional):
#   THREADS        LEAN_NUM_THREADS inside the sandbox (default 12)
#   CHECKERS       leanchecker processes in parallel (default 1: one leanchecker of a vendored
#                  module needs up to about 52 GB, Erdos985.Analytic.ExplicitFormula; several at
#                  once can exhaust the host's memory)
#   K2_JOBS        lean4lean processes in parallel for mode kernel2 (default 4; each about 1 GB)
#   AXIOMS         the axiom script (default scripts/Axioms.lean; the negative tests change it),
#                  or the Lean file of mode `lean`
#   MATHLIB_PKGS   a directory holding prebuilt mathlib, batteries, aesop, ... at the pinned
#                  revisions; each is mounted read-only over CODE_DIR/.lake/packages/<name>
#   GRH_LAKE       a prebuilt .lake directory of grh-lean's grh-compact at the pinned commit;
#                  mounted read-only (otherwise grh-lean is compiled here). Its .olean files
#                  are hashed into OUT/grh-lake-oleans.sha256 and one digest is printed.
#   GRH_LAKE_DIGEST  if set, the run fails unless that digest matches
#   DEPS_EXPECTED  dependencies whose modules kernel-deps must replay (default: package A and
#                  Rudich-Rousseau); a missing one fails the run
#   OUT            where results are written (default CODE_DIR/.lake/checks)
#
# Exit status: 0 only if every step of MODE succeeded. Any failed build, axiom command, axiom
# check or leanchecker job gives a nonzero exit.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
MODE=${1:?usage: sbx-build.sh fetch|build|axioms|kernel|kernel-deps|kernel2|modules|lean|all [CODE_DIR]}
CODE=$(cd "${2:-$ROOT/code}" && pwd)
THREADS=${THREADS:-12}
CHECKERS=${CHECKERS:-1}
K2_JOBS=${K2_JOBS:-4}
AXIOMS=${AXIOMS:-$ROOT/scripts/Axioms.lean}
AXIOMS=$(cd "$(dirname "$AXIOMS")" && pwd)/$(basename "$AXIOMS")
OUT=${OUT:-$CODE/.lake/checks}
MATHLIB_FAMILY="aesop batteries Cli importGraph LeanSearchClient mathlib plausible proofwidgets Qq"

if grep -q PACKAGE_A_COMMIT "$CODE/lakefile.toml"; then
  echo "NOTE: lakefile.toml still has the placeholder PACKAGE_A_COMMIT;" \
       "run scripts/pin-package-a.sh COMMIT or scripts/use-local-package-a.py first" >&2
  exit 2
fi

if [[ $MODE == fetch || $MODE == all ]]; then
  # 1. Plain git: clone every git dependency at its pinned commit and verify it. No Lean code
  #    and no lakefile is run at this step.
  python3 -I "$ROOT/scripts/fetch_deps.py" "$CODE"
  python3 -I "$ROOT/scripts/verify_pins.py" "$CODE"
  # 2. Mathlib's cache tool, on the networked host. Lake reads the lakefiles of all packages
  #    (TOML data, except Mathlib's lakefile.lean) and compiles and runs the `cache` executable
  #    of Mathlib (with Batteries and Lean core), all at the pins verified in step 1. This is
  #    the only Lean code that runs outside the sandbox; it is Mathlib's, not third-party
  #    project code. It downloads Mathlib's prebuilt .olean files.
  (cd "$CODE" && lake exe cache get)
  python3 -I "$ROOT/scripts/verify_pins.py" "$CODE"
fi
if [[ $MODE == fetch ]]; then exit 0; fi
case $MODE in build|axioms|kernel|kernel-deps|kernel2|kernel2-negative|modules|lean|all) ;; *) echo "unknown mode $MODE" >&2; exit 2;; esac
if [[ $MODE == all ]]; then MODE=build; fi

TC=$(cd "$CODE" && dirname "$(dirname "$(elan which lean)")")
mkdir -p "$CODE/.lake/build" "$CODE/.lake/config" "$OUT"

# Mounts. Read-only: /usr, the toolchain, this repository, CODE_DIR, every dependency.
# Writable: CODE_DIR/.lake/{build,config}, OUT, and the .lake directory of each dependency
# that is compiled here (package A, Rudich-Rousseau, and grh-lean unless GRH_LAKE is set).
ARGS=(--ro-bind "$TC" "$TC" --ro-bind "$ROOT" "$ROOT")
if [[ $CODE != "$ROOT"/* ]]; then ARGS+=(--ro-bind "$CODE" "$CODE"); fi
ARGS+=(--bind "$CODE/.lake/build" "$CODE/.lake/build" --bind "$CODE/.lake/config" "$CODE/.lake/config")
if [[ $OUT != "$CODE/.lake/build"* ]]; then ARGS+=(--bind "$OUT" "$OUT"); fi
MOUNTS=$(mktemp); trap 'rm -f "$MOUNTS"' EXIT
python3 -I - "$CODE" "$MATHLIB_FAMILY" > "$MOUNTS" <<'PY'
import json, os, sys
code, fam = sys.argv[1], sys.argv[2].split()
m = json.load(open(os.path.join(code, "lake-manifest.json")))
pk = os.path.join(code, m.get("packagesDir", ".lake/packages"))
for p in m["packages"]:
    if p["type"] == "path":
        d = os.path.normpath(os.path.join(code, p["dir"]))
        print("path", p["name"], d, os.path.join(d, ".lake"), sep="\t")
    else:
        d = os.path.join(pk, p["name"])
        sub = os.path.join(d, p["subDir"]) if p.get("subDir") else d
        print("mathlib" if p["name"] in fam else "git", p["name"], d, os.path.join(sub, ".lake"), sep="\t")
PY
declare -A DEP_LIB=()
while IFS=$'\t' read -r kind name dir lakedir; do
  if [[ $kind == mathlib ]]; then
    if [[ -n ${MATHLIB_PKGS:-} ]]; then
      mkdir -p "$dir"; ARGS+=(--ro-bind "$MATHLIB_PKGS/$name" "$dir")
    elif [[ $name == proofwidgets && -d $dir/widget ]]; then
      # Replaying ProofWidgets' widget job from Mathlib's cache writes package-lock.json.hash
      # (an untracked file) into widget/ of the fresh checkout; only that directory is writable.
      ARGS+=(--bind "$dir/widget" "$dir/widget")
    fi
    continue
  fi
  if [[ $kind == path ]]; then ARGS+=(--ro-bind "$dir" "$dir"); fi
  mkdir -p "$lakedir"
  DEP_LIB[$name]=$lakedir/build/lib/lean
  if [[ $name == GRH && -n ${GRH_LAKE:-} ]]; then
    ARGS+=(--ro-bind "$GRH_LAKE" "$lakedir")
  else
    ARGS+=(--bind "$lakedir" "$lakedir")
  fi
done < "$MOUNTS"
if [[ $MODE == kernel-deps ]]; then
  # module names of the compiled .olean files of each expected dependency; every expected
  # dependency must be present and contribute at least one module
  : > "$OUT/deps-modules.txt"
  for name in ${DEPS_EXPECTED:-grh_lean_consequences SubexponentialDeterministicFactoring}; do
    d=${DEP_LIB[$name]:-}
    if [[ -z $d || ! -d $d ]]; then echo "FAIL: dependency $name: no build output (${d:-not in manifest})"; exit 1; fi
    n=$(find "$d" -name '*.olean' | wc -l)
    if [[ $n == 0 ]]; then echo "FAIL: dependency $name: no .olean files in $d"; exit 1; fi
    echo "kernel-deps: $name: $n modules"
    (cd "$d" && find . -name '*.olean' | sed 's|^\./||; s/\.olean$//; s|/|.|g') >> "$OUT/deps-modules.txt"
  done
  sort -o "$OUT/deps-modules.txt" "$OUT/deps-modules.txt"
fi
if [[ -n ${GRH_LAKE:-} ]]; then
  # provenance of the prebuilt grh-lean build: SHA-256 of every .olean, and one digest of the list
  (cd "$GRH_LAKE/build/lib/lean" && find . -name '*.olean' | LC_ALL=C sort | xargs sha256sum) > "$OUT/grh-lake-oleans.sha256"
  dg=$(sha256sum < "$OUT/grh-lake-oleans.sha256" | cut -d' ' -f1)
  echo "GRH_LAKE: $(wc -l < "$OUT/grh-lake-oleans.sha256") .olean files, digest $dg"
  if [[ -n ${GRH_LAKE_DIGEST:-} && $dg != "$GRH_LAKE_DIGEST" ]]; then
    echo "FAIL: GRH_LAKE digest $dg differs from GRH_LAKE_DIGEST $GRH_LAKE_DIGEST"; exit 1
  fi
fi
for f in /etc/alternatives /etc/ld.so.cache; do if [[ -e $f ]]; then ARGS+=(--ro-bind "$f" "$f"); fi; done

python3 -I "$ROOT/scripts/verify_pins.py" "$CODE"
echo "sandbox: mode=$MODE code=$CODE threads=$THREADS grh_lake=${GRH_LAKE:+read-only prebuilt}"
bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
  --symlink usr/bin /bin --symlink usr/sbin /sbin \
  --proc /proc --dev /dev --tmpfs /tmp --tmpfs /home \
  "${ARGS[@]}" \
  --setenv HOME /tmp --setenv PATH "$TC/bin:/usr/bin:/bin" \
  --setenv LEAN_NUM_THREADS "$THREADS" --unsetenv SSH_AUTH_SOCK \
  --chdir "$CODE" \
  bash "$ROOT/scripts/sbx-inner.sh" "$MODE" "$CODE" "$AXIOMS" "$OUT" "$CHECKERS" "$K2_JOBS"
