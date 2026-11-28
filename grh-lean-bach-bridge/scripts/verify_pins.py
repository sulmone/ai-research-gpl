"""Verify that every git dependency checked out under CODE_DIR/.lake/packages (or under
$MATHLIB_PKGS for the Mathlib family) is at the commit pinned in CODE_DIR/lake-manifest.json,
with no modified tracked files. Every git command must succeed.

usage: python3 -I verify_pins.py CODE_DIR      exit code 0 only if every pin matches."""
import json, os, subprocess, sys

FAMILY = {"aesop", "batteries", "Cli", "importGraph", "LeanSearchClient", "mathlib",
          "plausible", "proofwidgets", "Qq"}
code = sys.argv[1]
m = json.load(open(os.path.join(code, "lake-manifest.json")))
pk = os.path.join(code, m.get("packagesDir", ".lake/packages"))
bad = 0
for p in m["packages"]:
    if p["type"] != "git":
        ok = os.path.isfile(os.path.join(p["dir"] if os.path.isabs(p["dir"]) else os.path.join(code, p["dir"]), "lakefile.toml"))
        bad += not ok
        print(f"{p['name']}: path dependency {p['dir']} {'OK' if ok else 'MISSING'}")
        continue
    d = os.path.join(pk, p["name"])
    if p["name"] in FAMILY and os.environ.get("MATHLIB_PKGS"):
        d = os.path.join(os.environ["MATHLIB_PKGS"], p["name"])
    r1 = subprocess.run(["git", "-C", d, "rev-parse", "HEAD"], capture_output=True, text=True)
    r2 = subprocess.run(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"],
                        capture_output=True, text=True)
    if r1.returncode or r2.returncode:
        bad += 1
        print(f"{p['name']}: FAIL (git error: {(r1.stderr or r2.stderr).strip()[:120]})")
        continue
    head, dirty = r1.stdout.strip(), r2.stdout.strip()
    ok = head == p["rev"] and not dirty
    bad += not ok
    print(f"{p['name']}: {head} {'OK' if ok else 'MISMATCH (pinned ' + p['rev'] + ')'}"
          + (" (modified tracked files)" if dirty else ""))
print("pins OK" if not bad else f"FAIL: {bad} pin(s) do not match")
sys.exit(1 if bad else 0)
