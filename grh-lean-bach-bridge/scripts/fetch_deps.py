"""Clone every git dependency of CODE_DIR/lake-manifest.json at its pinned commit, with plain git.

usage: python3 -I fetch_deps.py CODE_DIR

Runs no Lean code and no lakefile. Each package goes to CODE_DIR/.lake/packages/<name>. An
existing checkout is left alone (verify_pins.py checks it). Every `rev` must be a full
40-character commit hash. Exit code 0 only if every dependency is present at its pin."""
import json, os, re, subprocess, sys

code = sys.argv[1]
m = json.load(open(os.path.join(code, "lake-manifest.json")))
pk = os.path.join(code, m.get("packagesDir", ".lake/packages"))
os.makedirs(pk, exist_ok=True)

def git(*a, cwd=None):
    r = subprocess.run(["git", *a], cwd=cwd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"FAIL: git {' '.join(a)}: {r.stderr.strip()}")
    return r.stdout.strip()

for p in m["packages"]:
    if p["type"] != "git":
        continue
    if not re.fullmatch(r"[0-9a-f]{40}", p["rev"]):
        sys.exit(f"FAIL: {p['name']}: rev {p['rev']!r} is not a full commit hash")
    d = os.path.join(pk, p["name"])
    if not os.path.isdir(d):
        git("clone", "--quiet", "--no-checkout", p["url"], d)
        git("-C", d, "checkout", "--quiet", "--detach", p["rev"])
    head = git("-C", d, "rev-parse", "HEAD")
    if head != p["rev"]:
        sys.exit(f"FAIL: {p['name']}: HEAD {head} is not the pin {p['rev']}")
    print(f"{p['name']}: {head}")
print("fetch_deps OK")
