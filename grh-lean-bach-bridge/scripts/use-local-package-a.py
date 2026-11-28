"""Point a COPY of code/ at a local checkout of package A (grh-lean-consequences/code).

usage: python3 -I use-local-package-a.py CODE_COPY PACKAGE_A_CODE_DIR

Rewrites CODE_COPY/lakefile.toml and CODE_COPY/lake-manifest.json: the git requirement of
`grh_lean_consequences` becomes a path requirement on PACKAGE_A_CODE_DIR. Nothing else changes.
Use it on a copy, never on the release tree (the script refuses any tree inside a git work tree)."""
import json, os, re, sys

code, pkg = sys.argv[1], os.path.abspath(sys.argv[2])
if not os.path.isfile(os.path.join(pkg, "GrhConsequences.lean")):
    sys.exit(f"not package A's code directory: {pkg}")
import subprocess
r = subprocess.run(["git", "-C", code, "rev-parse", "--is-inside-work-tree"], capture_output=True, text=True)
if r.returncode == 0 and r.stdout.strip() == "true":
    sys.exit("refusing to edit a tree inside a git work tree; copy code/ first")
lf = os.path.join(code, "lakefile.toml")
s = open(lf).read()
block = re.compile(r'(\[\[require\]\]\nname = "grh_lean_consequences"\n)git = "[^"]*"\nrev = "[^"]*"\nsubDir = "[^"]*"\n')
s, n = block.subn(lambda m: m.group(1) + f'path = "{pkg}"\n', s)
if n != 1:
    sys.exit("lakefile.toml: package A requirement not found in the expected form")
open(lf, "w").write(s)
mf = os.path.join(code, "lake-manifest.json")
m = json.load(open(mf))
hit = 0
for i, p in enumerate(m["packages"]):
    if p["name"] == "grh_lean_consequences":
        m["packages"][i] = {"type": "path", "scope": "", "name": "grh_lean_consequences",
                            "manifestFile": "lake-manifest.json", "inherited": False,
                            "dir": pkg, "copy": False, "configFile": "lakefile.toml"}
        hit += 1
if hit != 1:
    sys.exit("lake-manifest.json: package A entry not found")
open(mf, "w").write(json.dumps(m, indent=1, ensure_ascii=False) + "\n")
print(f"package A -> path {pkg}")
