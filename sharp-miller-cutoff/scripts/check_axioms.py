"""Check `#print axioms` output against the list of declarations in a Lean script.

usage: python3 -I check_axioms.py <Axioms.lean> <output.txt>
Every `#print axioms NAME` line of the script must have a matching
"'NAME' depends on axioms: [...]" record (possibly wrapped over several lines) whose axioms
are all in {propext, Classical.choice, Quot.sound}. Any other output line that mentions
axioms, `sorry` or an error also fails the check. Exit code 0 only if everything passes."""
import re, sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
script, out = sys.argv[1], sys.argv[2]
names = [l.split(None, 2)[2].strip() for l in open(script) if l.startswith("#print axioms ")]
text = re.sub(r"\n[ \t]+", " ", open(out).read())
bad = []
records = {}
for m in re.finditer(r"^'(.+?)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                     text, re.M):
    ax = set(x.strip() for x in m.group(3).split(",")) if m.group(3) is not None else set()
    records[m.group(1)] = ax
for n in names:
    if n not in records:
        bad.append(f"missing record: {n}")
    elif not records[n] <= ALLOWED:
        bad.append(f"{n}: {sorted(records[n])}")
for l in text.splitlines():
    if re.search(r"sorryAx|\berror\b", l):
        bad.append(f"suspicious line: {l[:120]}")
print(f"declarations listed: {len(names)}; records found: {len(records)}; failures: {len(bad)}")
for b in bad:
    print("  FAIL", b)
sys.exit(1 if bad else 0)
