"""Check `#print axioms` output against the declarations listed in a Lean script.

usage: python3 -I check_axioms.py AXIOMS.lean OUTPUT.txt [--sources DIR]... [--exclude DIR]...

* Every `#print axioms NAME` line of AXIOMS.lean must have a matching record
  "'NAME' depends on axioms: [...]" in OUTPUT.txt (records may wrap over several lines).
* The axiom set of every record must be exactly {propext, Classical.choice, Quot.sound}.
  A line `#print axioms NAME -- fewer` allows a subset (a proof by `rfl` may use none).
* Any output line that mentions `sorryAx`, `error` or an unknown constant fails the check.
* A name recorded twice fails. With --compare OTHER (repeatable), every listed name must have
  the same axiom set in OTHER (the `#print axioms` output and the environment audit's records).
* With --sources DIR (repeatable): every `theorem` or `lemma` declared in DIR/**/*.lean
  (comments removed, namespace prefixes resolved, modifiers and `open ... in` allowed) must be
  listed, so no exported theorem is left out. This is a text check; scripts/AxiomsEnv.lean does
  the same from the Lean environment. Files under
  an --exclude DIR (repeatable) are skipped; the bridge excludes only the generated data
  J2Cert/Data/, whose theorems enter through `J2.tableOK` and `J2.closure_top_range` (listed).
Exit code 0 only if everything passes."""
import os, re, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scan_tokens import strip_comments

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
args = sys.argv[1:]
srcs, excl, cmp = [], [], []
for flag, acc in (("--sources", srcs), ("--exclude", excl), ("--compare", cmp)):
    while flag in args:
        i = args.index(flag); acc.append(os.path.normpath(args[i + 1])); del args[i:i + 2]
script, out = args
listed, fewer = [], set()
for l in open(script):
    m = re.match(r"#print axioms\s+(\S+)\s*(--\s*(\S+))?", l)
    if m:
        listed.append(m.group(1))
        if m.group(3) == "fewer":
            fewer.add(m.group(1))
text = re.sub(r"\n[ \t]+", " ", open(out).read())
def read_records(t):
    recs, dup = {}, []
    for m in re.finditer(r"^'(.+?)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                         t, re.M):
        if m.group(1) in recs:
            dup.append(m.group(1))
        recs[m.group(1)] = {x.strip() for x in m.group(3).split(",")} if m.group(3) else set()
    return recs, dup
records, dups = read_records(text)
bad = [f"duplicate record: {d}" for d in dups]
for other in cmp:   # --compare FILE: the same axiom set for every listed name in both reports
    orec, odup = read_records(re.sub(r"\n[ \t]+", " ", open(other).read()))
    bad += [f"duplicate record in {os.path.basename(other)}: {d}" for d in odup]
    for n in listed:
        if records.get(n) != orec.get(n):
            bad.append(f"{n}: {sorted(records.get(n) or [])} here, {sorted(orec.get(n) or [])} in {os.path.basename(other)}")
    print(f"compared with {os.path.basename(other)}: {sum(1 for n in listed if n in records and records.get(n) == orec.get(n))} of {len(listed)} records identical")
for n in listed:
    if n not in records:
        bad.append(f"missing record: {n}")
        continue
    ax = records[n]
    if ax != STANDARD and not (n in fewer and ax <= STANDARD):
        bad.append(f"{n}: {sorted(ax)}")
for l in text.splitlines():
    if re.search(r"sorryAx|error|[Uu]nknown (constant|identifier)", l):
        bad.append(f"suspicious line: {l[:160]}")
for src in srcs:
    declared = []
    for dp, dns, fs in os.walk(src):
        dns[:] = sorted(d for d in dns if os.path.normpath(os.path.join(dp, d)) not in excl)
        for f in sorted(fs):
            if not f.endswith(".lean"):
                continue
            ns = []    # stack of (name components, number of entries) per namespace/section
            code, _ = strip_comments(open(os.path.join(dp, f), encoding="utf-8").read())
            for l in code.splitlines():
                if m := re.match(r"\s*namespace\s+(\S+)\s*$", l):
                    ns.append(m.group(1).split("."))
                elif re.match(r"\s*(?:noncomputable\s+)?section\b", l):
                    ns.append([])          # a section adds no name prefix
                elif m := re.match(r"\s*end(?:\s+(\S+))?\s*$", l):
                    # `end A.B` closes `namespace A.B`, or the inner `namespace B` of `A`
                    k = len(m.group(1).split(".")) if m.group(1) else 1
                    while k > 0 and ns:
                        top = ns.pop(); k -= max(len(top), 1)
                elif m := re.match(r"\s*(?:open\b[^\n]*?\bin\s+)?(?:@\[[^\]]*\]\s*)?"
                                   r"(?:(?:private|protected|nonrec|noncomputable|scoped|unsafe|partial)\s+)*"
                                   r"(?:theorem|lemma)\s+(\S+)", l):
                    declared.append(".".join([c for t in ns for c in t] + [m.group(1)]))
    for d in declared:
        if d not in listed:
            bad.append(f"declared in sources but not listed: {d}")
    print(f"theorems declared in {os.path.basename(src.rstrip('/'))}/: {len(declared)}, all listed: "
          f"{all(d in listed for d in declared)}")
exact = sum(1 for n in listed if records.get(n) == STANDARD)
print(f"declarations listed: {len(listed)}; records found: {len(records)}; "
      f"exactly [propext, Classical.choice, Quot.sound]: {exact}; failures: {len(bad)}")
for n in listed:
    if n in records and records[n] != STANDARD:
        print(f"  note {n}: {sorted(records[n]) or 'no axioms'}")
for b in bad:
    print("  FAIL", b)
sys.exit(1 if bad else 0)
