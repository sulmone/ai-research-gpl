"""Forbidden-token scan of Lean sources.

usage: python3 -I scan_tokens.py DIR_OR_FILE...

Looks in every *.lean file (outside .lake directories) for: sorry, admit, native_decide,
`decide +native`, `axiom` declarations, implemented_by, extern, debug.skipKernelTC and other
`set_option`s that touch the kernel or debug flags, Lean.ofReduceBool / ofReduceNat,
trustCompiler, `decide +kernel`, `unsafe`, and constructs that change how code is compiled or
elaborated or that run code at import: `@[csimp]`, `opaque`, `partial def`, `syntax`, `macro`,
`macro_rules`, `elab`, `elab_rules`, `notation`, `infix`/`prefix`/`postfix`, `initialize`,
`builtin_initialize`, `declare_syntax_cat`, `run_cmd`/`run_elab`/`run_meta`, the attributes
`command_elab`, `term_elab`, `tactic`, `macro`, `init`, `builtin_*` (in `@[...]` or
`attribute [...]`), and the quote `«` (escaped identifiers). These words are matched anywhere in
the code, and a token split over two lines is found too. Any of them fails the scan.

Comments (`-- ...`, nested `/- ... -/`) are removed before the search by a small lexer that
knows string literals (with escapes), raw strings `r#"..."#` and character literals, so words in
documentation do not count; comment hits are listed separately as notes. A string literal that
contains `/-`, `-/` or `--` is itself a hit (so a string cannot be used to confuse the lexer).

One exception: `decide +kernel` is allowed in the generated certificate data, that is in files
`J2Cert/Data/{Table,All,TabNNN,QNNNN}.lean` directly under a scanned directory (normally `code/`).
There it is counted, not failed, and every line must have one of the shapes that
certgen/gen_lean.py writes (a line grammar). Everywhere else `decide +kernel` is a hit, and every
other token is a hit in the data too.

This scan is a lint, defence in depth. The guarantees are `#print axioms` (scripts/Axioms.lean),
the environment audit (scripts/AxiomsEnv.lean) and the kernel replay.
Exit code 0 only if no code hit is found."""
import os, re, sys

PAT = re.compile(
    r"\bsorry\b|\badmit\b|\bnative_decide\b|decide\s*\+\s*native|implemented_by|\bextern\b"
    r"|skipKernelTC|set_option\s+(?:debug\.|kernel|maxRecDepth\s+\d{6,}|trace\.Kernel)"
    r"|ofReduceBool|ofReduceNat|trustCompiler|decide\s*\+\s*kernel|\bunsafe\b|\baxiom\b"
    r"|\bcsimp\b|\bopaque\b|\bpartial\s+def\b"
    r"|\b(?:syntax|macro|macro_rules|elab|elab_rules|notation|infix[lr]?|prefix|postfix"
    r"|initialize|builtin_initialize|declare_syntax_cat)\b"
    r"|\brun_cmd\b|\brun_elab\b|\brun_meta\b|«"
    r"|(?:@|attribute\s*)\[[^\]]*\b(?:command_elab|term_elab|tactic|macro|init|builtin_\w+)\b", re.M)
# `PAT` without `decide +kernel`, for the certificate data (see the docstring)
PAT_DATA = re.compile(PAT.pattern.replace(r"|decide\s*\+\s*kernel", ""), re.M)
KERNEL_DECIDE = re.compile(r"decide\s*\+\s*kernel")
DATA_NAME = re.compile(r"(?:Table|All|Tab\d{3}|Q\d{4})\.lean")
# the line shapes of certgen/gen_lean.py (after comments are removed; blank lines allowed)
DATA_LINES = [re.compile(x) for x in (
    r"import J2Cert\.(?:Check|Sound|Data\.(?:Table|Tab\d{3}|Q\d{4}))",
    r"namespace J2", r"end J2",
    r"def (?:PM|GT|q\d{5}|tab\d{3}) : Nat := 0x[0-9a-f]+",
    r"theorem q\d{5}_ok : checkQs PM GT \d+ \d+ \(decode \d+ q\d{5}\) = true := by",
    r"theorem tab\d{3}_ok : tabOK PM GT \d+ \d+ \(decode \d+ tab\d{3}\) = true := by",
    r"  decide \+kernel",
    r"theorem Q\d{4}_ok \(q : Nat\) \(h1 : \d+ ≤ q\) \(h2 : q < \d+\) :",
    r"    ∃ n lo l, lo ≤ q ∧ q < lo \+ n ∧ checkQs PM GT n lo l = true := by",
    r"  by_cases hq\d{5} : q < \d+",
    r"  · exact ⟨_, _, _, by omega, by omega, q\d{5}_ok⟩",
    r"  omega",
    r"theorem tableOK : TableOK PM GT := by",
    r"  apply tableOK_of_cert", r"  intro p hp", r"  have hlt := isP_lt hp",
    r"  by_cases h\d+ : p < \d+",
    r"  · exact tabOK_sound _ _ _ tab\d{3}_ok p \(by omega\) \(by omega\) hp",
    r"theorem closure_top_range \(q : ℕ\) \(h1 : 3 ≤ q\) \(h2 : q < 131072\) :",
    r"    haveI : NeZero q := ⟨by omega⟩",
    r"    Subgroup\.closure \(smallUnits q \(yOf 21 5 q\)\) = ⊤ := by",
    r"  have key : ∃ n lo l, lo ≤ q ∧ q < lo \+ n ∧ checkQs PM GT n lo l = true := by",
    r"    by_cases hQ\d{4} : q < \d+",
    r"    · exact Q\d{4}_ok q \(by omega\) \(by omega\)",
    r"    omega",
    r"  obtain ⟨n, lo, l, hl, hu, hc⟩ := key",
    r"  exact checkQs_sound tableOK n lo l hc q hl hu \(by omega\)")]


def strip_comments(s):
    """Replace comments by spaces, keeping newlines (so line numbers stay right). Returns the
    stripped text and a list of (line, problem) for string literals that contain comment
    markers."""
    out, bad, i, n, depth, line = [], [], 0, len(s), 0, 1

    def emit(ch):
        out.append(ch if ch == "\n" else (ch if depth == 0 else " "))
    while i < n:
        c = s[i]
        if depth > 0:                                   # inside a block comment (nested)
            if s.startswith("/-", i):
                depth += 1; out.append("  "); i += 2; continue
            if s.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if c == "\n" else " "); line += c == "\n"; i += 1; continue
        if s.startswith("--", i):                       # line comment
            j = s.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        if s.startswith("/-", i):
            depth = 1; out.append("  "); i += 2; continue
        m = re.match(r'r(#*)"', s[i:]) if c == "r" and (i == 0 or not (s[i - 1].isalnum() or s[i - 1] in "_'.")) else None
        if m:                                           # raw string r#"..."#
            end = '"' + m.group(1)
            j = s.find(end, i + len(m.group(0)))
            j = n if j < 0 else j + len(end)
            lit = s[i:j]
            if "/-" in lit or "-/" in lit or "--" in lit:
                bad.append((line, "comment marker inside a raw string literal"))
            out.append(lit); line += lit.count("\n"); i = j; continue
        if c == '"':                                    # string literal with escapes
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            j = min(j + 1, n)
            lit = s[i:j]
            if "/-" in lit or "-/" in lit or "--" in lit:
                bad.append((line, "comment marker inside a string literal"))
            out.append(lit); line += lit.count("\n"); i = j; continue
        if c == "'" and (i == 0 or not (s[i - 1].isalnum() or s[i - 1] in "_'.!?")):
            m = re.match(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", s[i:])
            if m:                                       # character literal
                out.append(m.group(0)); i += len(m.group(0)); continue
        out.append(c); line += c == "\n"; i += 1
    return "".join(out), bad


def data_root(path, roots):
    """True for a generated data file J2Cert/Data/<name>.lean directly under a scanned root."""
    p = os.path.normpath(os.path.abspath(path))
    for r in roots:
        rel = os.path.relpath(p, os.path.normpath(os.path.abspath(r)))
        parts = rel.split(os.sep)
        if len(parts) == 3 and parts[:2] == ["J2Cert", "Data"] and DATA_NAME.fullmatch(parts[2]):
            return True
    return False


def main():
    roots = [a for a in sys.argv[1:] if os.path.isdir(a)]
    files = []
    for a in sys.argv[1:]:
        if os.path.isfile(a):
            files.append(a)
        for dp, dns, fs in os.walk(a):
            dns[:] = sorted(d for d in dns if d != ".lake")
            files += [os.path.join(dp, f) for f in sorted(fs) if f.endswith(".lean")]
    hits, notes = [], []
    allowed = ndata = 0   # `decide +kernel` in the generated data; number of data files
    for f in files:
        raw = open(f, encoding="utf-8").read()
        code, bad = strip_comments(raw)
        for k, why in bad:
            hits.append(f"{f}:{k}: {why}")
        rl, cl = raw.splitlines(), code.splitlines()
        data = data_root(f, roots)
        ndata += data
        pat = PAT_DATA if data else PAT
        for k, line in enumerate(cl):
            if data and KERNEL_DECIDE.search(line):
                allowed += 1
            if pat.search(line):
                hits.append(f"{f}:{k + 1}: {rl[k].strip()[:140]}")
            elif k + 1 < len(cl) and not pat.search(cl[k + 1]) and pat.search(line + " " + cl[k + 1]):
                # a token split over two lines (e.g. `decide` and `+native`)
                hits.append(f"{f}:{k + 1}: (with the next line) {rl[k].strip()[:120]}")
            elif pat.search(rl[k]):
                notes.append(f"{f}:{k + 1}: {rl[k].strip()[:140]}")
            if data and line.strip() and not any(r.fullmatch(line.rstrip()) for r in DATA_LINES):
                hits.append(f"{f}:{k + 1}: not a line shape of certgen/gen_lean.py: {rl[k].strip()[:100]}")
    print(f"files scanned: {len(files)}; code hits: {len(hits)}; hits in comments only: {len(notes)}")
    print(f"allowed: `decide +kernel` in the generated data (J2Cert/Data/, {ndata} files, line grammar checked): {allowed}")
    for h in hits:
        print("  HIT ", h)
    for h in notes:
        print("  note (comment)", h)
    sys.exit(1 if hits or not files else 0)


if __name__ == "__main__":
    main()
