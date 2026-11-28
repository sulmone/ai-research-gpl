# Defense, committee round 1 (2026-11-27)

Reviewers:
- GPT-6.2 Astra (read-only access to the files): **NOT READY**.
- Gemini 4 Carbon (text only): **READY AFTER REVISIONS**.
- Claude Fable 5.2 (text only): **READY AFTER REVISIONS**.

Each objection gets a verdict and the change made. "Accepted" means we agree and changed the
work. "Accepted in part" means we changed part of it and say why not the rest. "Deferred to
release" means the fix is a release step that cannot be done before package A is public.

Note: after this revision, the smoothed route was added (vendored DirichletSmoothing and
`GrhBachBridge/Smoothed.lean`). The counts below are those of the round-1 revision run. CHECKS.md
now records a later run with the larger counts (104 modules, 72 axiom records); it has not been
reviewed yet.

All results after revision came from one clean run in the sandbox:
- 10,096 Lake jobs;
- 52 of 52 axiom records exactly `[propext, Classical.choice, Quot.sound]`;
- `leanchecker` 95 of 95 bridge and vendored modules, plus 153 of 153 dependency modules;
- all negative tests pass;
- the backport diff matches its recorded hash.

## The main change: novelty narrowed (Fable 2)

Fable asked us to check shoup-grh's `ankenyType_unconditional`. If it gave a standard-axiom
subgroup bound, novelty claim 1 would be anticipated. We checked shoup-grh and the other
upstream folders in a 4.36 sandbox build (CHECKS.md, section 12):

- `Shoup.AnkenyTypeStatement` is a primitive-root bound:
  `∃ C, ∀ p prime ≠ 2, HasPrimitiveRootLE p (C (2^{ω(p−1)} log p)²)`. It is not a subgroup
  bound. No file of shoup-grh or erdos-985 mentions `Subgroup`.
- A primitive root lies outside every proper subgroup. So shoup-grh's theorems imply a
  subgroup bound for **prime** moduli only, with the factor `ω(p−1)^{21/5}`. Miller's argument
  needs composite moduli.
- **lls-grh's Theorem 1.1** (`LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH`) is different. We
  built it and printed its axioms: exactly the standard three. It is a subgroup bound for all
  `q ≥ 3000`: a prime unit `ℓ ∉ H` with `ℓ ≤ (log q + B(q))²`, where `B(q) = O((log log q)²)`.
  - Our numerical estimate: this is at most `6.6 log² q` for `q ≥ 3000`.
  - With the trivial argument below 3000, it would give the uniform unit form with a constant
    of about 47, much better than 1100.
  - That combination is not in Lean (upstream or here). lls-grh's closure is on Lean 4.36.

So the claim "first standard-axiom O(log² q) subgroup bound" is withdrawn. The novelty is now
the assembled statements: the uniform unit form for all `q`, Miller witnesses below `n`, and the
executable test, with standard axioms. All three are trivial consequences of upstream results,
at a poor constant. The revised paragraph is at the end of this file.

## Astra

| # | Objection | Verdict | Change |
|---|---|---|---|
| 1 | Release dependency graph never built: placeholder pin; the §1 checksum command cannot match §9 (prefixes, `.lake`) | Deferred to release; command fixed | Package A is not yet public, so no reachable commit exists. The release is now a scripted gate, `scripts/release-gate.sh`. It refuses the placeholder and requires full 40-hex revs for every dependency. It then fetches with plain git and verifies the pins, checks package A against the shipped full manifest `docs/package-a.SHA256SUMS` (36 files, full SHA-256, `.lake` excluded, checked by `scripts/check-package-a.sh`), builds everything from source (grh-lean included), and runs kernel-deps, the module counts, the negative tests, the scan and the backport diff. The current tree stops at step 1, as recorded in CHECKS.md. |
| 2 | License grant too broad: adapted files labelled -or-later; no dated §5(a) notices; Nonvanishing.lean lacks the 2023 Narayanan header; NOTICE calls lean4-cli Apache | Accepted | `MillerTest.lean`, `Statement.lean` and `Bound.lean` are GPL-3.0-only, with SPDX lines and "adapted from <file> at <commit>" headers. `Final.lean` (new) is GPL-3.0-or-later. The 13 changed vendored files carry a dated first-line notice. Nonvanishing.lean keeps both Mathlib headers (Narayanan 2023; Stoll–Loeffler–Tao 2024) and a dated change notice. `Vendor/MathlibBackport/LICENSE` was added. NOTICE item 7 now says lean4-cli is MIT. |
| 3 | The primitive-root specialization does not execute (`subgroupScanBound` is noncomputable); state the accounting convention | Accepted | New executable `primRoot1100 p := primRoot Nat.minFac p (millerBound1100 p + 1)`, proved correct (`primRoot1100_orderOf`). A `#guard` checks its output for every prime below 2000. The README says which expression executes (only `primRoot1100`), that `primRoot_final_subgroup` uses the noncomputable bound, the `p = 2` case, and package A's convention (`factorFuel` calls `spf N` twice per step; `oracleCalls` charges one query). |
| 4 | Fetch runs `lake exe cache get` before verifying pins; `verify_pins.py` ignores git exit codes; `GRH_LAKE` unauthenticated; kernel-deps can pass with one dependency missing | Accepted | `fetch` now: (1) plain-git clone of every dependency at its full hash (`fetch_deps.py`, which runs no Lean code), (2) verify, (3) Mathlib's cache tool, then verify again. The README and the script say exactly what runs outside the sandbox: Mathlib's `cache` executable at the verified pin. `verify_pins.py` checks every git exit code. `GRH_LAKE`: every `.olean` is hashed, the digest is printed, and `GRH_LAKE_DIGEST` makes a mismatch fail. kernel-deps requires each expected dependency (package A and Rudich–Rousseau) to be present and non-empty. New negative test: an extra expected dependency that does not exist makes kernel-deps fail. |
| 5 | `miller_witness` permits `a ≥ n`; export `a < n`; "no hypothesis" vs input conditions; the test returns `true` on 0 and 1 | Accepted | New `miller_witness_lt` with `0 < a < n`. The README says `miller_witness` admits `a = n` in the trivial range, so `miller_witness_lt` is the witness statement. "No hypothesis" became "no remaining analytic hypothesis", with the arithmetic conditions stated. The test's domain and its value on 0 and 1 are stated. |
| 6 | README `q ≤ 2` should be `1 ≤ q ≤ 2`; `grh_statements_agree` groups as `P ↔ (Q ∧ (R ↔ Q))` | Accepted | README says `1 ≤ q ≤ 2` (`q = 0` excluded by `[NeZero q]`). The theorem is now `(P ↔ Q) ∧ (R ↔ Q) := ⟨Iff.rfl, Iff.rfl⟩`; README corrected. |
| 7 | `diff-vs-upstream.sh` accepts a nonexistent directory, masks diff errors, does not enforce the result; CHECKS §6 says 88 | Accepted | The script requires a git checkout containing commit f34a548, reads upstream files from its git objects, fails on git or diff errors (exit 2), and checks the summary and the SHA-256 of the diff against recorded values (exit 1 on mismatch). Tested: a nonexistent directory gives exit 2. CHECKS §6 corrected (95 modules now). |
| 8 | Credit package A with the algorithm and cost theorem; label the axiom column; remove the `2^2500` infeasibility claim; follow grh-lean's own credit; say who adapted MillerTest.lean | Accepted | README credits package A with the construction, its correctness and the cost theorem; the bridge only discharges the premise and adds `primRoot1100`. The table column reads "additional axioms beyond the supplied GRH theorem". The `2^2500` claim is withdrawn, as unsupported. grh-lean is credited with its own README sentence (Alpöge's proof "with Claude"; "colleagues at Anthropic, and Claude"). AUTHORS.md says Claude Opus 5.5 adapted MillerTest.lean. |

## Fable

| # | Objection | Verdict | Change |
|---|---|---|---|
| 1 | Package A unpinned; git form and fetch never run; use full SHAs; §9 truncated | Deferred to release (as Astra 1) | Release gate as above. Every `rev` in the manifest is already a full 40-hex hash except the placeholder, and the gate enforces it. The full package A manifest is shipped in `docs/package-a.SHA256SUMS`. |
| 2 | Novelty claim 1 not checked against shoup-grh's `ankenyType_unconditional` | Accepted; claim narrowed | See "The main change" above. shoup-grh's theorem is a primitive-root bound, not a subgroup bound. But lls-grh's Theorem 1.1 is a standard-axiom subgroup bound for `q ≥ 3000`, which we verified ourselves. The claim is narrowed accordingly. |
| 3 | grh-lean enters as prebuilt object files not checked in this run; say which package supplies `Main` and `Solution` | Accepted in part | README and CHECKS say grh-lean enters as the `.olean` files of an earlier sandboxed build of 72fead1 (795 files, list digest `58072010…e51a`, recorded and checked by `GRH_LAKE_DIGEST`). That build was checked there by `leanchecker` (794/794) and independent kernels. This run did not replay it. The release gate builds grh-lean from source. `Main`, `Statements` come from grh-lean; `Solution` from Rudich–Rousseau. Not done now: a from-source grh-lean run (about 9,800 jobs) within this round. |
| 4 | Statements elaborated on top of ~1,000 third-party modules; add a small statement file; quote the definitions | Accepted | New `GrhBachBridge/Statement.lean` states every headline theorem as a `Prop`. Its import closure is Mathlib, package A's core (8 modules), 6 vendored statement modules and itself (counted by `scripts/sbx-build.sh modules`). `MillerTest.lean` proves each `Prop` by the corresponding theorem (`statement_*`, all standard axioms). The README quotes the definitions in "Definitions the statements use". The proofs rest on 1,038 modules beyond Mathlib (794 grh-lean, 145 Rudich–Rousseau, 8 package A, 91 vendored). |
| 5 | `miller_witness` and `bachSubgroupBound` trivially true up to about `2^17` | Accepted | README section "Where the content is: trivial ranges": the bounds are trivial for `n ≤ 157,541`; the proof uses the trivial branch below `2^17`; the test is brute force for `n ≤ 178,201`. `miller_witness_lt` (`a < n`) added. |
| 6 | `grh_statements_agree` misparenthesized; relation grh-lean vs riemann-hypothesis | Accepted | As Astra 6. README: the two projects share the statement text (from Alpöge's proof); their proofs are different code (grh-lean calls itself a rewriting of Alpöge's proof). |
| 7 | "Bach's bound" naming; verify Bach 1990 constants; cite grh-lean exactly; contact senamakel; put "trivial combination" and upstream native_decide results first | Accepted in part | Title now says "an Ankeny-type subgroup bound with constant 1100". Bach's constants are attributed through bach-sharp-grh's README quoting Bach (2 for integers, Theorem 2; 3 for integers prime to `m`, Theorem 3); we did not check the paper and say so. lls-grh's constant 2 is called "constant 2 (unit form, lls-grh)". grh-lean is cited by its README sentence. The first paragraphs state the trivial combination and the upstream `native_decide` results. Contacting senamakel is an outward action for Diana; it is listed under "Open" and in the release checklist. |
| 8 | §5(a) dated notices; Apache §4 for MathlibBackport; lakefile header vs README; SPDX lines | Accepted | As Astra 2. The lakefile header now says the work as a whole is GPL-3.0 and the file is GPL-3.0-or-later. Our Lean files have SPDX lines. |
| 9 | Inconsistencies: CHECKS §4 targets, §6 count, BACKPORT section reference, Bound.lean docstring, file counts, "primes up to 1,000,003" | Accepted | All fixed. The scan count (96) includes `scripts/Axioms.lean`; CHECKS says so. The README lists the five primes checked. |
| 10 | README wording ahead of the Lean statements (scan sizes, `log₂(p−1)` scans); RR conjunct independent of `p`; 550 vs 529 | Accepted in part | README now says the conjuncts bound the prime-factor count and the oracle-call list, and that per-scan sizes follow from `primRoot`'s definition, not from a conjunct. The RR conjunct's independence from `p` is stated. The statement is kept as one theorem, because it is package A's final statement at `C = 1100` and is reproduced verbatim. 529 is mentioned; 550 is kept (simpler proof; the constant is not the point). |
| 11 | `#guard` uses the evaluator; scan for `csimp`, `opaque`, `partial`, `elab`/`macro` | Accepted | README and the Lean file say `#guard` runs compiled or interpreted code, not the kernel, and is a sanity check only. `scan_tokens.py` reports these constructs (report only): 0 in `code/`. |
| 12 | Prior art: primality certificates, Miller–Rabin in other provers; vendor overlap; no human read the statements | Accepted | README: Mathlib's Lucas test is named; we did not search for AKS, Pratt or Pocklington certificates, or Miller–Rabin in other provers. AUTHORS.md states the vendor overlap (Fable and the authoring models are Anthropic's) and that no human has read the final statements, the main remaining risk. |

## Carbon

| # | Objection | Verdict | Change |
|---|---|---|---|
| 1 | Scripts, `code/Miller/*`, `Vendor/MathlibBackport`, LICENSE missing from the packet | Accepted | The round-2 packet will include `scripts/`, `code/Miller/`, `code/Vendor/MathlibBackport/` and `LICENSE`. The README now quotes the vendored definitions the statements use. |
| 2 | `grh_statements_agree` precedence | Accepted | As Astra 6. |
| 3 | Stale AUTHORS; CHECKS §4 and §6; BRIDGE-PACKAGE claim 6 arithmetic; Bound.lean docstring points to CHECKS | Accepted | AUTHORS.md names MillerTest.lean, Statement.lean and the vendored `code/Miller/`. CHECKS fixed. Bound.lean's docstring points to README "The two subgroup predicates". BRIDGE-PACKAGE.md is an internal release memo outside this folder; it is not part of the release. Its claim 6 is corrected: 13 changed files, one of which has both an import line and the `enorm` renames. |
| 4 | Date 2026-11-27 looks future-dated; pin gate | Refuted (date); deferred (gate) | 2026-11-27 is the actual date of the runs; the logs carry it. The pin gate is scripted (Astra 1). |

## Revised novelty paragraph (README, "What is new here")

> **Withdrawn in round 2** (DEFENSE-R2.md): the prior-work search of round 2 found
> amrehan/grh-miller, which already has Miller witnesses with constant 2 and a deterministic
> Miller test proved correct, with the standard axioms. Item 1 below is therefore wrong; the
> current statement is in the README, "Prior work, and what is new".

> 1. **Statements assembled, with the standard axioms only.** These Lean statements have, as far
>    as we found, no earlier version with the standard axioms only:
>    - the uniform unit-form subgroup bound for all `q` (constant 1100);
>    - Miller witnesses `0 < a < n`, `a ≤ 1100 log² n`, for every odd composite `n`;
>    - the executable Miller-type test `millerTest1100`, proved correct for every odd `n > 1`.
>
>    All three are trivial consequences of upstream results, and the constant is poor:
>    lls-grh's Theorem 1.1 would give about 47. This is not the first correct primality test in
>    Lean: trial division (Mathlib's `Nat.decidablePrime`) is correct and exponential in
>    `log n`. Mathlib also has the Lucas test (`Mathlib/NumberTheory/LucasPrimality.lean`). We
>    did not search for formalizations of AKS, Pratt or Pocklington certificates, or of
>    Miller–Rabin in other provers.
> 2. **For primitive roots: an executable instance, not a bound.**
>    - `primRoot1100` runs package A's construction with an executable scan bound.
>      `primRoot1100_orderOf` proves it correct with no remaining analytic hypothesis.
>    - The construction and its cost accounting are package A's.
>    - shoup-grh proves an existence bound and formalizes no search procedure.
> 3. **The environment.** The 85-file analytic closure of ankeny-grh is backported to Lean
>    v4.35.0 / Mathlib 56a00585. So it runs with grh-lean 72fead1 (instead of
>    riemann-hypothesis) and Rudich–Rousseau in one environment.
