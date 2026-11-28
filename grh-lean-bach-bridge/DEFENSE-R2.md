# Defense, committee round 2 (2026-11-27)

Round 2 reviewed the revision with constant 21/5: the certificates for `q < 2^17`
(`code/J2Cert/`), `GrhBachBridge/Sharp.lean` and `Statement.lean`, the smoothed route
(`Smoothed.lean`, added after round 1 and never reviewed before), the narrowed novelty
statement, the scripts, and the round-1 items.

Reviewers, first pass (2.1):
- GPT-6.2 Astra (read-only access to a copy of the files; it re-elaborated the J2Cert, Sharp,
  Statement and Smoothed files against built imports and kernel-evaluated sample data files):
  **NOT READY**. "The 21/5 proof and its interfaces pass this review. The release pin and the
  audit record need revision before publication."
- Gemini 4 Carbon (text only): **READY AFTER REVISIONS** (three minor objections).
- Claude Fable 5.2 (text only): **READY AFTER REVISIONS**. "The certificate design and its
  soundness proof are correct as far as they can be read."

No seat found an error in the mathematics or in the Lean proofs. All three checked the counting
argument (repeated prime, new odd prime by the Chinese remainder theorem, `p = 2`, the final
`|K| ≥ φ(q)`), the parsing (`take`/`drop`, fuel, `decode`), the Lucas induction of the prime
table, `yOf_le`, and the join of the ranges at `q = 2^17`. The objections are about the release
pin, the audit scripts, the record, the smoothed route's disclosure and prior work.

Verdicts used below: "Accepted" (we agree and changed the work), "Accepted in part" (we changed
part of it and say why not the rest), "Deferred to release" (a release step that cannot be done
before package A is public), "Refuted" (we disagree, with the reason).

## The release pin (Astra 4, Fable 1): deferred to release, and the gate is hardened

Both seats call the unpinned package A blocking for release. We agree that the release must not
happen without the pin and a passing gate. The pin cannot exist before package A is public:
package A is `github.com/sulmone/ai-research`, which is pushed first, by the same script. That
script (outside this repository) does, in order: push ai-research;
take its commit; `scripts/pin-package-a.sh COMMIT` in this folder; copy this folder, remove
`code/.lake`, run `scripts/release-gate.sh` on the copy; and only if the log says
"RELEASE GATE PASSED" commit and push this repository. A failed gate stops it before this
repository is committed. So nothing of this folder is published with a placeholder or with a
failed gate. What we changed:
- `release-gate.sh` now clears `GRH_LAKE`, `GRH_LAKE_DIGEST`, `MATHLIB_PKGS` and `OUT` (Astra 4:
  it can no longer inherit a prebuilt grh-lean or another Mathlib), runs the package A mutation
  test on the checkout it verified in step 3 (`PACKAGE_A_DIR` set to it), runs the second kernel
  on the certificate data, and regenerates the certificate data from `certgen/` and requires it
  to be byte-identical.
- The first paragraph of the README says that the checks ran against a local copy of package A,
  pinned by SHA-256, and that the public pin is set at release by the gate.
- **Rehearsal** (CHECKS.md, section 12a): the gate ran unchanged, with no network at all, on a
  copy made exactly as the push script makes it, pinned to a real git commit of the current
  ai-research tree (all files `git add -A` takes). Every git URL was redirected to a local
  repository holding the pinned commit, and Mathlib's cache step was replaced by the same cache
  files. grh-lean was compiled from source. Result: rehearsal 8 (28 November 2026) printed
  `RELEASE GATE PASSED`, peak memory 52.6 GB.
- What only the push can show: that GitHub serves the pushed commit and the `subDir` path, and
  that `lake exe cache get` downloads Mathlib's cache. The rehearsal used the same commit form,
  `subDir` and fetch script against local mirrors.
- **The rehearsal found a real defect, now fixed.** Without `MATHLIB_PKGS` (that is, in the real
  gate), `lake build` in the sandbox failed: replaying ProofWidgets' widget job from Mathlib's
  cache writes `widget/package-lock.json.hash` into the fresh, read-only checkout. All earlier
  runs mounted a local Mathlib tree that already had that file, so the gate of round 1 would
  have failed at the push, after package A was public. `sbx-build.sh` now makes only that
  directory writable when `MATHLIB_PKGS` is unset; the rehearsal then passed. (The rehearsal
  also showed that Lake rewrites a dependency's remote URL when it differs from the manifest,
  which needs a writable `.git`; in the real gate the clone is made from the manifest URL
  itself, so they agree.)

- **The rehearsals found a second defect, of memory, now fixed.** A single `leanchecker` replay
  of a vendored module needs up to about 52 GB (`Erdos985.Analytic.ExplicitFormula`; four other
  vendored modules need 30–39 GB; every module of ours needs at most 8 GB). The scripts ran 4–6
  replays at once; on a shared host that can exhaust memory, and a capped rehearsal was killed
  by its own memory cap. `sbx-build.sh` now runs one `leanchecker` at a time by default and
  `release-gate.sh` forces it (CHECKS.md, section 6). The gate scripts changed, so the gate was
  rehearsed again from source (CHECKS.md, section 12a).

## Astra

| # | Objection | Verdict | Change |
|---|---|---|---|
| 1 | Acceptance allows non-canonical encodings (short words, empty decode, unused fields); say so | Accepted | `J2Cert/Check.lean`'s docstring and the README ("The generator is not trusted") now say that the kernel checks the mathematical witness, not one encoding, and give the examples. No theorem changes. |
| 2 | Opening bullets: "every positive modulus", "at most … bases, correct for odd `n > 1`"; "three times slower" is a ratio of base limits | Accepted | Done. |
| 3 | Smoothed-route table omits the `spf` premise and calls a prime-factor count a scan count | Accepted | The table states the oracle condition (`spf` agrees with `Nat.minFac` on `2 ≤ m ≤ p − 1`), the two counts as package A states them, and that the Rudich–Rousseau conjunct bounds the cost of the listed factoring queries. |
| 4 | Unpinned package A; gate inherits `GRH_LAKE`; package A mutation test optional | Accepted in part; pin deferred to release | See "The release pin". |
| 5 | CHECKS.md mixes runs (§5 "failures: 7" vs §8; §12a missing); AUTHORS says "exactly" | Accepted | The 2.1 packet had a draft. CHECKS.md is now written from the log of one final clean run (sections 1–11b) and from the rehearsal log (12a). Your rerun matches ours: 119 records, 112 exact, 7 with a subset, 0 failures (now 120, see CHECKS). AUTHORS.md now says "only the standard three … all but seven lemmas exactly". |
| 6 | Audit scripts: path exception unanchored, line-by-line scan, `decide +native` missed, indented declarations missed, data excluded from coverage; add a table control | Accepted | `scan_tokens.py`: a lexer for strings, raw strings and character literals; a string with a comment marker is a hit; `decide +native`, `\baxiom\b`, `macro`/`elab`/`syntax`/`notation`/`initialize`/`run_cmd` and elaborator attributes are hits; the `decide +kernel` exception is anchored to the generated file names directly under `<scanned dir>/J2Cert/Data/`, and those files must match a line grammar of `gen_lean.py`'s output. New `scripts/AxiomsEnv.lean` enumerates declarations from the Lean environment: every theorem of `GrhBachBridge.*` and `J2Cert.*` outside the data must be listed; every theorem of these modules, the data included, must use only the standard axioms; the data modules must hold only the generated names. The release gate regenerates the data and requires byte identity. A table control (`PosTable`) was added. |
| 7 | `diff-vs-upstream.sh` hashes only the names of new files; ship or link NOVELTY-SEARCH.md; keep priority to the all-moduli unit form | Accepted | New files are hashed (`NEW <path> sha256 <hash>`), recorded digest updated (BACKPORT.md). `docs/NOVELTY-SEARCH.md` ships and is linked. The priority claim is now narrower still: the unit form for every positive modulus, new for composite moduli (Fable 5). |

## Carbon

| # | Objection | Verdict | Change |
|---|---|---|---|
| 1 | `strip_comments` mis-handles `"\\"`, char and raw strings; `decide + kernel` with spaces; `axiom` anchored at line start | Accepted | As Astra 6. The docstring says the scan is a lint, defence in depth behind the axiom checks and the kernels. |
| 2 | `check_axioms.py` source parser: modifiers, comments, dotted namespaces, `in` forms | Accepted | Comments are stripped with the scan's lexer; `noncomputable`/`scoped`/`unsafe`/`partial`, leading spaces and `open … in` are recognised; `namespace A.B` / `end A.B` pop correctly. The environment audit (`AxiomsEnv.lean`) does the same check from Lean's environment, so the text parser is no longer the only coverage check. |
| 3 | No `Prop` for the coprime form; stale docstrings in Statement.lean and Smoothed.lean | Accepted | `Statement.SubgroupBoundCoprimeSharp` and `statement_subgroupBoundCoprimeSharp`; both docstrings fixed. |

## Fable

| # | Objection | Verdict | Change |
|---|---|---|---|
| 1 | Package A unpinned; main run used prebuilt grh-lean | Deferred to release; rehearsed | See "The release pin". The rehearsal compiled grh-lean from source. |
| 2 | `#print axioms` runs in an environment the audited code can reprogram; report-only constructs; data excluded; regen optional; second kernel | Accepted | (a) The report-only constructs and code-at-import constructs now fail the scan (0 in `code/`). (b) `scripts/AxiomsEnv.lean` computes every axiom record without elaborating a command: `importModules` with no initializers and no environment extensions, and its own walk over the imported declarations (types, values, recursor rules, the constructors of inductive types; a pass to a fixed point closes dependency cycles; Lean's `collectAxioms` and the axiom data cached in `.olean` files are not used); its records must agree with `#print axioms`. (c) The data must match the line grammar, and the gate regenerates it byte for byte. (d) A second kernel, lean4lean (bundled with Lean v4.35.0), re-checks all 160 data modules (exported with `leanexport`): KERNEL2-RESULT; a copy of one export with one changed exponent field was rejected. Not done: nanoda; lean4lean on the J2Cert modules that import Mathlib (`Sound`, `Final`, `All`) and on `Sharp` — these are replayed by `leanchecker` only. |
| 3 | Scan fooled by strings; path exception; coverage misses instances, indented and `open … in` declarations | Accepted | As Astra 6 and Carbon 2. |
| 4 | Smoothed route: definitions not quoted, third predicate `Miller.SubgroupBound`, trivial range, no `_lt` version, stale docstring, attribution | Accepted in part | The README quotes `psi1`, `SmoothedPsiBound(Weak)`, `bachBound(Weak)` and `Miller.SubgroupBound` (with `BachSubgroupBound C ↔ SubgroupBound (C log²)`). The trivial range is stated: `16 C² log² n + 1 ≥ n` for `n ≤ 179,581,772`, where `a = n` works and `bachBound cSmooth p ≥ p`; there is no `a < n` version on this route, and the README says so and points to `miller_witness_lt_sharp`. Docstring fixed. Attribution: the library's files name no author; the reviewer is credited as "an unnamed independent AI reviewer, run under a person's direction", following the reviewer's own description of its work and the credit form the author of this repository chose. The README and NOTICE now say that it is that reviewer's own library, not a review of this work, and that no committee has reviewed its internals (the kernel checks it; its round-2 review covered only the wrapper `Smoothed.lean`). We cannot name a person who did not sign it. |
| 5 | Prime moduli under-credited (assuming-rh `SmallGenerators.lean`; grh-miller's character form gives the unit form for primes); cite HaveMindHive/bach-sharp-stepA | Accepted | We read both (sources, not built). The README now has a "Prime moduli" paragraph; claim 1 is new only for composite moduli; claim 2 says the primitive-root instance could run on constant 2. bach-sharp-stepA is cited. |
| 6 | "Bach's constant 21/5" in Sharp.lean; "Ankeny–Bach" in Statement.lean | Accepted | Now "ankeny-grh's constant 21/5" and "the subgroup bound". The predicate keeps its upstream name `BachSubgroupBound`; the constant-1100 files keep their round-1 text. |
| 7 | `Sound.lean` labelled new GPL-3.0-or-later but restates `smallUnits` | Accepted | `Sound.lean` is GPL-3.0-only with the source named in its header; README and NOTICE updated. |
| 8 | Stale text: Statement.lean header; DEFENSE-R1 novelty paragraph; no coprime `Prop` | Accepted | Fixed; DEFENSE-R1's paragraph is marked withdrawn, with the reason. |
| 9 | Negative tests narrow; stale-olean risk of an in-place edit | Accepted in part | Seven mutations on the real data (exponent, generator above `yOf`, generator not coprime, chain prime not in the table, chain not ending at `q`, one modulus beyond the data, a wrong table factorization) each evaluate to false in the kernel; two controls (range and table) pass. The scripts call them smoke tests; the soundness proof is the guarantee. In-place edits: the gate builds from a copy with no `.lake` at all, so no stale `.olean` exists there, and it also requires the data to be byte-identical to `certgen/`'s output. |
| 10 | Include sample data files and `gen_lean.py`; say `closure_top_range` and `bach_small_sharp` use no GRH; qualify "the proposition that ankeny-grh's computations establish" | Accepted | Round 2.2's packet includes them. README updated both places. |
| 11 | senamakel not contacted; no human has read the statements | Open (not ours to close here) | Listed under "Open" and in the release report. Contacting the author is an outward action for the author of this repository. |

## Second pass (2.2)

Reviewers: Astra **READY AFTER REVISIONS** (blocking for the scripted push as written: the
inherited `DEPS_EXPECTED`/`AXIOMS`, the comparison of the two axiom reports, the axiom-type walk,
and the record); Carbon **READY AFTER REVISIONS** (blocking: the placeholders and the missing
section 12a); Fable **READY AFTER REVISIONS** (B1: the placeholders; B2: the README must stay
true after the pin; plus the gate's environment and lean4lean's provenance). No seat found a
mathematical problem. Round-2.1 items were judged resolved or partly resolved; the remaining
points are below.

| # | Objection (2.2) | Verdict | Change |
|---|---|---|---|
| Astra | `release-gate.sh` inherits `DEPS_EXPECTED` (kernel-deps could replay only package A) and `AXIOMS` | Accepted | The gate also unsets `AXIOMS`, `DEPS_EXPECTED` and `K2_JOBS`, and checks the pins again at the end. |
| Astra | The walk stops at an axiom without its type | Accepted | An axiom's entry is itself plus what its type mentions; a constant mentioned but missing from the environment is now a failure (it was an empty set). |
| Astra, Fable N1 | The two axiom reports are never compared; duplicate records | Accepted | `check_axioms.py --compare`: every listed name must have the same axiom set in the `#print axioms` output and in the environment audit; duplicate records fail. Real result: 120 of 120 identical. |
| Fable N1 | Only theorems get the axiom check; an axiom declared in our modules is not flagged; `auxName` too broad; the walk trusts `.olean` contents | Accepted | Every declaration of `GrhBachBridge.*` and `J2Cert.*` (17,082) is checked, and none may be an axiom; the generated-name exemptions are narrowed to `eq_N`, `match_N`, `proof_N` and Lean's internal names; the docstring says that the walk reads the `.olean` files and that their type-checking is the replay's job. |
| Astra, Fable N5 | The scan searches one line at a time; `«…»`; keywords only at line start; `attribute [...]` forms; `declare_syntax_cat` | Accepted | A two-line window finds split tokens; `«` is a hit; the elaborator keywords are matched anywhere; `attribute [command_elab …]`, `csimp` anywhere and `declare_syntax_cat` are hits. Negative tests plant each. (0 hits in `code/`.) |
| Fable N3, Astra | lean4lean's provenance; no in-gate rejection control; no check that each export holds its theorem | Accepted | The `kernel2` step fails unless `lean4lean` and `leanexport` are in the toolchain's `bin/` and logs their SHA-256; each export must contain its root theorem and lean4lean must report `checked N declarations`. New negative test 2g: lean4lean accepts the export of `Q0127` and rejects a copy with one changed exponent field, at `J2.q04095_ok`. |
| Fable N2 | The README implies grh-lean is replayed and scanned in the gate | Accepted | The README's Status and CHECKS §6 say grh-lean is compiled from source there but not replayed or scanned (its earlier replay and independent kernels are in "Trust chain"). |
| Fable N4 | ProofWidgets' `widget/` is writable | Accepted in part | Only that directory is writable, and only when no local Mathlib tree is mounted; the gate now verifies all pins again after the last sandboxed step (`verify_pins.py` ignores untracked files, such as the hash file Lake writes). |
| Fable B2 | After the pin, the README would still say "not pinned" and "round 2 in progress" | Accepted | The README's Status is now true before and after the pin, and states the review result. CHECKS §11 is labelled as the check of the working copy before the pin. Attaching the real gate log to the release is a step of the push script, which is outside this repository; the release report asks the author to keep it. |
| Fable N7 | 17 vs 16 minutes; CHECKS §2 described 6 parallel checkers | Accepted | README says 16 minutes; CHECKS is now the record of the final gate run (one checker at a time). |
| Fable 6 | One docstring in `Sharp.lean` still says "Bach's bound" | Deferred | A docstring only; changing it would mean another build of the final tree. Next revision. |
| Fable 11 | senamakel not contacted; no human reading | Open | The author's call; in the release report. |
| B1, Carbon, Astra 5 | Placeholders, missing §12a, PENDING results | Accepted | Filled from the final gate run: rehearsal 8 printed `RELEASE GATE PASSED` (28 November 2026, peak memory 52.6 GB). |

