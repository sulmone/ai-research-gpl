# Novelty search: kernel-checked replacement of ankeny-grh's `native_decide` chunks

Date: 2026-11-27 (local). Searches ran 2026-11-28 01:50 to 02:20 UTC. Read-only. No contact with anyone.

## Answer

1. Nobody has replaced ankeny-grh's eight `native_decide` chunks. Nobody has replaced lls-grh's 15 chunks either.
   At the latest conjectures-lean commit (`f34a5482921096c7f0a7c40e43aca1dc21987635`, 2026-11-27 15:32:04 UTC,
   the default branch `main`), all eight files `conjectures/ankeny-grh/Ankeny/Compute/Chunk0.lean` to `Chunk7.lean`
   still end in `native_decide`. No branch and no pull-request head of conjectures-lean touches `ankeny-grh` after
   the folder import of 2026-11-26. No issue or pull request asks for this change.
2. A different project already proves stronger Miller results with the standard axioms only. This contradicts two of
   our three planned claims. `amrehan/grh-miller` (first commit 2026-11-22, head `e3e573a`, Apache-2.0) proves:
   * Bach's Theorem 2 in character form with Bach's constant 2: `Bach.bach_char`
     (a nontrivial character that is 1 on every `0 < n < x` forces `x < 2 log² m`);
   * a Miller witness `a < 2 log² n` for every odd composite `n` (`Bach.exists_miller_witness_lt`);
   * an executable deterministic Miller test `millerPrime`, proved correct (`millerPrime_iff`), with about
     `2(⌊0.7(⌊log₂ n⌋+1)⌋+1)²` bases (fewer than our `3(⌊log₂ n⌋+1)²`);
   * the unit (subgroup) form for every modulus, but only with the weak constant `270 (log q + 1)²`
     (`GRHMiller.exists_small_not_mem`).
   Its README says every theorem uses only `propext`, `Classical.choice`, `Quot.sound`, with no `native_decide`.
   A third party (`RiskAverseTech/assuming-rh`) rebuilt the conditional library and reports the same three axioms.
   An `Unconditional/` file removes GRH with Alpöge's proof. I did not build it.
   Its small moduli `3 ≤ m < 49152` are a kernel computation (`decide +kernel`, 24 chunks) with a checker proved sound.
3. So the claim that survives is narrow. It is the unit form `Ankeny.BachSubgroupBound (21/5)` for every modulus `q`,
   hypothesis-free and with the standard axioms only. I found no prior proof of a unit-form bound with a constant
   at or below 21/5 for all moduli that uses only the standard axioms. The nearest results are these:
   * lls-grh: constant 2, with 15 `native_decide` axioms;
   * ankeny-grh: constant 21/5, with 8 `native_decide` axioms;
   * grh-miller: constant `270 (log q + 1)²`, standard axioms;
   * assuming-rh `SmallGenerators.lean`: constant 2, prime moduli only, GRH as a hypothesis, standard axioms.
4. The technique is not new. Prior art:
   * the "skeptical" two-level method: an outside program finds a certificate and the proof assistant checks it
     by reflection (Grégoire, Théry and Werner 2006, after Caprotti and Oostdijk);
   * Pratt and Lucas certificates (Isabelle AFP 2013; Mathlib `lucas_primality`);
   * `decide +kernel` used instead of `native_decide` for large checks (Lean reference; the Lean 4 four-colour
     proof; NativeTrust, a tool that re-proves `native_decide` facts in the kernel, which ships Pratt certificates);
   * in this same family of projects: lls-grh's untrusted-generator nonresidue certificates checked by
     `decide +kernel`; grh-miller's kernel-checked table of primitive-root certificates; and the paused
     `bach-sharp-gap` design of per-modulus Frattini/echelon generation certificates.
5. Not reached: GitHub code search (no GitHub login was used; grep.app answered with a bot check).
   The public Zulip archive stops at 2026-02-28. Live Zulip search works without login only on web-public channels.
   The standalone repositories `senamakel/ankeny-grh`, `miller-grh` and `shoup-grh` are not public.

## Queries

`REST` means unauthenticated `curl https://api.github.com/...` (the `gh` CLI was not logged in).

| # | where (tool/site) | exact query or API call | hits | relevant hits |
|---|---|---|---|---|
| 1 | gh CLI | `gh repo list senamakel --limit 200`; `gh api 'repos/senamakel/conjectures-lean/commits?per_page=100'` | failed | `gh` not authenticated ("To get started with GitHub CLI, please run: gh auth login"). All later GitHub calls use git or unauthenticated REST. |
| 2 | git | `git clone --filter=blob:none https://github.com/senamakel/conjectures-lean.git` | 1713 commits on `main`, 139 heads | `origin/main` = `f34a5482921096c7f0a7c40e43aca1dc21987635`, 2026-11-27T15:32:04Z, "docs(atlas): record OMA proof packaging limits". This is the commit the bridge vendors from, so there is no newer commit on `main`. Other branches are newer (latest `schur-six-539-witness-packing`, 2026-11-27 16:22 UTC), but none touches GRH folders. |
| 3 | git | `git ls-remote origin`; `git fetch origin '+refs/pull/*/head:refs/pr/*'` | 133 PR heads | Searched with #4 to #6 below. |
| 4 | git | `git log --all -- conjectures/{ankeny,lls,miller,shoup}-grh conjectures/bach-* {ankeny,lls,miller,shoup}-grh bach-*` | 32 commits | For ankeny-grh, lls-grh, miller-grh and shoup-grh, only the import (`4ab2731`, `3d91570`, `c8285ce`, `a4b30f6`, 2026-11-26), the folder move `2247f88` and the deps change `17bf2f5`. All other commits are in bach-sharp-grh and bach-corollaries-grh. |
| 5 | git | `git log --all -i --grep=native_decide --grep=kernel --grep=ankeny --grep=bach` | about 60 | None replaces the ankeny or lls chunks. `39cd31d` (bach-sharp-grh) proves `closure_three` "directly instead of by kernel decide". |
| 6 | git | `git log --all -G 'decide \+kernel\|Pratt\|Lucas\|certificate' -- <GRH folders>` | 9 | All are bach-sharp-grh, including the gap-certificate design `b06c35e`, `3d0cd74`, `fb3391a`. |
| 7 | git | `git grep -nE 'native_decide\|decide \+kernel\|Lean.ofReduceBool\|trustCompiler' origin/main -- conjectures/{ankeny,lls,miller,shoup}-grh` | many | `Ankeny/Compute/Chunk0..7.lean` each `native_decide`. The ankeny-grh README records 8 `native_decide` axioms for `bach_unconditional`. lls-grh `C114_*` chunks are `native_decide`. No `decide +kernel` in ankeny-grh. |
| 8 | git | `git grep -c native_decide origin/main -- conjectures/bach-sharp-grh conjectures/bach-corollaries-grh conjectures/bach-sorenson-grh` | 10 files | bach-sharp-grh `Compute/S0..S3`, `L0..L1` use `native_decide`. bach-corollaries-grh has none of its own but inherits lls-grh's 15. |
| 9 | git | `git show origin/bach-sharp-gap:conjectures/bach-sharp-grh/{STATUS.md,docs/GAP.md}` | 2 files | Paused design of a Frattini/echelon generation certificate (`genCert`), computed inside Lean, with no soundness proof yet. |
| 10 | git | READMEs of `miller-grh`, `shoup-grh`, `ankeny-grh`, `bach-sorenson-grh`, `weinberger-grh`, `grosswald-grh`, `primitive-root-sq-grh`, `artin-grh` at `origin/main` | 8 | miller-grh: GRH theorems "standard three + 8 `native_decide`". shoup-grh: standard three, but a different statement (primitive roots). |
| 11 | REST | `repos/senamakel/conjectures-lean/issues?state=all&per_page=100` (pages 1, 2) | 133 | None about ankeny or lls `native_decide`. #29 (open, paused) is the bach-sharp gap. #31 (open, paused) vendors grh-lean. |
| 12 | REST | `users/senamakel/repos?per_page=100&sort=pushed` (pages 1, 2) | 129 | No public `ankeny-grh`, `miller-grh`, `shoup-grh`. `lls-grh` and `bach-sorenson-grh` exist. |
| 13 | git | `git ls-remote https://github.com/senamakel/{ankeny-grh,lls-grh,miller-grh,shoup-grh,bach-sorenson-grh}.git` | 2 of 5 | ankeny-grh, miller-grh, shoup-grh: "could not read Username" (private or absent). |
| 14 | git + REST | clone `senamakel/lls-grh`; `git grep native_decide / 'decide +kernel'` on `main`, `finality`, `round10`, `readme-tone`; `repos/senamakel/lls-grh/issues?state=all` | 9 issues, all closed | `main` (`649ccd8`, 2026-11-25): 35 files with `native_decide`, 23 with `decide +kernel`. `LLS/NonresidueCert.lean`: generated certificates checked by `decide +kernel` (technique prior art). No issue about removing chunks. |
| 15 | REST | `repos/senamakel/conjectures-lean/forks` | 0 | none |
| 16 | REST + git | `repos/lsernau/grh-lean`; `.../issues?state=all`; shallow clone; `grep -iE 'bach\|ankeny\|miller\|native_decide'` in `*.md` | 6 issues; 1 commit `72fead1` | Nothing about Bach, Ankeny or Miller consequences (the only "Miller" hits are Miller–Schmid and Miller–Stephens-Davidowitz references). |
| 17 | REST | `repos/leanprover-community/riemann-hypothesis` | 1 | Exists. 1365 open issues and PRs. |
| 18 | REST | `search/issues?q=repo:leanprover-community/riemann-hypothesis+ankeny` / `+native_decide` / `+Bach` | 0 / 100 / 0 | `native_decide` hits are performance PRs. #9690 asks whether consequences are wanted (prime counting, Schoenfeld). Nothing on Bach or Miller. |
| 19 | REST | `search/issues?q=repo:senamakel/conjectures-lean+native_decide` / `+kernel` / `+certificate` / `+chunk` | rate-limited / 7 / 18 / 3 | Only #29 (bach-sharp gap) is relevant. None about ankeny chunks. |
| 20 | grep.app | `https://grep.app/api/search?q=BachSubgroupBound` (and `closure_top_range`, `chunk_ok_0`, `ankeny-grh`, `smallUnits`, `LeastNonresidueBound`, `millerTestGRH_iff_prime`) | blocked | HTTP 429, "Vercel Security Checkpoint". GitHub code search needs a login. Not reached. |
| 21 | exa | `BachSubgroupBound Lean ankeny-grh native_decide` | 10 | ChatAndBuild/conjectures (superproject, all chunked results use `native_decide`); Sutherland's grh-lean check pages; zeta.teal-sea (QRH 7/8 bounds, not kernel-checked). |
| 22 | exa | `Lean 4 formalization Bach's bound least non-residue GRH explicit constant deterministic Miller test` | 10 | Bach 1990 PDF; LLS arXiv 1309.3595; hexagon 2611.00115 (Turing-machine counts). No standard-axiom Bach bound. |
| 23 | gemini | `Has anyone formalized in a proof assistant (Lean, Isabelle, Coq, HOL) the GRH-conditional deterministic Miller-Rabin primality test with an explicit bound like 2 log^2 n (Bach 1990)?` | 10 sources | Model summary said "No". This is wrong: see #49 and #51 (grh-miller). It lists Hurd (HOL, 2003) and AFP `Probabilistic_Prime_Tests` (probabilistic only). |
| 24 | REST + git | `orgs/ChatAndBuild/repos`; clone `ChatAndBuild/conjectures` | 25 repos | Superproject pinned to `senamakel/*` submodules (no ankeny-grh). Its README says finite ranges run "through `native_decide`". |
| 25 | exa | `replace native_decide with kernel-checked certificate Lean 4 decide +kernel large computation` | 10 | computoergosum guide (outside search, Lean checks with `decide +kernel`); GasStationManager/ReplaceNativeDecide; corun1024/4ct; MohammedAlkindi/ProofX commit; invarians wiki. |
| 26 | exa | `conjectures-lean ankeny-grh Bach 21/5 standard axioms kernel certificate` | 10 | conjectures-lean README: row 23 ankeny-grh 🟡, row 24 miller-grh 🟡. No kernel replacement. |
| 27 | exa | `A computational approach to Pocklington certificates in type theory Grégoire Théry Werner` | 5 | Springer and author PDF (opened in #31). |
| 28 | exa | `Lean Zulip ankeny-grh OR conjectures-lean native_decide Bach bound kernel` | 10 | NativeTrust paper (hexagonmath 2611.00373); Zulip archive "About native_decide" (2025). |
| 29 | perplexity | `Has anyone replaced the native_decide computations in a Lean 4 proof of Bach's explicit Ankeny bound ... with kernel-checked certificates using decide +kernel, so the result depends only on propext, Classical.choice and Quot.sound?` | 23 sources | Model summary: "I found no fully kernel-checked version". It points to lls-grh `NonresidueCert` and NativeTrust. It missed grh-miller. |
| 30 | fetch_page | `https://hexagonmath.org/pdf/2611.00373v1` (NativeTrust) | 1 PDF | Corpus of 16 packages (Table 1) does not include conjectures-lean or ankeny-grh. Its random sample came from October 2026 code search, before ankeny-grh existed. |
| 31 | fetch_page | `https://www.lix.polytechnique.fr/~werner/publis/flops06.pdf` | 1 PDF | Technique prior art (quoted below). |
| 32 | fetch_page | `https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html` | 1 | `lucas_primality`; "This test is the basis of the Pratt primality certificate." |
| 33 | fetch_page | `https://www.isa-afp.org/entries/Pratt_Certificate.html` | 1 | Wimmer and Noschinski 2013. In 2024 it added bulk certificate checking. |
| 34 | fetch_page | `https://github.com/corun1024/4ct` | 1 | Four-colour theorem in Lean 4, "Everything here is `decide +kernel`". |
| 35 | fetch_page | `https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/` | 1 | Definitions of `decide +kernel` and `decide +native`. |
| 36 | fetch_page | `https://www.isa-afp.org/entries/Probabilistic_Prime_Tests.html` | 1 | Stüwe and Eberl 2019: probabilistic Miller–Rabin only. |
| 37 | fetch_page | `https://github.com/leanprover-community/riemann-hypothesis/issues/9690` | 1 | Prime-counting and Schoenfeld consequences (HaveMindHive). No Bach or Miller. |
| 38 | exa | `leanprover zulip archive Ankeny Bach subgroup bound GRH consequence Lean formalization November 2026` | 10 | Nothing new. The Lean community blog post of 2026-11-21. |
| 39 | fetch_page | `https://leanprover-community.github.io/archive/stream/113488-general/` | 1 | Archive newest topic is "Feb 28 2026". It does not cover November 2026. |
| 40 | Zulip (live, anonymous) | `https://leanprover.zulipchat.com/#narrow/search/ankeny` | 0 | none |
| 41 | Zulip | `#narrow/search/conjectures-lean` | 0 | none |
| 42 | Zulip | `#narrow/search/Bach.20native_decide` | 0 | none |
| 43 | Zulip | `#narrow/search/Miller.20GRH` | several | #general "Miller–Rabin Primality Test" (2024; new posts 2026-11-20 about a GRH-based Miller tactic). No formal result named. |
| 44 | Zulip | `#narrow/search/deterministic.20Miller` | several | Same thread, 2026-11-20 (Silberman, Bailey). Discussion only. |
| 45 | Zulip | `#narrow/search/Bach.27s.20bound` | several | LMFDB "Number Fields" (2025; class-group certification). Not relevant. |
| 46 | Zulip | `#narrow/search/miller-grh`; `#narrow/search/Pratt.20certificate` | 0; several | Pratt hits: norm_num uses `#eval` as an oracle (2021). |
| 47 | exa | `deterministic Miller primality test proved correct in Lean from the Lean proof of GRH, bases up to 2 log^2 n, no native_decide` | 10 | None directly. Background pages only. |
| 48 | REST + git | `users/HaveMindHive/repos`; clone `HaveMindHive/bach-sharp-stepA` | 13 repos | bach-sharp-stepA (2026-11-28 00:50 UTC): sharp constant for `q ≥ 1.6699·10^13` with GRH as a hypothesis; uses `native_decide` (`chunk_ok_A0`). It notes that closing `2^17 ≤ m < M0` "needs a smooth-kernel block checker and per-modulus generation certificates". |
| 49 | REST | `search/repositories?q=ankeny+in:name,description,readme`; `q=bach+grh+lean+in:name,description`; `q=miller+grh+lean+in:name,description`; `q=conjectures-lean+in:readme` | 167 / 3 / 4 / 5745 | **amrehan/grh-miller** (contradicting hit); juaansanchiis/verified-next-prime; hhh2210/rh-grh-consequences; mizar/PseudoPrimeLean; HaveMindHive/bach-sharp-stepA. The last query is noise. |
| 50 | REST | `search/issues?q=BachSubgroupBound`; `q=ankeny-grh`; `q=native_decide+Bach` | 6 / 18 / 22 | All BachSubgroupBound hits are senamakel PRs. `ankeny-grh` hits include RiskAverseTech/assuming-rh PR #9, 1337isnot1337/solved-conjectures #80, rjwalters/lean-genius #3815. None replaces the chunks. |
| 51 | git | shallow clones of `amrehan/grh-miller`, `juaansanchiis/verified-next-prime`, `hhh2210/rh-grh-consequences`, `mizar/PseudoPrimeLean`, `RiskAverseTech/assuming-rh`; `grep -rl native_decide` / `'decide +kernel'` | 5 repos | grh-miller: 0 `native_decide` in proofs (1 file mentions it in text), `decide +kernel` in `Bach/SmallData.lean`. verified-next-prime: declares 3 analytic axioms plus 2 bridge axioms (not standard). hhh2210: reduction to unproved contour estimates. mizar: GRH kept as a hypothesis (own definition), 1746 files with `decide +kernel`. assuming-rh: rebuilt grh-miller, three standard axioms; `SmallGenerators.lean` covers prime moduli only. |
| 52 | fetch_page | `https://github.com/1337isnot1337/solved-conjectures/issues/80`; `https://github.com/rjwalters/lean-genius/pull/3815` | 2 | Not relevant: no Lean in scope / an axiom-laden project. |

## Relevant hits in detail

Each quote below is text I read in the file or page myself, unless it is marked as a model summary.

### A. conjectures-lean at `f34a548` (2026-11-27 15:32:04 UTC): chunks still `native_decide`

`conjectures/ankeny-grh/Ankeny/Compute/Chunk0.lean` (Chunk1 to Chunk7 are the same apart from the index):

```
theorem chunk_ok_0 : Checker.checkRange 21 5 (0 * 16384) 16384 = true := by
  native_decide
```

`conjectures/ankeny-grh/Ankeny/Compute.lean`: "only the eight chunk evaluations `chunk_ok_0 … chunk_ok_7` use
`native_decide`." and "Kernel `decide` is far out of reach (about `10^10` array steps)."

`conjectures/ankeny-grh/README.md` table: "`bach_unconditional` | `Ankeny.BachSubgroupBound (21 / 5)` | standard three
+ 8 `native_decide`". The unconditional file imports `Main` from leanprover-community/riemann-hypothesis
(`LFunction_ne_zero_of_half_lt_re`), not grh-lean.

`conjectures/miller-grh/README.md`: "### GRH theorems (standard three + 8 `native_decide`)".

`conjectures/bach-corollaries-grh/README.md`: "This project has no `native_decide` of its own. The GRH and
unconditional theorems inherit the 15 `LLS.chunk2_ok_*._native.native_decide.ax_1_1` axioms of `LLS.bach2_of_GRH`".

The definition we prove (`Ankeny/Statement.lean`): "Every proper subgroup of `(ZMod q)ˣ` omits a unit whose least
residue is `≤ c log² q`."

### B. amrehan/grh-miller (head `e3e573a`, 2026-11-22): contradicts the Miller claims

`README.md`: "Every theorem depends only on the standard Lean axioms (`[propext, Classical.choice, Quot.sound]`)—no
`sorry`, no `native_decide`, and no extra axioms."

`README.md`: "**A verified executable test:** `GRHMiller.millerPrime : ℕ → Bool`, proved to satisfy
`millerPrime n = true ↔ n.Prime` for all $n$. It checks at most `bachCutoff n` ≥ $2 (\log n)^2$ bases (4,050 at 64 bits)."

`STATEMENTS.md`:

```
theorem Bach.bach_char (hGRH : DirichletLZerosOnLine) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {x : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) : x < 2 * Real.log m ^ 2

theorem Bach.exists_miller_witness_lt (hGRH : DirichletLZerosOnLine) {n : ℕ} (hodd : Odd n)
    (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) < 2 * Real.log n ^ 2 ∧ IsMillerWitness n a

theorem exists_small_not_mem (hGRH : DirichletLZerosOnLine) (q : ℕ) [NeZero q]
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 270 * (Real.log q + 1) ^ 2 ∧
      ∃ u : (ZMod q)ˣ, (u : ZMod q) = n ∧ u ∉ H

def bachCutoff (n : ℕ) : ℕ := 2 * ((7 * (Nat.log 2 n + 1)) / 10 + 1) ^ 2
theorem millerPrime_iff (hGRH : DirichletLZerosOnLine) (n : ℕ) : millerPrime n = true ↔ n.Prime
```

`STATEMENTS.md`: "`Bach.Small.exists_small_ne_one_small` (in `SmallData.lean`) handles $3 \le m < 49152$ with a
computation checked by `decide +kernel`, using a checker proved sound in `Small.lean`."
`GRHMiller/Bach/SmallData.lean`: `theorem chunk0 : checkRange 3 2048 = true := by decide +kernel` (24 such chunks).
`NOTES.md`: "The witness $w$ is either a divisor $w \ge 2$ of $m$ (so $\chi(w) = 0$) or a primitive root. A primitive
root is certified by $w^{m-1} \equiv 1$ and $w^{(m-1)/d} \not\equiv 1$ for every divisor of $m - 1$ found by scanning
divisor pairs up to $\sqrt{m-1}$."

`Unconditional/Unconditional.lean`: `theorem dirichletLZerosOnLine : GRHMiller.DirichletLZerosOnLine := LFunction_eq_zero_re`,
then `bach`, `exists_miller_witness_lt`, `millerPrime_iff` without hypothesis. I did not build this file.

Independent rebuild, `RiskAverseTech/assuming-rh` `lean/README.md`: "Each repository was built from source at the
commit shown ... every theorem listed reports exactly Lean's three standard axioms, `propext`, `Classical.choice` and
`Quot.sound`." It lists grh-miller commit `e3e573a104d39b2f211a68dd5f1b64829942fa6b` and `Bach.bach_char`,
`Bach.exists_miller_witness_lt`, `Bach.prime_iff_no_miller_witness_lt`, `GRHMiller.millerPrime_iff`.

### C. RiskAverseTech/assuming-rh `lean/SmallGenerators.lean` (commit `839d1d1`, 2026-11-25)

```
theorem exists_small_not_mem_subgroup (hGRH : DirichletLZerosOnLine) (p : ℕ) [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 2 * Real.log p ^ 2 ∧
      ∃ u : (ZMod p)ˣ, (u : ZMod p) = n ∧ u ∉ H
```

README: "They are stated for a prime modulus only." So the unit form with constant 2 exists for primes, with GRH as a
hypothesis. Composite moduli are not covered.

### D. lls-grh (standalone `senamakel/lls-grh`, `main` = `649ccd8`)

README: "Bach's bound, `Ankeny.BachSubgroupBound 2`: for every modulus `q`, every proper subgroup of `(ℤ/q)ˣ` omits a
unit `≤ 2 log² q`." and "Bach's constant `2` uses fifteen `native_decide` chunks over `3 ≤ q < 2^2500` with a
proved-sound checker."

README: "Corollary 1.2 uses the standard three axioms only: its finite range `5 ≤ q < 2^12` is a list of
Euler-criterion certificates checked by `decide +kernel`."
`LLS/NonresidueCert.lean`: "The list is checked by `decide +kernel`; generated by `scripts/emit_small.py`."
This is the same pattern as ours (untrusted generator, kernel check), for a different statement.

### E. bach-sharp-grh branch `bach-sharp-gap` (paused 2026-11-26), same author

`STATUS.md`: "`genCert q x` is the Frattini certificate. It does a trial-division factorisation, then for each prime
ℓ | φ(Q_j) it finds echelon words and verifies them." and, under Dead ends: "Certificate data emitted from C would
be about 10^8 numbers, too large for Lean source. The checker searches for its certificates itself instead."
`STATUS.md` also says: "Nothing new on the proof side. `SharpGap` is still open".
`docs/GAP.md`: "build by elimination over `𝔽_ℓ` words `h_i = ∏ s^{e_s}` (exponents `< ℓ`) in echelon form ... Only
this check is trusted: the verifier recomputes each `h_i mod q` from its word and the `ψ_k(h_i)`."
This is close to our generator and exponent-word certificates. It targets another range (`2^17 ≤ q < 5·2^49`) and
another constant, it has no soundness proof, and it plans compiled evaluation.

### F. HaveMindHive/bach-sharp-stepA (2026-11-28 00:50 UTC)

README: "`#print axioms BachSharp.StepA.sharp_from_M0_of_GRH`: `propext`, `Classical.choice`, `Quot.sound`, and the
`native_decide` axioms of `chunk_ok_A0` (new) and upstream's `chunk_ok_L0`, `chunk_ok_L1` ... A kernel-only `decide`
of one block did not finish in 17 minutes." Not a contradiction.

### G. NativeTrust (Tomar, hexagonmath 2611.00373v1, October 2026)

Abstract: "NativeTrust re-proves the recorded facts in Lean's kernel, with only the standard axioms and without editing
the projects that contain them." Section 3.2: "We provide Pratt certificates [28], checked through Mathlib's Lucas
primality theorem and a structurally recursive modular exponentiation". Table 1 lists 16 packages (TrainVerify,
cvc5/logos, formal-conjectures, ..., aks, sorting-network, aeneas). conjectures-lean and ankeny-grh are not among them.
Related work: "Primality certificates checked in a proof assistant go back to Caprotti and Oostdijk [8] and Grégoire,
Théry and Werner [21]; Isabelle's Archive of Formal Proofs has Pratt certificates [16], and Mathlib's norm num decides
the primality of small numbers."

### H. Technique sources (opened)

* Grégoire, Théry, Werner, "A computational approach to Pocklington certificates in type theory", FLOPS 2006, LNCS
  3945, 97-113, https://www.lix.polytechnique.fr/~werner/publis/flops06.pdf (doi 10.1007/11737414_8):
  "Caprotti and Oostdijk rightly concluded that this was a typical case for the skeptical approach: the certificate is
  constructed by some outside software and only its verification is done inside the proof system." and "The software
  building the certificate thus plays the role of an oracle whose prediction is however carefully verified. We built
  this software as a C program based on the ECM library [1] and the GMP library [2]."
* Wimmer, Noschinski, "Pratt's Primality Certificates", Archive of Formal Proofs, 2013,
  https://www.isa-afp.org/entries/Pratt_Certificate.html: "This work formalizes soundness and completeness of Pratt's
  proof system as well as an upper bound for the size of the certificate." (History, 2024: "Added a command for reading
  and verifying certificates in bulk.")
* Mathlib `Mathlib.NumberTheory.LucasPrimality`,
  https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html: "This test is the
  basis of the Pratt primality certificate." Theorem `lucas_primality`.
* Lean reference, Tactic Reference, `decide`,
  https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/: "decide +kernel uses kernel for reduction
  instead of the elaborator." and "decide +native uses the native code compiler (#eval) to evaluate the Decidable
  instance, admitting the result via an axiom. ... it depends on the correctness of the Lean compiler and all
  definitions with an @[implemented_by] attribute."
* corun1024/4ct, https://github.com/corun1024/4ct: "Lean's kernel has no such VM. The fast alternative, native_decide,
  means trusting the compiler, which was ruled out. Everything here is decide +kernel."
* NativeTrust, https://hexagonmath.org/pdf/2611.00373v1 (section G).
* Stüwe, Eberl, "Probabilistic Primality Testing", AFP 2019,
  https://www.isa-afp.org/entries/Probabilistic_Prime_Tests.html: "This entry defines these three tests and proves their
  correctness." (Probabilistic Miller–Rabin, not the GRH form.)

### I. Model summaries (not sources)

* Perplexity (#29), model summary: "As of that repo's latest README (Nov 24, 2026), I found no fully kernel-checked
  version." It missed grh-miller.
* Gemini (#23), model summary: "No. As of November 2026, no formalization of the GRH-conditional deterministic
  Miller–Rabin primality test with Eric Bach's explicit 2(ln n)^2 bound (1990) exists". This is false (section B).

### J. Other hits checked and set aside

* mizar/PseudoPrimeLean (`29e97e6`, 2026-11-24): `prime_millerRabin_log_nine_criterion (hGRH : GeneralizedRiemannHypothesis)`,
  prime bases `p ≤ 2 (log₉ n)²`. GRH is its own hypothesis and is not discharged.
* juaansanchiis/verified-next-prime (2026-11-22): `bach_least_nonresidue_large` is an axiom, and so are
  `axiom rh_alpoege` and `axiom grh_alpoege`. Not standard axioms.
* hhh2210/rh-grh-consequences (2026-11-23): Miller cutoff "Dirichlet GRH together with conductor-uniform zero and
  contour estimates implies ...". It is conditional on estimates that are not proved.

## Suggested wording

Do not claim these: the first standard-axiom or hypothesis-free Bach bound, Miller-witness bound or deterministic
Miller test. amrehan/grh-miller already has them with Bach's constant 2.

Suggested text:

> ankeny-grh (senamakel/conjectures-lean) proves Bach's subgroup bound in unit form, `Ankeny.BachSubgroupBound (21/5)`:
> every proper subgroup of `(ℤ/q)ˣ` omits a unit whose least residue is at most `(21/5) log² q`. It proves this from
> GRH, but its finite range `q < 2^17` rests on eight `native_decide` evaluations, so the result also trusts the Lean
> compiler. We replace those eight evaluations. An untrusted C program emits, for each modulus, a short list of small
> generators with a prime-power chain of exponent words, plus a table of Lucas (Pratt-style) primality certificates. A
> checker written in Lean is run by the kernel (`decide +kernel`, 4,096 range theorems and 32 table theorems), and we
> prove the checker sound. With GRH from grh-lean, the same constant 21/5 now holds for every modulus with only
> `propext`, `Classical.choice` and `Quot.sound`. As far as we found, this is the first such unit-form bound for all
> moduli with a constant at or below 21/5 and no extra trusted computation. lls-grh has Bach's constant 2, but it
> needs 15 `native_decide` axioms. amrehan/grh-miller has the unit form with standard axioms, but only with the
> constant `270 (log q + 1)²`. Its constant-2 theorem is the character form, where the small element need not be a
> unit.
>
> Prior work. The method is the "skeptical" two-level certificate approach: an outside program searches and the
> proof assistant checks by reflection (Caprotti and Oostdijk; Grégoire, Théry and Werner, FLOPS 2006). It uses
> Pratt/Lucas certificates (Pratt 1975; Wimmer and Noschinski, AFP 2013; Mathlib `lucas_primality`) and Lean's
> kernel evaluation in place of `native_decide` (`decide +kernel`; compare the Lean 4 four-colour proof and NativeTrust).
> In this family of projects, lls-grh checks generated nonresidue certificates with `decide +kernel`, and grh-miller
> checks primitive-root certificates for `m < 49152` in the kernel. The per-modulus Frattini/echelon generation
> certificate follows the design sketched, but not proved or run, in conjectures-lean's paused `bach-sharp-gap`
> branch. Bach's constant 2 for Miller witnesses and a proved-correct deterministic Miller test with standard axioms
> are due to amrehan/grh-miller (2026-11-22). Our Miller corollaries (witness `≤ (21/5) log² n`,
> `3(⌊log₂ n⌋+1)²` bases) are weaker and are given only as consequences of the 21/5 unit-form bound.

If the Miller corollaries are kept, describe them as "a second, independent route" and not as new.

## Could not be reached or not done

* GitHub code search (`gh search code`): `gh` is not logged in. Unauthenticated REST code search needs a login.
  grep.app returned a bot check (HTTP 429). Repository and issue search (REST) and git clones were used instead.
* `gh search issues` for `repo:senamakel/conjectures-lean native_decide`: hit the unauthenticated rate limit. The
  full issue list (#11) covers it.
* The public Zulip archive (leanprover-community.github.io/archive) stops at 2026-02-28. Live Zulip search works
  without login only on web-public channels. Private or login-only channels were not searched.
* Standalone `senamakel/ankeny-grh`, `senamakel/miller-grh`, `senamakel/shoup-grh`: not public (git asks for
  credentials). Their history is inside conjectures-lean (import commits of 2026-11-26).
* I did not build grh-miller or its `Unconditional/` file. Its axiom claim rests on its README and on the
  independent rebuild by RiskAverseTech/assuming-rh (conditional library only).

## Second check (2026-11-27, about 20:30 CST)

The hits that change the claims were re-checked that change the claims, from fresh read-only clones (nothing built or run):
- `amrehan/grh-miller` at `e3e573a` (2026-11-22 23:00 -0500): README lists Bach's Theorem 2 with constant 2, Miller
  witnesses `a < 2 (log n)²`, `millerPrime` proved correct, the unit form with `270 (log q + 1)²`, "Every theorem depends
  only on the standard Lean axioms ... no `native_decide`". Read in the source: `GRHMiller/Bach/Theorem.lean:33`
  `bach_char (hGRH : DirichletLZerosOnLine) ... (hχ : χ ≠ 1) ... (h : ∀ n, 0 < n → n < x → χ n = 1) : x < 2 * Real.log m ^ 2`;
  `GRHMiller/Bach/Miller.lean:26` `exists_miller_witness_lt (hGRH ...) ... : ∃ a, 0 < a ∧ a < n ∧ a < 2 * Real.log n ^ 2 ∧ IsMillerWitness n a`;
  `GRHMiller/MillerTest.lean:159` `millerPrime_iff (hGRH ...) (n : ℕ) : millerPrime n = true ↔ n.Prime`, with
  `bachCutoff n = 2 * ((7 * (Nat.log 2 n + 1)) / 10 + 1) ^ 2`. No `native_decide` in any proof; `decide +kernel` in
  `GRHMiller/Bach/SmallData.lean`. The GRH-free versions are in `Unconditional/`, built inside Alpöge's archive from the
  community cache (README, "Trust model"). Not built here. Note: `bach_char` (character form, non-units allowed) implies
  package A's weak subgroup predicate `Miller.BachSubgroupBound 2`; so our `bachSubgroupBound_sharp` (weak form, 21/5) is
  weaker than what grh-miller's theorem gives. Only the unit and coprime forms at 21/5 are not found elsewhere.
- conjectures-lean branch `bach-sharp-gap` at `865ded2` (2026-11-26 23:04 UTC): `docs/GAP.md` §2 "Generation certificate
  per failing modulus (`BachSharpGapCheck.genCert q x`)", Frattini rank test with echelon words; `STATUS.md` lists the
  echelon lemma as OPEN. Confirmed as described in section E.
- `RiskAverseTech/assuming-rh` at `b366e291d15ddd71071b1d88df60ef682b9c3b8a` (2026-11-25): `lean/SmallGenerators.lean`
  `exists_small_not_mem_subgroup (hGRH : DirichletLZerosOnLine) (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) (hH : H ≠ ⊤) :
  ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 2 * Real.log p ^ 2 ∧ ∃ u : (ZMod p)ˣ, (u : ZMod p) = n ∧ u ∉ H` (prime moduli, unit form,
  constant 2, GRH as a hypothesis), deduced from grh-miller's `bach_char`. Confirmed (read, not built).
