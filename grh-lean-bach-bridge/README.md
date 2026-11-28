# grh-lean-bach-bridge: an Ankeny-type subgroup bound with constant 21/5, Miller witnesses and a Miller-type primality test, from a Lean proof of GRH, with standard axioms only

This folder of [`sulmone/ai-research-gpl`](https://github.com/sulmone/ai-research-gpl) is a
Lean 4 bridge. With GRH from grh-lean, it proves three analytic inputs of
[grh-lean-consequences](https://github.com/sulmone/ai-research/tree/main/grh-lean-consequences)
("package A"): the subgroup bound at C = 21/5, its Miller-witness consequence, and the
all-character smoothed estimate (`CharSum.SmoothedPsiBound (32 + 100 / Real.log 2)`). It does
not discharge package A's other stated hypotheses: Bach's 1997 Lemma 2.1
(`PrimRoot.BachLemma21`) and the two logarithmic-derivative steps of the skeleton route stay in
package A's theorem-by-theorem table, and package A's own subgroup Miller declaration still takes
C = 2. The bridge's headline theorems below have no remaining analytic hypothesis, and all results
use only `propext`, `Classical.choice` and `Quot.sound`. The headline constant is **21/5**, the
constant of senamakel's ankeny-grh:
- the subgroup bound `MillerGrh.BachSubgroupBound (21/5)` (unit form) for every positive
  modulus `q`;
- Miller witnesses `0 < a < n`, `a ≤ (21/5) (log n)²`, for every odd composite `n`;
- an executable deterministic Miller-type test that tries at most `3 (⌊log₂ n⌋ + 1)²` bases,
  proved correct for every odd `n > 1`;
- package A's primitive-root theorem and an executable primitive-root construction, proved
  correct.

These checks ran against a local copy of package A, whose files are pinned by SHA-256; the
public pin of package A is set at release, when the scripted release gate rebuilds everything
from the published sources (see "Status").

GRH comes from grh-lean (github.com/lsernau/grh-lean, a rewriting of Levent Alpöge's proof).
The subgroup bound for moduli `q ≥ 2^17` comes from senamakel's ankeny-grh (its analytic branch,
backported here to Lean v4.35.0). For `q < 2^17`, ankeny-grh uses eight `native_decide` calls,
which trust compiled code. This bridge replaces them by **certificates checked by the Lean
kernel** (`code/J2Cert/`): an untrusted generator writes the data, a checker evaluated by the
kernel (`decide +kernel`) accepts it, and a proof shows what acceptance means. The executable
Miller test and its correctness argument come from senamakel's miller-grh. Rudich–Rousseau's
factoring bound comes from their Lean proof. The smoothed character-sum bound comes from the
DirichletSmoothing library of the unnamed independent AI reviewer of package A (Apache-2.0,
vendored).

The earlier theorems with constant **1100** stay. They need no certificates: below `2^17` they
use the trivial bound `q ≤ 1100 log² q`, so they check without the certificate data.

**What is not new.** No new mathematics is claimed. The constant 21/5 and its proof for
`q ≥ 2^17` are senamakel's; ankeny-grh already proves the same bound from GRH, with eight
`native_decide` axioms. What this bridge adds is the same constant with the standard axioms
only, through kernel-checked certificates for `q < 2^17`. Checking computations by certificates
in the kernel is a known technique. The Miller results here are not the best ones in Lean:
amrehan/grh-miller already proves Bach's constant 2 for Miller witnesses and a deterministic
Miller test proved correct, with the standard axioms, from GRH. senamakel's lls-grh has the
constant 2 in unit form, with fifteen `native_decide` axioms. See "Prior work, and what is new".

> Author: Diana Sulmone. Produced by AI systems under her direction and coordinated by her
> self-hosted home AI system. Reviewed by an AI committee (GPT-6.2 Astra, Gemini 4 Carbon,
> Claude Fable 5.2): round 1 on the constant-1100 version ([DEFENSE-R1.md](DEFENSE-R1.md)); round 2
> on this revision ([DEFENSE-R2.md](DEFENSE-R2.md)), where in round 2.2 all three answered "ready
> after revisions". The release gate is separate (see "Status"). No human referee. See
> [AUTHORS.md](AUTHORS.md).

- **Get it:** `git clone https://github.com/sulmone/ai-research-gpl`, then work in
  `ai-research-gpl/grh-lean-bach-bridge/`.
- **Code:** [code/](code/) is the Lake project (Lean v4.35.0, Mathlib 56a00585). Our own files
  are the six files in `code/GrhBachBridge/` and everything in `code/J2Cert/` (checker,
  soundness proof and generated data). The rest of `code/` is vendored. The generator of the data is in
  [certgen/](certgen/).
- **Checks:** [CHECKS.md](CHECKS.md) gives the commands and results: the sandboxed build, the
  axioms of every theorem, the kernel replay, the token scan and the negative tests.
- **Changes to upstream files:** [BACKPORT.md](BACKPORT.md), with the full diff.
- **License:** GNU GPL version 3 for the work as a whole ([LICENSE](LICENSE)). The details by
  file are in "License" below and in [NOTICE](NOTICE). Package A stays Apache-2.0; it is a
  dependency, not a copy.

## Status

- **Review.** An AI committee reviewed round 1 (the constant-1100 version; answers in
  [DEFENSE-R1.md](DEFENSE-R1.md)) and round 2 (this version: the certificates, the 21/5
  theorems, the smoothed route, the novelty statement and the scripts; answers in
  [DEFENSE-R2.md](DEFENSE-R2.md)). In round 2.1, Carbon and Fable answered "ready after
  revisions" and Astra answered "not ready". In round 2.2, all three reviewers answered "ready
  after revisions". DEFENSE-R2.md records each objection and its change; one docstring fix is
  deferred and one item is left to the author. No human referee.
- **Package A's pin.** `code/lakefile.toml` and `code/lake-manifest.json` require package A from
  `github.com/sulmone/ai-research` (`subDir = "grh-lean-consequences/code"`) at a full commit
  hash. In the working copy before release they hold the placeholder `PACKAGE_A_COMMIT`;
  `scripts/pin-package-a.sh COMMIT` sets the commit at release, right after package A is
  published. `scripts/release-gate.sh` refuses the placeholder. On the pinned copy it does
  everything else on a fresh copy of this folder (no `.lake`):
  - fetches with plain git and verifies every pin;
  - checks package A against [docs/package-a.SHA256SUMS](docs/package-a.SHA256SUMS);
  - builds everything from source, grh-lean included (it refuses a prebuilt grh-lean or Mathlib
    from the environment);
  - runs the axiom check (by `#print axioms` and again from the Lean environment), the kernel
    replay of this folder's modules and of package A and Rudich–Rousseau, a second kernel
    (lean4lean) on the certificate data, the negative tests (including a changed package A
    file), the scan of this folder, the backport diff, and the regeneration of the certificate
    data from `certgen/`. grh-lean, compiled from source there, is not replayed or scanned by
    the gate (see "Trust chain").

  The author's push script (not part of this repository) pins package A to the commit it has
  just pushed and runs this gate before it commits or pushes this repository; a failed gate
  stops it. The final from-source rehearsal of this gate (rehearsal 8, 28 November 2026, offline,
  frozen scripts, one kernel checker at a time) printed `RELEASE GATE PASSED` at 05:32, with a
  peak memory of 52.6 GB. A second machine, with no network, then compiled package A,
  Rudich–Rousseau and all 270 bridge modules from the same source tree (Mathlib and grh-lean from
  prebuilt caches); stock `leanchecker` accepted all 270 bridge modules, and `#print axioms` gave
  the same 120 records, byte for byte.
- **What CHECKS.md records.** The final from-source run of the gate, offline, on a copy pinned to
  a local git commit of package A (section 12a lists the earlier runs).

## What is proved

`GrhBachBridge.cSharp : ℝ := 21 / 5`. "No remaining analytic hypothesis" means that GRH and the
subgroup bound are proved. The arithmetic conditions of each statement (`p` prime, `n` odd,
`1 < n`) remain.

```lean
-- 1. An executable Miller-type primality test (Statement.lean / Sharp.lean).
def GrhBachBridge.millerTestWith (B : ℕ → ℕ) (n : ℕ) : Bool :=
  (List.range' 1 (min (n - 1) (B n))).all (MillerGrh.sppBool n)
def GrhBachBridge.millerBound215 (n : ℕ) : ℕ := 3 * MillerGrh.millerBound n  -- 3 (⌊log₂ n⌋ + 1)²
def GrhBachBridge.millerTest215 (n : ℕ) : Bool := millerTestWith millerBound215 n
theorem GrhBachBridge.millerTest215_iff_prime :
    ∀ n : ℕ, Odd n → 1 < n → (millerTest215 n = true ↔ n.Prime)

-- 2. Miller witnesses below n (miller-grh's notion) and in package A's form.
theorem GrhBachBridge.miller_witness_lt_sharp (n : ℕ) (hn : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) ≤ cSharp * Real.log n ^ 2 ∧
      ¬ MillerGrh.IsStrongProbablePrime n a
theorem GrhBachBridge.miller_witness_sharp (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ cSharp * Real.log n ^ 2 ∧ Miller.IsMillerWitness n (a : ZMod n)

-- 3. The subgroup bound: unit form (two spellings), package A's weak form, coprime form.
theorem GrhBachBridge.ankenyBach_sharp : Ankeny.BachSubgroupBound cSharp
theorem GrhBachBridge.millerGrh_bachSubgroupBound_sharp : MillerGrh.BachSubgroupBound cSharp
theorem GrhBachBridge.bachSubgroupBound_sharp : Miller.BachSubgroupBound cSharp
theorem GrhBachBridge.bachSubgroupBoundCoprime_sharp : Miller.BachSubgroupBoundCoprime cSharp

-- 4. Primitive roots: the executable construction, and package A's final statement.
def GrhBachBridge.primRoot215 (p : ℕ) : ℕ :=
  PrimRoot.primRoot Nat.minFac p (millerBound215 p + 1)
theorem GrhBachBridge.primRoot215_orderOf (p : ℕ) [Fact p.Prime] :
    orderOf ((primRoot215 p : ℕ) : ZMod p) = p - 1
theorem GrhBachBridge.primRoot_final_subgroup_sharp :
    (∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (subgroupScanBound cSharp p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k))

-- 5. The interface to the certificates (J2Cert/Data/All.lean, J2Cert/Final.lean).
theorem J2.closure_top_range (q : ℕ) (h1 : 3 ≤ q) (h2 : q < 131072) :
    haveI : NeZero q := ⟨by omega⟩
    Subgroup.closure (J2.smallUnits q (J2.yOf 21 5 q)) = ⊤
theorem GrhBachBridge.bach_sharp_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    Ankeny.BachSubgroupBound cSharp
```

`J2.smallUnits q y` is the set of units `u` of `ZMod q` whose least residue `(u : ZMod q).val` is
at most `y`. `J2.yOf 21 5 q = ⌊21 · ⌊log₂ q⌋² · 6931471803² / (5 · 10²⁰)⌋`, ankeny-grh's
`yOf`, which is at most `(21/5) log² q` (`J2.yOf_le`).

In words:

1. **The primality test.** `millerTest215 n` runs the strong-probable-prime test
   (`MillerGrh.sppBool`, modular exponentiation) for every base
   `1 ≤ a ≤ min(n − 1, 3 (⌊log₂ n⌋ + 1)²)`. For every odd `n > 1` it returns `true` exactly when
   `n` is prime. Outside that domain the theorem says nothing; for example, the test returns
   `true` on 0 and 1. The test, `sppBool_iff`, `prime_iff_of_bach` and the bound
   `3 (⌊log₂ n⌋ + 1)²` (`millerBoundGRH`) come from miller-grh; its own test with this bound
   rests on the eight `native_decide` axioms. The bridge makes the base bound a parameter
   (`millerTestWith_iff_prime`) and supplies the subgroup bound with constant 21/5.
2. **Miller witnesses.** `miller_witness_lt_sharp` gives a witness `a` with `0 < a < n`. The
   older `miller_witness_sharp` (package A's form, `IsMillerWitness`) does not exclude `a ≥ n`.
   When `n ≤ (21/5) (log n)²`, that is `n ≤ 81`, the choice `a = n` (which is `0` in `ZMod n`)
   satisfies it. So read `miller_witness_lt_sharp` as the witness statement.
3. **Subgroup bounds.** The unit form (ankeny-grh's and miller-grh's `BachSubgroupBound`): for
   every `q ≥ 1`, every proper subgroup `H` of `(ℤ/q)ˣ` misses a unit whose least residue is at
   most `(21/5) (log q)²`. The weak and coprime forms are package A's; see "The two subgroup
   predicates".
4. **Primitive roots.** Two expressions are involved:
   - `primRoot215 p` is an executable definition. It runs package A's `primRoot` with oracle
     `Nat.minFac` and scan bound `3 (⌊log₂ p⌋ + 1)² + 1`. The scan tries candidates
     `2 ≤ a < B`, hence the `+ 1`. `primRoot215_orderOf` proves that the output has order
     `p − 1` mod `p`, for every prime `p`. For `p = 2` this holds trivially (`1 = p − 1`).
   - `primRoot_final_subgroup_sharp` is package A's final statement at `C = 21/5`. Its scan bound
     `subgroupScanBound C p = ⌊C (log p)²⌋₊ + 1` is `noncomputable` (it uses real logarithms),
     so that expression does not compile to code. Its second and third conjuncts are about the
     factorization of `p − 1`. They bound the number of distinct prime factors and the length
     of the oracle-call list by `log₂(p − 1)`. They do not bound the work inside `primRoot`.
     By the definition of `primRoot`, each witness scan tries fewer than `B` candidates, but
     that is not a conjunct.

   The last conjunct is package A's oracle-call accounting with Rudich–Rousseau's machine. The
   machine has finite stack alphabets and computes `Nat.minFac`. For each `k ≥ 1`, the sum of
   its time bounds over the oracle queries of factoring `N` (`oracleCalls`) is at most
   `log₂ N · C_k · 2^(size N / k)`. Accounting convention (package A): the recursion
   `factorFuel` mentions `spf N` twice per step, while `oracleCalls` charges one query per step,
   which assumes an implementation that reuses the answer. This conjunct does not involve `p`
   or `primRoot`. It is not a running-time bound for `primRoot` on a Turing machine.
5. **The interface.** `J2.closure_top_range` is what the certificates prove: for
   `3 ≤ q < 2^17`, the units of least residue `≤ yOf 21 5 q` generate `(ℤ/q)ˣ`. This is the
   proposition that ankeny-grh's eight computations establish through its soundness lemma
   (`closure_eq_top_of_checkGen`). `J2.bach_of_closure` (adapted from ankeny-grh) turns it into
   the subgroup bound for those `q`; `bach_sharp_of_GRH` joins it with the analytic branch for
   `q ≥ 2^17`. `J2.closure_top_range` and `bach_small_sharp` use no GRH at all.

The primitive-root algorithm, its correctness proof from a subgroup bound and the cost theorem
are package A's. This bridge discharges their analytic premise with constant 21/5, and adds the
executable instance `primRoot215`.

**Statements in a small context.** `GrhBachBridge/Statement.lean` states each headline theorem
as a `Prop` (`MillerTestCorrectSharp`, `MillerWitnessLtSharp`, `MillerWitnessSharp`,
`PrimRootExecCorrectSharp`, `PrimRootFinalSharp`, `SubgroupBoundUnitSharp`, `SubgroupBoundSharp`,
with the literal `21 / 5`), and `Sharp.lean` proves each one (`statement_*Sharp`).

There is also the version with GRH as the only hypothesis: `bach_sharp_of_GRH` (unit form),
`bachFromGRH_sharp` (package A's form).

### The constant-1100 theorems (kept)

The earlier theorems with `GrhBachBridge.cBridge : ℝ := 1100` stay, with the same statements:
`millerTest1100`, `millerTest_iff_prime`, `miller_witness_lt`, `miller_witness`,
`millerGrh_bachSubgroupBound`, `bachSubgroupBound`, `bachSubgroupBoundCoprime`, `primRoot1100`,
`primRoot1100_orderOf`, `primRoot_final_subgroup`, and the GRH-hypothesis versions
`millerTest_iff_prime_of_GRH`, `bachFromGRH_cBridge`, `bach_cBridge_of_GRH`, `primRoot_of_GRH`,
`miller_witness_of_GRH`. They are weaker than the 21/5 theorems. They stay because they need no
certificates: their proof covers `q < 2^17` by `bach_small_trivial` (the least unit outside a
proper subgroup is below `q`, and `q ≤ 1100 (log q)²` for `2 ≤ q < 2^17`; `small_le`, a 16-case
dyadic check by `norm_num`). On `2 ≤ q < 2^17` the ratio `q / (log q)²` stays below 944
(largest at `q = 2^17 − 1`); the dyadic proof needs `C ≥ 1066`, hence 1100.

### Second route: package A's smoothed character-sum bound

Package A also has theorems on a second route. They assume a uniform bound on the triangularly
weighted prime sum `psi1 χ x = Σ_{n ≤ x} Λ(n) χ(n) (x − n)` (`CharSum.SmoothedPsiBound C`). The
vendored **DirichletSmoothing** library, by the unnamed independent AI reviewer of package A,
run under a person's direction (its own library, not a review of this work; Apache-2.0,
`code/DirichletSmoothing/`), proves that bound with `C = 32 + 100/log 2 ≈ 176.3`:
- **Inputs:** ankeny-grh's integer-cutoff estimate `Ankeny.norm_bachSum_le` and erdos-985's
  `Erdos985.Analytic.bach_principal_of_GRH`. Both are in the vendored analytic closure, with no
  `native_decide`.
- **GRH:** from grh-lean.
- **Result:** `DirichletSmoothing.Integration.packageA_strongBound`.

`GrhBachBridge/Smoothed.lean` feeds it into package A's smoothed-route theorems. All of the
following have no remaining analytic hypothesis and the standard axioms only:

| Theorem | Statement (package A's, hypotheses discharged) |
|---|---|
| `smoothedPsiBound`, `smoothedPsiBoundWeak` | `CharSum.SmoothedPsiBound cSmooth`, `CharSum.SmoothedPsiBoundWeak cSmooth`, `cSmooth = 32 + 100/log 2` |
| `deterministic_primRoot_smoothed` | package A's `PrimRoot.deterministic_primRoot`: `∃ C`, for every oracle `spf` that agrees with `Nat.minFac` on `2 ≤ m ≤ p − 1`, `primRoot spf p (bachBound C p)` is a primitive root, with package A's bounds on the number of distinct prime factors of `p − 1` and on the length of the oracle-call list |
| `deterministic_primRoot_smoothed_weak` | package A's `PrimRoot.deterministic_primRoot_weak` |
| `miller_witness_smoothed` | package A's `Miller.miller_witness_of_grh_smoothed` (the conclusion of package A's `GrhBridge.miller_witness_grhLean_smoothed`): `∃ C`, Miller witnesses `a ≤ 16 C² (log n)² + 1` |
| `miller_witness_smoothed_explicit`, `subgroupBound_smoothed` | the same with `C = cSmooth` |
| `primRoot_final_smoothed` | primitive roots with scan bound `bachBound cSmooth p` (oracle `Nat.minFac`) and the Rudich–Rousseau conjunct, which bounds the cost of the listed factoring queries |

The constants of this route are large. The witness bound is about `4.97 · 10⁵ (log n)²`, far
above the subgroup route's `(21/5) (log n)²`, and `bachBound` is `noncomputable`. The point is
that both of package A's routes, subgroup and smoothed, are now free of analytic hypotheses.

**Trivial range of this route.** `16 C² (log n)² + 1 ≥ n` for all `n ≤ 179,581,772` (with
`C = cSmooth`). So up to there `miller_witness_smoothed*` hold with `a = n` (which is `0` in
`ZMod n`), and `bachBound cSmooth p ≥ p`, so the scan of `primRoot` covers every residue. There
is no `0 < a < n` version on this route; the witness statement with `a < n` is
`miller_witness_lt_sharp`.

The definitions this route uses (package A, quoted):

```lean
noncomputable def CharSum.psi1 {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ range (⌊x⌋₊ + 1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * ((x : ℂ) - n)
def CharSum.SmoothedPsiBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → ‖psi1 χ x‖ ≤ C * (x * Real.sqrt x) * Real.log N) ∧
    x ^ 2 / 2 - C * (x * Real.sqrt x) * Real.log N ≤ (psi1 (1 : DirichletCharacter ℂ N) x).re
def CharSum.SmoothedPsiBoundWeak (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖psi1 χ x‖ ≤ C * (x * Real.sqrt x) * (1 + Real.log x) ^ 2 * Real.log N) ∧
    x ^ 2 / 2 - C * (x * Real.sqrt x) * (1 + Real.log x) ^ 2 * Real.log N
      ≤ (psi1 (1 : DirichletCharacter ℂ N) x).re
noncomputable def PrimRoot.bachBound (C : ℝ) (p : ℕ) : ℕ := ⌊16 * C ^ 2 * Real.log p ^ 2 + 1⌋₊ + 1
noncomputable def PrimRoot.bachBoundWeak (C : ℝ) (p : ℕ) : ℕ := ⌊(324 * C * Real.log p) ^ 4 + 1⌋₊ + 1
-- a third subgroup predicate, package A's `Miller.SubgroupBound`, with a general bound function;
-- `Miller.BachSubgroupBound C ↔ SubgroupBound (fun n => C * Real.log n ^ 2)` (by `Iff.rfl`)
def Miller.SubgroupBound (B : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ B n ∧ ∀ u : (ZMod n)ˣ, (u : ZMod n) = a → u ∉ H
```

Two of package A's other theorems are still not discharged:
- the skeleton route, which needs GRH ⇒ a log-derivative bound (Step A);
- the Bach Lemma 2.1 route (`BachLemma21`).

### Where the content is: trivial ranges

- **Constant 21/5.** `n ≤ (21/5) (log n)²` only for `n ≤ 81`. Above that, the bounds have
  content in every range. Below `2^17` the content comes from the certificates.
- **Constant 1100.** For `n ≤ 157,541` we have `n ≤ 1100 (log n)²`. So for those `n` the
  constant-1100 bounds hold for a trivial reason: any unit below `n` will do. Their proof
  covers `q < 2^17 = 131,072` by exactly that argument.
- **The tests.** `millerTest215` tries every base `1 … n − 1` for `n ≤ 193`, and
  `millerTest1100` for `n ≤ 178,201`. There they are brute-force Miller and correct without GRH.

### The primality test: what it costs

`millerTest215` tries at most `3 (⌊log₂ n⌋ + 1)²` bases. In this implementation each base costs
`O((log n)²)` multiplications mod `n` (up to `log₂ n` modular exponentiations). So the running
time is polynomial in `log n`:

| Input size | `millerTest215`, bases at most | `millerTest1100`, bases at most |
|---|---|---|
| 64 bits | 12,288 | 2,252,800 |
| 2048 bits | 12,582,912 | 2,306,867,200 |

For comparison, amrehan/grh-miller's test `millerPrime` (Bach's constant 2, standard axioms,
proved from GRH) checks at most `2 (⌊7 (⌊log₂ n⌋ + 1) / 10⌋ + 1)²` bases: 4,050 at 64 bits,
according to its README, against our limit of 12,288 (a ratio of base limits; both tests can
stop at the first witness). Our test is a second route, not an improvement. Probabilistic Miller–Rabin uses a few
dozen random bases. The test is meant as a correctness statement, not as a tool.

**Sanity checks.** `#guard` checks in `GrhBachBridge/Sharp.lean` and `MillerTest.lean` run at
build time; a false one is a build error. They run the compiled or interpreted code, not the
kernel, so they are sanity checks only. For `millerTest215`, they check that:
- the primes 2,147,483,647 and 1,000,003 are accepted;
- the Carmichael numbers 561 and 41041, the strong pseudoprime 3,215,031,751 and `1093²` are
  rejected;
- the test agrees with `Nat.Prime` on every odd number from 3 to 1999;
- `primRoot215 p` passes the primitive-root test for every prime `p < 2000`;
- `millerBound215 (2^64 − 1) = 12,288` and `millerBound1100 (2^64 − 1) = 2,252,800`.

`MillerTest.lean` has the same kind of checks for `millerTest1100` and `primRoot1100`.

## The range `q < 2^17`: certificates checked by the kernel

ankeny-grh proves `Ankeny.BachSubgroupBound (21/5)` from GRH. Its proof splits at `q = 2^17`:

- `q ≥ 2^17`: an analytic argument (`Ankeny.bach_of_numericOK`, `Ankeny.numericOK_of_ge`), with
  no `native_decide`. This bridge vendors it.
- `q < 2^17`: eight `native_decide` calls (`Ankeny.chunk_ok_0 … chunk_ok_7`), each
  `Checker.checkRange 21 5 (i · 16384) 16384 = true`. For each `q`, the checker runs a
  breadth-first search in `ℤ/q` from 1, multiplying by the first 3, then 8, then all primes
  `g ≤ yOf 21 5 q` with `g < q` and `gcd(g, q) = 1`, and checks that it reaches every unit.
  Each call adds an axiom that trusts the compiled code. Upstream's `Ankeny/Compute.lean`
  notes that a kernel `decide` of this search is "far out of reach (about `10^10` array steps)".

This bridge does not repeat the search in the kernel. It checks a **certificate** instead
(`code/J2Cert/`), which proves `|K| ≥ φ(q)` by counting, where `K` is the subgroup generated by
the small units. For each `3 ≤ q < 2^17` the certificate gives:
- `r` small units `s₁ … s_r` (the generators that upstream's search uses). The checker verifies
  `sᵢ ≤ yOf 21 5 q` and `gcd(sᵢ, q) = 1`.
- The prime factors `p₁ … p_t` of `q`, with multiplicity. With `d₀ = 1` and `dⱼ = dⱼ₋₁ pⱼ`, the
  checker verifies `d_t = q` and that each `pⱼ` is in the prime table.
- For each step `j`, exponents `a₁ … a_r`, so that `h = ∏ sᵢ^aᵢ` lies in `K`. The checker
  computes `h mod dⱼ` and verifies `h ≡ 1 (mod dⱼ₋₁)`, and
  - if `pⱼ` divides `dⱼ₋₁`: `h ≢ 1` and `h^pⱼ ≡ 1 (mod dⱼ)`, so `h` has order `pⱼ` mod `dⱼ`;
  - otherwise: `h ≡ g(pⱼ) (mod pⱼ)`, a primitive root from the table, so `h` has order
    `pⱼ − 1` mod `dⱼ` (Chinese remainder theorem);
  - for `pⱼ = 2` with `dⱼ₋₁` odd, no element is needed (order 1).

**Soundness** (`J2Cert/Sound.lean`, 425 lines, standard axioms). For the reduction maps
`ρ_d : (ℤ/q)ˣ → (ℤ/d)ˣ`, each step gives `|K ∩ ker ρ_{dⱼ₋₁}| ≥ order(ρ_{dⱼ}(h)) · |K ∩ ker ρ_{dⱼ}|`
(`card_step`, `cK_step`). The orders multiply to `φ(q)`, so `|K| ≥ φ(q) = |(ℤ/q)ˣ|` and `K` is
the whole group (`stepsOK_sound`, `qOK_sound`, `checkQs_sound`). The **prime table** holds 12,251
Lucas certificates, one for each prime `p < 2^17`: a primitive root `g(p)` and the
factorization of `p − 1`. The checker verifies `g^(p−1) ≡ 1`, `g^((p−1)/ℓ) ≢ 1` for each prime
factor `ℓ`, and that each `ℓ` is a smaller table entry. Strong induction with Mathlib's
`lucas_primality` and `orderOf_eq_of_pow_and_pow_div_prime` gives "every table entry is prime
and `g(p)` has order `p − 1`" (`tabOK_sound`, `tableOK_of_cert`).

**The data** (`code/J2Cert/Data/`, generated, about 19 MB of Lean source). `Table.lean` holds the
table as two numerals; `Tab000`–`Tab031` check it (4,096 numbers per file); `Q0000`–`Q0127`
check the moduli (1,024 per file, 32 per theorem, 4,096 theorems). Each data theorem has the
form `checkQs PM GT 32 lo (decode n data) = true := by decide +kernel` (or `tabOK …` for the
table): the kernel itself evaluates the checker (`J2Cert/Check.lean`, core Lean only) on the
data. `decide +kernel` adds no axiom. `All.lean` assembles `J2.tableOK` and
`J2.closure_top_range`. The token scan allows `decide +kernel` only under `J2Cert/Data/`.

**The generator is not trusted.** `certgen/gen.c` runs upstream's search and reads the exponent
words off the search tree (about 25 s on 32 cores); `certgen/gen_lean.py` packs the result into
18-bit fields. `certgen/regen.sh` regenerates the data and checks that it is byte-identical to
`code/J2Cert/Data/`; the release gate runs it. What the kernel checks is the mathematical
witness, not the encoding: data whose words, factors or table entries are wrong make the build
fail (the negative tests show seven such changes), while a different but valid encoding (for
example, a word with fewer exponents than generators, which uses the identity for the missing
ones, or unused trailing fields) is accepted, because the soundness proof covers it.

**Cost.** Kernel time is about 16 minutes of CPU for all data modules (about 2 minutes per
upstream chunk, against 21–278 s each for upstream's compiled `native_decide`), at most about
1 GB of memory per data file. CHECKS.md has the measured times.

**Constant 2.** lls-grh's constant 2 rests on fifteen `native_decide` chunks that check
intervals of `q` up to `2^2500` with uniform numerical bounds, not modulus by modulus. The
certificates here are per modulus, so they cannot cover that range. Whether lls-grh's interval
checks can be replayed in the kernel is not known to us.

## Trust chain

[![Trust chain](docs/figures/trust-chain.svg)](docs/figures/trust-chain.svg)

*Green: upstream proofs. Blue: this bridge. Orange: the final theorems. Grey, dashed: the
upstream computation that this bridge does not use, and the untrusted generator of the
certificate data. Source:
[docs/figures/trust-chain.d2](docs/figures/trust-chain.d2) (render with
`d2 trust-chain.d2 trust-chain.svg`).*

| Step | Source | How it enters |
|---|---|---|
| GRH for Dirichlet L-functions | grh-lean `LFunction_ne_zero_of_half_lt_re` (module `Main`), commit 72fead1, `grh-compact` | Lake dependency |
| GRH ⇒ subgroup bound for `q ≥ 2^17`, constant 21/5 | ankeny-grh with erdos-985 (senamakel/conjectures-lean f34a548) | vendored, backported (BACKPORT.md) |
| Subgroup bound for `q < 2^17`, constant 21/5 | this bridge: certificates checked by the kernel (`J2.closure_top_range`, `J2.bach_of_closure`); `yOf_le` and the proof shape adapted from ankeny-grh | `code/J2Cert/`; `code/GrhBachBridge/Sharp.lean` |
| Subgroup bound for `q < 2^17`, constant 1100 (kept) | this bridge, `bach_small_trivial` | `code/GrhBachBridge/Bound.lean` |
| Ankeny's predicate ⇒ package A's predicate | this bridge, `ours_of_ankeny` | `code/GrhBachBridge/Bound.lean` |
| Bound ⇒ primitive root, Miller witness | package A, `PrimRoot.deterministic_primRoot_subgroup`, `PrimRoot.primRoot_orderOf`, `Miller.exists_small_millerWitness` | Lake dependency |
| Factoring oracle cost | Rudich–Rousseau `Factoring.subexponentialRate` (module `Solution`), commit c91cc3f | Lake dependency |
| GRH ⇒ smoothed character-sum bound, `C = 32 + 100/log 2` | DirichletSmoothing (an independent reviewer), from ankeny-grh's `Ankeny.norm_bachSum_le` and erdos-985's `bach_principal_of_GRH` | vendored, unchanged (`code/DirichletSmoothing/`) |
| Smoothed bound ⇒ package A's smoothed-route theorems | package A (`PrimRoot.Analytic`, `Miller.Analytic`); this bridge, `GrhBachBridge/Smoothed.lean` | Lake dependency; `code/GrhBachBridge/Smoothed.lean` |
| Bound ⇒ correct primality test | miller-grh `MillerGrh.prime_iff_of_bach`, `sppBool`, `sppBool_iff` (conjectures-lean f34a548); this bridge, `millerTestWith_iff_prime` | vendored (`code/Miller/`); `code/GrhBachBridge/MillerTest.lean`, `Sharp.lean` |

**One environment.** Everything runs in one Lean environment: Lean v4.35.0, Mathlib 56a00585.
- The top-level module names `Main` and `Statements` come from grh-lean; `Solution` comes from
  Rudich–Rousseau.
- `GrhBachBridge.grh_statements_agree` proves two equivalences, each by `Iff.rfl`. Package A's
  GRH statement equals grh-lean's, and erdos-985's GRH statement equals grh-lean's.
  - Package A's statement is a verbatim copy of grh-lean's `src/Statements.lean`.
  - erdos-985's copy comes from leanprover-community/riemann-hypothesis.
- grh-lean and riemann-hypothesis share the statement text, which comes from Alpöge's proof.
  Their proofs are different code: grh-lean's NOTICE calls itself "a rewriting of Levent
  Alpöge's Lean proof".

**What you must trust.**
- The Lean kernel.
- The headline statements and the definitions they use (quoted in "Definitions" below).
  `GrhBachBridge/Statement.lean` states every headline theorem as a `Prop` in a small context:
  Mathlib, package A's core (9 modules), 6 small vendored statement modules and nothing else.
  Each statement is proved by the corresponding theorem (`statement_*` in `MillerTest.lean`,
  `Smoothed.lean` and `Sharp.lean`). So no instance, notation or coercion from grh-lean,
  Rudich–Rousseau, the analytic files or the certificate data can change what the statements
  mean.
- The proofs need not be read. They rest on 1,212 modules beyond Mathlib and Lean core:
  - 794 from grh-lean;
  - 145 from Rudich–Rousseau;
  - 9 from package A;
  - 86 vendored from erdos-985 and ankeny-grh;
  - 5 vendored from miller-grh;
  - 8 vendored from DirichletSmoothing;
  - 165 of the certificates (`J2Cert`: checker, soundness, step to the bound, 162 data files).

  The kernel checks them, and `#print axioms` shows only the standard three (CHECKS.md); an
  audit computes the same from the Lean environment without elaborating any command
  (`scripts/AxiomsEnv.lean`), and a second kernel, lean4lean, re-checks the 160 certificate
  data modules.
- Not the generator, and not the data: a wrong certificate fails the build.

**grh-lean.** The record in CHECKS.md compiled grh-lean 72fead1 from source in the sandbox, but
did not replay it with `leanchecker`. An earlier sandboxed build of the same commit (795 `.olean`
files, SHA-256 digest of the list `58072010…e51a`) was checked by `leanchecker` (794 of 794
modules) and by independent kernels (Comparator: nanoda, lean4lean, Lean's paranoid mode).

## The two subgroup predicates

| | ankeny-grh / miller-grh `BachSubgroupBound c` | package A `Miller.BachSubgroupBound C` |
|---|---|---|
| Modulus | every `q` with `[NeZero q]`, so `q ≥ 1` | every `n > 1` |
| Witness | a unit `a : (ZMod q)ˣ` with `a ∉ H` | a natural `a`, `0 < a`, with `∀ u : (ZMod n)ˣ, (u : ZMod n) = a → u ∉ H` |
| Size | least residue `(a : ZMod q).val` | `a` itself |
| Non-units | impossible | allowed: a non-unit `a` is "omitted" by every `H` |
| Bound | `≤ c · (Real.log q)^2` | `≤ C · (Real.log n)^2` |

Package A's predicate is weaker. Mod 6 with `H = {1}`, it accepts `a = 2`, while the least
unit outside `H` is 5. Package A's `BachSubgroupBoundCoprime C` adds `a.Coprime n`.

This bridge proves:
- `ours_of_ankeny : Ankeny.BachSubgroupBound c → Miller.BachSubgroupBound c`;
- `coprime_iff_ankeny : Miller.BachSubgroupBoundCoprime c ↔ Ankeny.BachSubgroupBound c`.

The primality test uses the unit form. Package A's reductions use the weak form.

**Bach's constants.** According to bach-sharp-grh's README (we did not check Bach's paper),
Bach 1990 proves:
- constant 2 for a run of positive integers (his Theorem 2);
- constant 3 for integers prime to the modulus (his Theorem 3).

lls-grh proves the unit form with constant 2 and calls it "Bach's constant". This README just
says "constant 2 (unit form, lls-grh)".

## Prior work, and what is new

**senamakel/conjectures-lean** (commit f34a5482921096c7f0a7c40e43aca1dc21987635, GPL-3.0, Lean
v4.36.0, Mathlib fc4f59e5) has unconditional Lean versions of nearby results. They sit in
`Unconditional/` files that take GRH from leanprover-community/riemann-hypothesis. We built
ankeny-grh, miller-grh, shoup-grh and lls-grh at that commit in a sandbox, and printed their
axioms ourselves (CHECKS.md, section 12). riemann-hypothesis itself (commit 507a75d91d, about
149,000 files) we did not build. We compiled the `Unconditional/` files against a stand-in that
declares its GRH theorem as a named axiom. So the last column counts the axioms beyond the
supplied GRH theorem.

| Upstream theorem | Statement | Additional axioms beyond the supplied GRH theorem |
|---|---|---|
| ankeny-grh `bach_unconditional` | `Ankeny.BachSubgroupBound (21 / 5)` | 8 `native_decide` (`Ankeny.chunk_ok_0 … 7`) |
| miller-grh `miller_unconditional` | `Miller.MillerStatement (21 / 5)`: every odd composite `n` has `0 < a ≤ (21/5) log² n` with `¬ IsStrongProbablePrime n a` | the same 8 |
| miller-grh `millerTestGRH_iff_prime_unconditional` | `Miller.millerTestGRH n = true ↔ n.Prime` for odd `n > 1` (bases up to `3 (⌊log₂ n⌋ + 1)²`) | the same 8 |
| lls-grh `LLS.bach2_of_GRH`, `LLS.miller2_of_GRH` | unit form with constant 2; Miller witnesses `≤ 2 log² n` | 15 `native_decide` |
| lls-grh `LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH` (GRH as hypothesis) | Lamzouri–Li–Soundararajan Theorem 1.1: for `q ≥ 3000` and proper `H`, a prime `ℓ ∤ q` outside `H` with `ℓ ≤ (log q + B(q))²`, `B(q) = O((log log q)²)` | **none** |
| shoup-grh `leastPrimitiveRoot_le_real_unconditional` | every odd prime `p` has a primitive root `g ≤ Creal · ω(p−1)^{21/5} · (log p)²` | **none** |
| shoup-grh `ankenyType_unconditional`, `wang_unconditional`, … | primitive roots `g ≤ C (2^{ω(p−1)} log p)²`, `C · ω(p−1)^6 log² p`, … | none |

The shoup-grh README states that the riemann-hypothesis proof adds no axioms of its own; we did
not check that.

**amrehan/grh-miller** (commit e3e573a, 2026-11-22, Apache-2.0; found by the prior-work search
of [docs/NOVELTY-SEARCH.md](docs/NOVELTY-SEARCH.md); we read its sources but did not build it) proves from GRH, as a hypothesis
`DirichletLZerosOnLine`, and according to its README with the standard axioms only and no
`native_decide`:
- Bach's Theorem 2 in character form with constant 2 (`bach_char`: a nontrivial character that
  is 1 on every `0 < n < x` forces `x < 2 log² m`). Since non-units are allowed, this gives
  package A's weak subgroup predicate with constant 2, stronger than our
  `bachSubgroupBound_sharp`;
- Miller witnesses `0 < a < n`, `a < 2 log² n`, for every odd composite `n`
  (`exists_miller_witness_lt`);
- an executable deterministic Miller test `millerPrime`, proved correct (`millerPrime_iff`);
- the unit form for every modulus with the weaker bound `270 (log q + 1)²`.

Its moduli `m < 49152` are a kernel computation (`decide +kernel`) with a checker proved sound.
Its GRH-free versions take GRH from Alpöge's archive (leanprover-community/riemann-hypothesis),
restored from the community build cache.

**Prime moduli.** For a prime `p`, every nonzero residue is a unit, so grh-miller's character
form already gives the unit form with constant 2. RiskAverseTech/assuming-rh
(`lean/SmallGenerators.lean`, commit b366e29, built on grh-miller; read, not built) states it:
every proper subgroup of `(ℤ/p)ˣ` misses a unit `n < 2 (log p)²`, from GRH, with the standard
axioms. So for prime moduli our 21/5 bound is weaker than known results, and our primitive-root
instance `primRoot215` (which needs only prime moduli) could run on constant 2.
HaveMindHive/bach-sharp-stepA (2026-11-28) works toward a sharper constant and still uses
`native_decide`.

**What follows from these, without new mathematics.**
- **lls-grh's Theorem 1.1** is a standard-axiom subgroup bound of size `(1 + o(1)) log² q`.
  - It covers `q ≥ 3000` (unit witnesses, prime ones).
  - Our numerical estimate (not formalized): `(log q + B(q))² ≤ 6.6 (log q)²` for all
    `q ≥ 3000`.
  - Together with the same trivial argument below 3000 (`q ≤ 47 (log q)²`), it would give the
    uniform unit form with a constant of about 47, with the standard axioms. That combination
    is not in Lean upstream, and not here. lls-grh's closure has not been backported to Lean
    4.35.
- **shoup-grh's theorems** imply a subgroup bound for prime moduli only. A primitive root lies
  outside every proper subgroup. The bound has the factor `ω(p−1)^{21/5}`, so it is not a
  uniform `O(log² q)` bound. It does not reach the composite moduli that Miller's argument
  needs.

**What is not new.** No mathematics here is new:
- the GRH proof (grh-lean, after Alpöge);
- the constant 21/5, the explicit-formula argument for `q ≥ 2^17` and the generation search for
  `q < 2^17` (senamakel, ankeny-grh);
- checking a computation by certificates in the kernel (see below);
- the Miller test and its correctness from a subgroup bound (Miller 1976; Lean: miller-grh);
- the primitive-root construction and its cost theorem (classical; Lean: package A).

Upstream and other projects already have, in Lean:
- Bach's constant 2 for Miller witnesses and a deterministic Miller test proved correct, with
  the standard axioms, GRH as a hypothesis (amrehan/grh-miller);
- a standard-axiom `O(log² q)` subgroup bound, for `q ≥ 3000` (lls-grh, Theorem 1.1);
- a standard-axiom bound on the least primitive root (shoup-grh);
- uniform subgroup bounds, Miller-witness bounds and an executable Miller test proved correct,
  with `native_decide` (ankeny-grh, miller-grh, lls-grh).

**On the smoothed route.** The smoothed bound itself is the independent reviewer's transfer
from ankeny-grh's and erdos-985's integer estimates; its README claims no mathematical priority.
On primitive roots, shoup-grh's least-primitive-root bound (standard axioms) is stronger than
anything on this route: package A's route gives correctness of a construction, not a small
primitive root. On subgroup bounds and Miller witnesses, the smoothed route gives a worse
constant than the subgroup route and than lls-grh's Theorem 1.1.

**Checking by certificates is not new.** The method is the "skeptical" two-level approach: an
outside program searches, and the proof assistant checks the result by evaluation in its kernel
(Caprotti and Oostdijk; Grégoire, Théry and Werner, "A computational approach to Pocklington
certificates in type theory", FLOPS 2006, whose generator is also a C program). The prime table
uses Lucas/Pratt certificates (Pratt 1975; Wimmer and Noschinski, Isabelle AFP 2013; Mathlib's
`lucas_primality`). Kernel evaluation with `decide +kernel` in place of `native_decide` is used
widely, for example in the Lean 4 four-colour proof (corun1024/4ct) and by NativeTrust
(hexagonmath 2611.00373). In this family of projects, lls-grh checks generated non-residue
certificates with `decide +kernel` (`LLS/NonresidueCert.lean`), grh-miller checks its small
moduli in the kernel, and senamakel's paused `bach-sharp-gap` branch of conjectures-lean sketches
per-modulus generation certificates for another range (a Frattini rank test with echelon words;
its soundness lemma is marked open there). Our certificate has a different structure (a
prime-power chain with Chinese-remainder steps and a counting argument), but the idea of
per-modulus words is shared.

**What is new here**, as far as we found (searched 2026-11-27; queries and hits in
[docs/NOVELTY-SEARCH.md](docs/NOVELTY-SEARCH.md)):

1. **The unit-form subgroup bound with constant 21/5 for every positive modulus, with the
   standard axioms only.** `ankenyBach_sharp` / `millerGrh_bachSubgroupBound_sharp` (and the
   coprime form `bachSubgroupBoundCoprime_sharp`) have no remaining hypothesis. What is new is
   the composite moduli: for prime moduli, constant 2 is already known with the standard axioms
   (see "Prime moduli" above). It is the same constant and,
   for `q ≥ 2^17`, the same proof as ankeny-grh; what changes is the range `q < 2^17`, where
   ankeny-grh's eight `native_decide` axioms are replaced by certificates checked by the kernel
   (`J2.closure_top_range`) and a soundness proof (`J2Cert/Sound.lean`). We found no earlier
   Lean proof of a unit-form bound for every modulus with a constant at most 21/5 that uses
   only the standard axioms: lls-grh (constant 2) and ankeny-grh (21/5) use `native_decide`,
   and grh-miller's unit form has `270 (log q + 1)²`.
2. **The constant-21/5 corollaries, as a second route.** Miller witnesses `≤ (21/5) log² n`, the
   test `millerTest215` and the primitive-root construction `primRoot215` follow from item 1
   through miller-grh's and package A's reductions. They are weaker than grh-miller's
   constant-2 results (for the primitive roots, than the constant 2 for prime moduli) and are
   not new results; they are given because they come with this
   bridge's GRH from grh-lean (built from source by the release gate) and with package A's
   primitive-root accounting.
3. **Package A's smoothed route, hypothesis-free.** With the vendored DirichletSmoothing
   library (an independent reviewer's), package A's smoothed-route theorems hold with no
   remaining analytic hypothesis and the standard axioms only. The bound and its transfer are
   the reviewer's; the bridge only connects them to package A's theorems in this environment.
4. **The environment.** The 85-file analytic closure of ankeny-grh is backported to Lean
   v4.35.0 / Mathlib 56a00585. So it runs with grh-lean 72fead1 (instead of
   riemann-hypothesis) and Rudich–Rousseau in one environment.

**The constant-1100 theorems** add nothing new beyond the above: they are trivial consequences of
upstream results with a poor constant. An earlier version of this README said that their
statements (Miller witnesses and a proved-correct test with the standard axioms) had no earlier
version; grh-miller had them, with constant 2. That claim is withdrawn. Trial division
(Mathlib's `Nat.decidablePrime`) and Mathlib's Lucas test are also correct primality tests in
Lean.

## Open

- **A better constant with the standard axioms.** lls-grh's constant 2 rests on fifteen
  `native_decide` chunks that check intervals of `q` up to `2^2500` with uniform bounds. The
  per-modulus certificates of this bridge cannot cover that range. Whether a kernel replay of
  lls-grh's interval checks is feasible is not known to us. (An earlier version of this README
  called it infeasible; that claim was unsupported and is withdrawn.)
- **Smaller certificate data.** The data (about 19 MB of Lean source) is dense and could be made
  smaller and faster; this does not affect correctness.
- **senamakel's work.** The headline rests largely on senamakel's analytic branch and test. We
  have not contacted the author; the release checklist says to do so before release.

## Layout

| Path | Content | License |
|---|---|---|
| `code/GrhBachBridge/Statement.lean` | executable definitions and the headline statements, in a small context | GPL-3.0-only (adapts miller-grh's `millerTest`; `millerBound215` restates miller-grh's `millerBoundGRH`) |
| `code/GrhBachBridge/Sharp.lean` | constant 21/5: the bound, Miller witnesses, the test, primitive roots, sanity checks | GPL-3.0-only (shape of ankeny-grh's `bach_of_GRH`) |
| `code/J2Cert/Check.lean` | the certificate checker, core Lean only, evaluated by the kernel | GPL-3.0-only (`yOf` restates ankeny-grh's) |
| `code/J2Cert/Sound.lean` | soundness of the checker and of the prime table | GPL-3.0-only (`smallUnits` restates ankeny-grh's) |
| `code/J2Cert/Final.lean` | from "the small units generate" to the subgroup bound | GPL-3.0-only (adapts ankeny-grh's `yOf_le`, `subgroup_eq_top_of_le_two`, `bach_of_checkRange`) |
| `code/J2Cert/Data/` | generated certificate data (162 files), checked by `decide +kernel`; `All.lean` assembles `J2.tableOK` and `J2.closure_top_range` | GPL-3.0-or-later (generated) |
| `certgen/` | the untrusted generator (`gen.c`), the Lean writer (`gen_lean.py`), a Python mirror of the checker (`check_cert.py`) and `regen.sh` | GPL-3.0-or-later (new) |
| `code/GrhBachBridge/Bound.lean` | constant 1100, small moduli, predicate translation | GPL-3.0-only (adapts ankeny-grh's `subgroup_eq_top_of_le_two`) |
| `code/GrhBachBridge/Final.lean` | primitive-root and Miller-witness theorems | GPL-3.0-or-later (new) |
| `code/GrhBachBridge/MillerTest.lean` | the test's correctness, `miller_witness_lt`, `primRoot1100_orderOf`, sanity checks | GPL-3.0-only (adapts miller-grh's `millerTest_iff_prime`) |
| `code/Erdos985/`, `code/Ankeny/` | vendored from conjectures-lean f34a548 (closure of `Ankeny.Numerics`) | GPL-3.0 |
| `code/Miller/` | vendored from conjectures-lean f34a548, miller-grh (5 files; namespace `MillerGrh`) | GPL-3.0 |
| `code/GrhBachBridge/Smoothed.lean` | package A's smoothed-route theorems, hypotheses discharged | GPL-3.0-or-later (new) |
| `code/DirichletSmoothing.lean`, `code/DirichletSmoothing/` | vendored DirichletSmoothing library and its concrete instantiation (`ConcreteBridge.lean`), by an independent reviewer, unchanged | Apache-2.0 |
| `code/Vendor/PNT/` | PrimeNumberTheoremAnd, as vendored by erdos-985 | Apache-2.0 |
| `code/Vendor/MathlibBackport/` | four Mathlib lemmas from a newer commit, with Apache-2.0 LICENSE | Apache-2.0 |
| `code/lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lake project, pins | GPL-3.0-or-later |
| `scripts/` | sandboxed build and checks, the environment audit `AxiomsEnv.lean`, release gate (see "Build and check") | GPL-3.0-or-later |
| `docs/figures/` | trust-chain diagram (D2 source and SVG) | GPL-3.0-or-later |
| `docs/NOVELTY-SEARCH.md` | the prior-work search (queries, hits, quotes) | GPL-3.0-or-later |
| `docs/package-a.SHA256SUMS` | the package A files these checks used | |

## Build and check

The build compiles third-party Lean code, so build it only in a sandbox. `scripts/sbx-build.sh`
uses bubblewrap: no network, all sources read-only, only build directories writable.

```sh
# needs: elan, git, bubblewrap (bwrap), python3
git clone https://github.com/sulmone/ai-research-gpl && cd ai-research-gpl/grh-lean-bach-bridge
scripts/release-gate.sh <conjectures-lean checkout>   # everything below, from source; stops at the placeholder
# or step by step:
scripts/pin-package-a.sh <ai-research commit>   # once, at release (or use-local-package-a.py on a copy)
scripts/sbx-build.sh fetch        # network: plain-git clones at the pins, verify, then Mathlib's cache tool
scripts/sbx-build.sh build        # sandbox: lake build, #print axioms + check, the environment audit
                                  # (scripts/AxiomsEnv.lean), leanchecker on 270 modules
scripts/sbx-build.sh kernel-deps  # sandbox: leanchecker on the package A and Rudich-Rousseau modules
scripts/sbx-build.sh kernel2      # sandbox: lean4lean (a second kernel) on the 160 certificate data modules
scripts/sbx-build.sh modules      # sandbox: module counts by package
scripts/negative-test.sh          # the checks must fail on planted sorry, axiom, false #guard, tokens,
                                  # changed certificate data, ...
python3 -I scripts/scan_tokens.py code scripts/Axioms.lean scripts/AxiomsEnv.lean
scripts/diff-vs-upstream.sh <conjectures-lean checkout>
certgen/regen.sh                  # needs cc: regenerate the certificate data, compare byte for byte
```

What `fetch` trusts:
- It clones every dependency with plain git at its full commit hash and verifies the hash.
- It then runs `lake exe cache get`. That reads the lakefiles (TOML, except Mathlib's
  `lakefile.lean`) and compiles and runs Mathlib's `cache` tool at the verified pin. This is the
  only Lean code run outside the sandbox. It belongs to Mathlib, not to the third-party projects.

Memory: the kernel replays run one `leanchecker` at a time (`CHECKERS=1`, the default); the
largest single replay, of the vendored `Erdos985.Analytic.ExplicitFormula`, needs about 52 GB.
Running several at once can exhaust a host's memory.

Without a prebuilt grh-lean, the build compiles grh-lean too: about 9,800 Lake jobs. An earlier
sandboxed build of the same commit took about 16 minutes and 23 GB of memory on 64 cores.
`GRH_LAKE=<prebuilt .lake>` mounts a prebuilt copy read-only instead, and `GRH_LAKE_DIGEST`
pins its digest.

## License

The work as a whole is distributed under the GNU GPL, version 3 ([LICENSE](LICENSE)).
- **New files** (`GrhBachBridge/Final.lean`, `Smoothed.lean`, the generated `J2Cert/Data/`,
  `certgen/`, the scripts, the docs, the Lake files): GPL-3.0-or-later.
- **Files that adapt senamakel's proofs or definitions closely** (`GrhBachBridge/Statement.lean`,
  `Bound.lean`, `MillerTest.lean`, `Sharp.lean`, `J2Cert/Check.lean`, `J2Cert/Sound.lean`,
  `J2Cert/Final.lean`): GPL-3.0-only. senamakel/conjectures-lean ships the GPL-3.0 text and states
  no "or later" option.
- **Vendored conjectures-lean files:** GPL-3.0, with dated modification notices in the changed
  files.
- **`code/Vendor/` and `code/DirichletSmoothing/`:** remain under the Apache License 2.0, with
  their LICENSE files.

Each of our Lean files has an SPDX line and names what it adapts. Credits and commits of every
source: [NOTICE](NOTICE). Author and AI disclosure: [AUTHORS.md](AUTHORS.md).

## Definitions the statements use

```lean
-- grh-lean src/Statements.lean (package A's CharSum copy is verbatim)
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

-- miller-grh (vendored, namespace MillerGrh)
def IsStrongProbablePrime (n a : ℕ) : Prop :=
  let s := (n - 1).factorization 2
  let d := (n - 1) / 2 ^ s
  (a : ZMod n) ^ d = 1 ∨ ∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1
def powMod (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := powMod b (e / 2) m
    if e % 2 = 0 then h * h % m else h * h % m * b % m
def twoVal (m : ℕ) : ℕ := if m ≠ 0 ∧ m % 2 = 0 then twoVal (m / 2) + 1 else 0
def sppBool (n a : ℕ) : Bool :=
  let s := twoVal (n - 1)
  let d := (n - 1) / 2 ^ s
  powMod a d n % n == 1 % n ||
    (List.range s).any fun r => powMod a (2 ^ r * d) n % n == (n - 1) % n
def millerBound (n : ℕ) : ℕ := (Nat.log 2 n + 1) ^ 2

-- this bridge (Statement.lean)
def GrhBachBridge.millerTestWith (B : ℕ → ℕ) (n : ℕ) : Bool :=
  (List.range' 1 (min (n - 1) (B n))).all (MillerGrh.sppBool n)
def GrhBachBridge.millerBound215 (n : ℕ) : ℕ := 3 * MillerGrh.millerBound n
def GrhBachBridge.millerTest215 (n : ℕ) : Bool := millerTestWith millerBound215 n
def GrhBachBridge.primRootScanBound215 (p : ℕ) : ℕ := millerBound215 p + 1
def GrhBachBridge.primRoot215 (p : ℕ) : ℕ := PrimRoot.primRoot Nat.minFac p (primRootScanBound215 p)
def GrhBachBridge.millerBound1100 (n : ℕ) : ℕ := 550 * MillerGrh.millerBound n
def GrhBachBridge.millerTest1100 (n : ℕ) : Bool := millerTestWith millerBound1100 n
def GrhBachBridge.primRoot1100 (p : ℕ) : ℕ := PrimRoot.primRoot Nat.minFac p (millerBound1100 p + 1)

-- miller-grh (vendored, MillerGrh.BachSubgroupBound) and ankeny-grh (Ankeny.BachSubgroupBound):
-- the subgroup predicate, unit form; the same text in both
def BachSubgroupBound (c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ c * Real.log q ^ 2

-- package A
def Miller.IsStrongLiar (n s d : ℕ) (a : ZMod n) : Prop := a ^ d = 1 ∨ ∃ i < s, a ^ (2 ^ i * d) = -1
def Miller.IsMillerWitness (n : ℕ) (a : ZMod n) : Prop :=
  ∀ s d : ℕ, n - 1 = 2 ^ s * d → Odd d → ¬ IsStrongLiar n s d a
def PrimRoot.isWitness (p ℓ a : ℕ) : Bool := a % p != 0 && Nat.powMod a ((p - 1) / ℓ) p != 1
def PrimRoot.findWitness (p ℓ B : ℕ) : Option ℕ := (List.range' 2 (B - 2)).find? (isWitness p ℓ)
def PrimRoot.witnessOr1 (p ℓ B : ℕ) : ℕ := (findWitness p ℓ B).getD 1
def PrimRoot.primRoot (spf : ℕ → ℕ) (p B : ℕ) : ℕ :=
  let fs := factorize spf (p - 1)
  (∏ ℓ ∈ fs.toFinset, Nat.powMod (witnessOr1 p ℓ B) ((p - 1) / ℓ ^ fs.count ℓ) p) % p
def PrimRoot.factorFuel (spf : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, N => if N ≤ 1 then [] else spf N :: factorFuel spf fuel (N / spf N)
def PrimRoot.oracleCalls (spf : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, N => if N ≤ 1 then [] else N :: oracleCalls spf fuel (N / spf N)
def PrimRoot.factorize (spf : ℕ → ℕ) (N : ℕ) : List ℕ := factorFuel spf (Nat.log 2 N) N
noncomputable def PrimRoot.subgroupScanBound (C : ℝ) (p : ℕ) : ℕ := ⌊C * Real.log p ^ 2⌋₊ + 1
```

`powMod` and `twoVal` also carry `termination_by` clauses, as in the source.

## Sources

- grh-lean: github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  edition `grh-compact`, Apache-2.0. Its README: "The proof is based on Levent Alpöge's, with
  Claude (https://alpo.ge/remark.pdf). This repository is a shorter version, produced in
  collaboration with my colleagues at Anthropic, and Claude."
- senamakel/conjectures-lean: github.com/senamakel/conjectures-lean, commit
  f34a5482921096c7f0a7c40e43aca1dc21987635, GPL-3.0.
- senamakel/lls-grh: github.com/senamakel/lls-grh, commit
  649ccd812871bba1c41e7a9783ac267d4bdce574, GPL-3.0.
- amrehan/grh-miller: github.com/amrehan/grh-miller, commit e3e573a104d39b2f211a68dd5f1b64829942fa6b,
  Apache-2.0 (prior work; nothing copied).
- B. Grégoire, L. Théry, B. Werner, A computational approach to Pocklington certificates in type
  theory, FLOPS 2006, LNCS 3945, 97–113.
- S. Wimmer, L. Noschinski, Pratt's primality certificates, Archive of Formal Proofs, 2013.
- V. R. Pratt, Every prime has a succinct certificate, SIAM J. Comput. 4 (1975) 214–220.
- Rudich–Rousseau: github.com/IsaacRudich/SubexponentialDeterministicFactoring, commit
  c91cc3f4947caca8977e81a5d14244f73b5ae2b1, Apache-2.0.
- Package A: grh-lean-consequences, folder `grh-lean-consequences/code` of
  github.com/sulmone/ai-research, Apache-2.0.
- E. Bach, Explicit bounds for primality testing and related problems, Math. Comp. 55 (1990)
  355–380, doi:10.1090/S0025-5718-1990-1023756-8.
- N. C. Ankeny, The least quadratic non residue, Ann. of Math. 55 (1952) 65–72.
- Y. Lamzouri, X. Li, K. Soundararajan, Conditional bounds for the least quadratic non-residue
  and related problems, Math. Comp. 84 (2015) 2391–2412, arXiv:1309.3595.
- G. L. Miller, Riemann's hypothesis and tests for primality, J. Comput. System Sci. 13 (1976)
  300–317.
