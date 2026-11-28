# Backport of the ankeny-grh analytic branch and the miller-grh test to Lean v4.35.0 / Mathlib 56a00585

Source: senamakel/conjectures-lean, commit f34a5482921096c7f0a7c40e43aca1dc21987635, folders
`conjectures/erdos-985`, `conjectures/ankeny-grh` and `conjectures/miller-grh` (Lean v4.36.0, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Target: Lean v4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 (the pin of grh-lean
72fead1 and of package A).

## What was copied

Only the import closure of `Ankeny.Numerics` and `Ankeny.Statement`: 85 Lean files, 15,911 lines
upstream (15,921 here) (`code/Erdos985/`, `code/Vendor/PNT/`, `code/Ankeny/`), plus `Vendor/PNT/LICENSE` and
`Vendor/PNT/NOTICE.md`. Not copied: `Ankeny.Main`, `Ankeny.Finite`, `Ankeny.Checker`,
`Ankeny.Compute*`, `AnkenyCheck` (the computation for `q < 2^17` with eight `native_decide`
calls), `Unconditional/`, and every `Erdos985.Compute*` file.
The range `q < 2^17` is covered instead by this project's own certificates (`code/J2Cert/`, not
vendored and not in this diff). Three small pieces of `Ankeny/Finite.lean` and the formula of
`Ankeny.Checker.yOf` are restated there, in new files with their own headers (NOTICE).

From miller-grh: the five files `Miller/Statement.lean`, `Basic.lean`, `Liars.lean`,
`Reduction.lean`, `Test.lean` (445 lines): the executable strong-probable-prime test, the liar
subgroup, and `prime_iff_of_bach`. Not copied: `Miller/GRH.lean` (it imports `Ankeny.Main`, the
route with eight `native_decide` axioms), `Miller/Axioms.lean`, `Unconditional/`. The copied closure has no
`native_decide`, `sorry`, `admit`, `axiom`, `implemented_by`, `extern` or kernel option
(CHECKS.md, section 7).

## What was changed

| File | Change | Why |
|---|---|---|
| `Vendor/MathlibBackport/Nonvanishing.lean`, `Vendor/MathlibBackport/LICENSE` (new) | Copies `IsPrimitive.inv`, `completedLFunction_ne_zero_of_one_le_re`, `rootNumber_mul_rootNumber_inv`, `rootNumber_ne_zero` from Mathlib fc4f59e5, same names and statements | Added to Mathlib after 56a00585 |
| `Erdos985/Analytic/XiGrowth.lean`, `.../ExplicitFormula/StepA.lean`, `.../ExplicitFormula/Identity.lean`, `.../Identity/Zeros.lean`, `.../ZeroSum.lean`, `.../ZeroSum/FuncEq.lean` | One added line: `import Vendor.MathlibBackport.Nonvanishing` | They use those lemmas |
| `Erdos985/Analytic/ExplicitFormula/Identity/Zeros.lean` | `eNorm_tsum_le_tsum_eNorm`, `.eNorm`, `ofReal_integral_norm_eq_lintegral_eNorm` use the older `enorm` spellings | Mathlib renamed `enorm` to `eNorm` after 56a00585 |
| `Miller/Statement.lean`, `Basic.lean`, `Liars.lean`, `Reduction.lean`, `Test.lean` | `namespace Miller` / `end Miller` became `namespace MillerGrh` (with a comment) / `end MillerGrh`, two lines per file; nothing else | Package A defines its own `Miller` namespace, with a different `Miller.BachSubgroupBound`; the two cannot share one environment otherwise |
| `Erdos985/Analytic/Principal/Bounds/Gamma.lean` (`parity_one`), `Erdos985/Analytic/Principal/Identity/Zeros.lean` (`gammaLogDeriv_one`) | `simp` gets the extra facts `(-1 : ZMod 1) = 1` and `DirichletCharacter.Even` | The older `simp` does not evaluate `1 (-1)` in `ZMod 1` |

No statement was changed. No proof was replaced by an axiom or `sorry`. The miller-grh files
needed no change for Lean v4.35.0 beyond the namespace. Every changed file carries a dated
notice on its first line (GPL-3.0 section 5(a)), for example
`-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): …`.
The new file `Vendor/MathlibBackport/Nonvanishing.lean` keeps the headers of both Mathlib source
files and a dated change notice; `Vendor/MathlibBackport/LICENSE` (new) is Mathlib's Apache-2.0
LICENSE. Every other vendored file (77 Lean files and the two PNT license files) is
byte-identical to upstream.

## DirichletSmoothing (vendored, not backported)

The DirichletSmoothing library (an independent reviewer's, Apache-2.0) targets Lean v4.35.0 /
Mathlib 56a00585 already, so it needed no backport. Its eight files are copied unchanged:
`DirichletSmoothing.lean`, `DirichletSmoothing/{Conductor,Explicit,IntegerReal,MovingCutoff,
Sharp,ZeroWindow}.lean`, and `optional/ConcreteBridge.lean`, which moved to
`DirichletSmoothing/ConcreteBridge.lean`. The move changes its module name, not its content.
`code/DirichletSmoothing/SOURCE-SHA256SUMS` lists the SHA-256 of the received files; the copies
match it (CHECKS.md).

## Reproduce the diff

```sh
git clone https://github.com/senamakel/conjectures-lean <dir>
scripts/diff-vs-upstream.sh <dir>
```

The script reads the upstream files from the git objects of commit f34a548 (it fails if the
checkout does not contain that commit), prints the diff below and the summary line
`# files: 94; identical to upstream: 79; changed: 13; new: 2`, and exits nonzero unless the
summary and the SHA-256 of the diff match the values recorded in the script.

## The full diff

```diff
--- upstream/Erdos985/Analytic/ExplicitFormula/Identity.lean
+++ bridge/Erdos985/Analytic/ExplicitFormula/Identity.lean
@@ -1,3 +1,5 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): added `import Vendor.MathlibBackport.Nonvanishing`.
+import Vendor.MathlibBackport.Nonvanishing  -- backport (Mathlib fc4f59e lemmas)
 import Erdos985.Analytic.ExplicitFormula.StepA
 import Erdos985.Analytic.ExplicitFormula.Identity.Zeros
 import Erdos985.Analytic.ExplicitFormula.Identity.Terms
--- upstream/Erdos985/Analytic/ExplicitFormula/Identity/Zeros.lean
+++ bridge/Erdos985/Analytic/ExplicitFormula/Identity/Zeros.lean
@@ -1,3 +1,5 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): added `import Vendor.MathlibBackport.Nonvanishing`; `eNorm` names changed to the older `enorm` spellings.
+import Vendor.MathlibBackport.Nonvanishing  -- backport (Mathlib fc4f59e lemmas)
 import Erdos985.Analytic.ExplicitFormula.Basic
 import Erdos985.Analytic.XiGrowth
 
@@ -17,12 +19,12 @@
     Integrable f := by
   refine ⟨hf, ?_⟩
   have h1 : ∀ t, ‖f t‖ₑ ≤ ∑' i, ‖F i t‖ₑ := fun t => by
-    rw [← (hsum t).tsum_eq]; exact eNorm_tsum_le_tsum_eNorm
+    rw [← (hsum t).tsum_eq]; exact enorm_tsum_le_tsum_enorm
   unfold HasFiniteIntegral
   calc ∫⁻ t, ‖f t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ := lintegral_mono h1
-    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum fun i => (hF_int i).1.eNorm
+    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum fun i => (hF_int i).1.enorm
     _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖) := by
-        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)]
+        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_enorm (hF_int i)]
     _ = ENNReal.ofReal (∑' i, ∫ t, ‖F i t‖) :=
         (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _)
           hF_sum).symm
--- upstream/Erdos985/Analytic/ExplicitFormula/StepA.lean
+++ bridge/Erdos985/Analytic/ExplicitFormula/StepA.lean
@@ -1,3 +1,5 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): added `import Vendor.MathlibBackport.Nonvanishing`.
+import Vendor.MathlibBackport.Nonvanishing  -- backport (Mathlib fc4f59e lemmas)
 import Erdos985.Analytic.ExplicitFormula.StepA.GammaFactor
 
 namespace Erdos985.Analytic
--- upstream/Erdos985/Analytic/ExplicitFormula/ZeroSum.lean
+++ bridge/Erdos985/Analytic/ExplicitFormula/ZeroSum.lean
@@ -1,3 +1,5 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): added `import Vendor.MathlibBackport.Nonvanishing`.
+import Vendor.MathlibBackport.Nonvanishing  -- backport (Mathlib fc4f59e lemmas)
 import Erdos985.Analytic.ExplicitFormula.StepA
 import Erdos985.Analytic.ExplicitFormula.ZeroSum.Bounds
 import Erdos985.Analytic.ExplicitFormula.ZeroSum.FuncEq
--- upstream/Erdos985/Analytic/ExplicitFormula/ZeroSum/FuncEq.lean
+++ bridge/Erdos985/Analytic/ExplicitFormula/ZeroSum/FuncEq.lean
@@ -1,3 +1,5 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): added `import Vendor.MathlibBackport.Nonvanishing`.
+import Vendor.MathlibBackport.Nonvanishing  -- backport (Mathlib fc4f59e lemmas)
 import Erdos985.Analytic.ExplicitFormula.StepA
 
 /-!
--- upstream/Erdos985/Analytic/Principal/Bounds/Gamma.lean
+++ bridge/Erdos985/Analytic/Principal/Bounds/Gamma.lean
@@ -1,3 +1,4 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): `simp` hint added in `parity_one`.
 import Erdos985.Analytic.ExplicitFormula.Bounds.GammaPart
 import Erdos985.Analytic.ExplicitFormula.Bounds.LogDeriv
 
@@ -85,7 +86,9 @@
   rw [← Complex.ofReal_tsum]
 
 lemma parity_one : parity (1 : DirichletCharacter ℂ 1) = 0 := by
-  simp [parity, DirichletCharacter.Even]
+  -- backport: older Mathlib's `simp` does not evaluate `1 (-1)` in `ZMod 1`.
+  have h : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
+  simp [parity, DirichletCharacter.Even, h]
 
 theorem gammaPart_one_bound' (x : ℕ) (hx : 1 ≤ x) :
     (gammaPart (1 : DirichletCharacter ℂ 1) x).im = 0 ∧
--- upstream/Erdos985/Analytic/Principal/Identity/Zeros.lean
+++ bridge/Erdos985/Analytic/Principal/Identity/Zeros.lean
@@ -1,3 +1,4 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): `simp` hint added in `gammaLogDeriv_one`.
 import Erdos985.Analytic.ExplicitFormula.StepA
 import Erdos985.Analytic.ExplicitFormula.Identity.Zeros
 import Erdos985.Analytic.XiGrowth
@@ -72,7 +73,9 @@
 theorem gammaLogDeriv_one (s : ℂ) :
     gammaLogDeriv (1 : DirichletCharacter ℂ 1) s
       = -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma (s / 2) := by
-  simp [gammaLogDeriv, parity]
+  -- backport: older Mathlib's `simp` does not evaluate `1 (-1)` in `ZMod 1`.
+  have h : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
+  simp [gammaLogDeriv, parity, DirichletCharacter.Even, h]
 
 /-- `ζ'/ζ = ξ'/ξ − 1/s − 1/(s−1) − G` to the right of `Re s = 1`. -/
 theorem logDeriv_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
--- upstream/Erdos985/Analytic/XiGrowth.lean
+++ bridge/Erdos985/Analytic/XiGrowth.lean
@@ -1,3 +1,5 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): added `import Vendor.MathlibBackport.Nonvanishing`.
+import Vendor.MathlibBackport.Nonvanishing  -- backport (Mathlib fc4f59e lemmas)
 import Mathlib
 import Erdos985.Analytic.XiOrder.Completed
 
--- upstream/Miller/Basic.lean
+++ bridge/Miller/Basic.lean
@@ -1,3 +1,4 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): namespace `Miller` renamed to `MillerGrh`.
 import Miller.Statement
 
 /-!
@@ -8,7 +9,7 @@
 proves that primes are strong probable primes to every base `0 < a < p`.
 -/
 
-namespace Miller
+namespace MillerGrh  -- backport: renamed from `Miller` (package A also has a `Miller` namespace)
 
 /-- The 2-adic valuation `s` of `n - 1`, as in `IsStrongProbablePrime`. -/
 abbrev sPart (n : ℕ) : ℕ := (n - 1).factorization 2
@@ -71,4 +72,4 @@
   · exact Or.inl h
   · exact Or.inr ⟨r, hr, by rw [mul_comm, pow_mul]; exact h⟩
 
-end Miller
+end MillerGrh
--- upstream/Miller/Liars.lean
+++ bridge/Miller/Liars.lean
@@ -1,3 +1,4 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): namespace `Miller` renamed to `MillerGrh`.
 import Miller.Basic
 
 /-!
@@ -13,7 +14,7 @@
   unit corresponding to `(w, 1)` under the Chinese remainder theorem is not in it.
 -/
 
-namespace Miller
+namespace MillerGrh  -- backport: renamed from `Miller` (package A also has a `Miller` namespace)
 
 /-- Case `p² ∣ n`: the Fermat liars form a proper subgroup containing all strong liars. -/
 theorem exists_subgroup_of_sq_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ^ 2 ∣ n) (h1 : 1 < n) :
@@ -147,4 +148,4 @@
     rw [← hnm] at this
     exact this
 
-end Miller
+end MillerGrh
--- upstream/Miller/Reduction.lean
+++ bridge/Miller/Reduction.lean
@@ -1,3 +1,4 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): namespace `Miller` renamed to `MillerGrh`.
 import Miller.Liars
 
 /-!
@@ -6,7 +7,7 @@
 The statements are the ones fixed in the scaffold (moved here from `Miller/Statement.lean`).
 -/
 
-namespace Miller
+namespace MillerGrh  -- backport: renamed from `Miller` (package A also has a `Miller` namespace)
 
 /-- For odd composite `n`, Bach's bound gives a unit outside the liar subgroup: a non-liar base
 `a` with `0 < a < n` and `a ≤ c log² n`. -/
@@ -36,4 +37,4 @@
   obtain ⟨a, ha0, han, hac, ha⟩ := exists_witness_of_bach h hn h1 hnp
   exact ha (hall a ha0 han hac)
 
-end Miller
+end MillerGrh
--- upstream/Miller/Statement.lean
+++ bridge/Miller/Statement.lean
@@ -1,3 +1,4 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): namespace `Miller` renamed to `MillerGrh`.
 import Erdos985.Statement
 
 /-!
@@ -11,7 +12,7 @@
 definitions are the same term; `Unconditional/` will connect them.
 -/
 
-namespace Miller
+namespace MillerGrh  -- backport: renamed from `Miller` (package A also has a `Miller` namespace)
 
 open Erdos985 (DirichletLNonvanishingRightOfHalf)
 
@@ -35,4 +36,4 @@
 -- The theorems `miller_of_bach` and `prime_iff_of_bach` are stated and proved in
 -- `Miller/Reduction.lean`.
 
-end Miller
+end MillerGrh
--- upstream/Miller/Test.lean
+++ bridge/Miller/Test.lean
@@ -1,3 +1,4 @@
+-- Modified 2026-11-27 for grh-lean-bach-bridge (Lean v4.35.0 backport; see BACKPORT.md): namespace `Miller` renamed to `MillerGrh`.
 import Miller.Reduction
 
 /-!
@@ -9,7 +10,7 @@
 correct for every odd `n > 1` (`millerTest_iff_prime`).
 -/
 
-namespace Miller
+namespace MillerGrh  -- backport: renamed from `Miller` (package A also has a `Miller` namespace)
 
 /-- Binary modular exponentiation: `powMod b e m ≡ b^e (mod m)`. -/
 def powMod (b e m : ℕ) : ℕ :=
@@ -141,4 +142,4 @@
   let n := 2 * k + 3
   millerTest n == decide n.Prime
 
-end Miller
+end MillerGrh
NEW Vendor/MathlibBackport/LICENSE sha256 b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1
NEW Vendor/MathlibBackport/Nonvanishing.lean sha256 256717104ae1fafe25d0e92d0cb0a11163c5f7e73fdc76f60128ddf4bab4e2d5
# files: 94; identical to upstream: 79; changed: 13; new: 2
# diff sha256: 4d06a7be97be3c3fa4f8964b94766ad006fdb68c9674c89bcab319a55d286481
# backport diff matches the recorded summary and hash
```
