-- SPDX-License-Identifier: GPL-3.0-only
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl).
-- `millerTestWith` is adapted from `Miller.millerTest` in conjectures/miller-grh/Miller/Test.lean
-- of senamakel/conjectures-lean at commit f34a5482921096c7f0a7c40e43aca1dc21987635 (GPL-3.0);
-- modified 2026-11-27 (the base bound became a parameter).
import Miller.Test
import GrhConsequences.PrimRoot.FromSubgroup
import GrhConsequences.Miller.Bach
import GrhConsequences.PrimRoot.Analytic
import GrhConsequences.Miller.Analytic

/-!
# The headline statements, in a small context

This file imports only Mathlib, package A's core library (which imports only Mathlib) and the
six vendored miller-grh/erdos-985 statement files (which import only Mathlib). It does NOT
import grh-lean, Rudich–Rousseau, the vendored analytic proof or the certificate data. It defines
the executable functions and states the headline theorems as `Prop`s. `GrhBachBridge/MillerTest.lean`,
`Smoothed.lean` and `Sharp.lean` prove each `Prop` by the corresponding theorem
(`statement_*`), so the statements mean what they mean here, in a
context where no third-party instance or notation from the large dependencies is present.
-/

namespace GrhBachBridge

open PrimRoot

/-- The Miller test with base bound `B n`: `n` passes the strong test for every base
`1 ≤ a ≤ min (n - 1) (B n)`. -/
def millerTestWith (B : ℕ → ℕ) (n : ℕ) : Bool :=
  (List.range' 1 (min (n - 1) (B n))).all (MillerGrh.sppBool n)

/-- The base bound for constant `1100`: `550 (⌊log₂ n⌋ + 1)²` (`MillerGrh.millerBound n` is
`(Nat.log 2 n + 1) ^ 2`). -/
def millerBound1100 (n : ℕ) : ℕ := 550 * MillerGrh.millerBound n

/-- The deterministic Miller test with constant `1100`. Executable. -/
def millerTest1100 (n : ℕ) : Bool := millerTestWith millerBound1100 n

/-- An executable scan bound for package A's `primRoot`: candidates `2 ≤ a < B`, so `+ 1`. -/
def primRootScanBound1100 (p : ℕ) : ℕ := millerBound1100 p + 1

/-- Package A's primitive-root construction with the executable scan bound. Executable. -/
def primRoot1100 (p : ℕ) : ℕ := primRoot Nat.minFac p (primRootScanBound1100 p)

/-- The base bound for constant `21/5`: `3 (⌊log₂ n⌋ + 1)²` (miller-grh's `millerBoundGRH`). -/
def millerBound215 (n : ℕ) : ℕ := 3 * MillerGrh.millerBound n

/-- The deterministic Miller test with constant `21/5`. Executable. -/
def millerTest215 (n : ℕ) : Bool := millerTestWith millerBound215 n

/-- The executable scan bound for constant `21/5` (candidates `2 ≤ a < B`, so `+ 1`). -/
def primRootScanBound215 (p : ℕ) : ℕ := millerBound215 p + 1

/-- Package A's primitive-root construction with the scan bound for `21/5`. Executable. -/
def primRoot215 (p : ℕ) : ℕ := primRoot Nat.minFac p (primRootScanBound215 p)

namespace Statement

/-- The primality test is correct for odd `n > 1`. -/
def MillerTestCorrect : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → (millerTest1100 n = true ↔ n.Prime)

/-- Every odd composite `n` has a base `0 < a < n`, `a ≤ 1100 (log n)²`, to which `n` is not a
strong probable prime. -/
def MillerWitnessLt : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) ≤ 1100 * Real.log n ^ 2 ∧
      ¬ MillerGrh.IsStrongProbablePrime n a

/-- Package A's Miller-witness form. -/
def MillerWitness : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 1100 * Real.log n ^ 2 ∧ Miller.IsMillerWitness n (a : ZMod n)

/-- The executable primitive-root construction returns a primitive root mod every prime. -/
def PrimRootExecCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], orderOf ((primRoot1100 p : ℕ) : ZMod p) = p - 1

/-- Package A's final statement at `C = 1100` (with the noncomputable `subgroupScanBound`). -/
def PrimRootFinal : Prop :=
  (∀ (p : ℕ) [Fact p.Prime],
      orderOf ((primRoot Nat.minFac p (subgroupScanBound 1100 p) : ℕ) : ZMod p) = p - 1 ∧
      (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
      (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
  ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
    (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
      ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
          (fun m => M.time (Computability.encodeNat m).length)).sum
        ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k))

/-- Bach-type subgroup bound, unit form (ankeny-grh's and miller-grh's text), constant 1100. -/
def SubgroupBoundUnit : Prop := MillerGrh.BachSubgroupBound 1100

/-- Package A's smoothed character-sum bound with `C = 32 + 100 / log 2`. -/
def SmoothedBound : Prop := CharSum.SmoothedPsiBound (32 + 100 / Real.log 2)

/-- Miller witnesses on the smoothed route, with the explicit constant. -/
def MillerWitnessSmoothed : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 16 * (32 + 100 / Real.log 2) ^ 2 * Real.log n ^ 2 + 1 ∧
      Miller.IsMillerWitness n (a : ZMod n)

/-- Primitive roots on the smoothed route (package A's `bachBound`, noncomputable). -/
def PrimRootFinalSmoothed : Prop :=
  (∀ (p : ℕ) [Fact p.Prime],
      orderOf ((primRoot Nat.minFac p (bachBound (32 + 100 / Real.log 2) p) : ℕ) : ZMod p) = p - 1 ∧
      (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
      (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
  ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
    (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
      ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
          (fun m => M.time (Computability.encodeNat m).length)).sum
        ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k))

/-! ### The same statements with ankeny-grh's constant `21/5` (proved in `Sharp.lean`) -/

/-- The primality test with `3 (⌊log₂ n⌋ + 1)²` bases is correct for odd `n > 1`. -/
def MillerTestCorrectSharp : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → (millerTest215 n = true ↔ n.Prime)

/-- Every odd composite `n` has a base `0 < a < n`, `a ≤ (21/5) (log n)²`, to which `n` is not
a strong probable prime. -/
def MillerWitnessLtSharp : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) ≤ 21 / 5 * Real.log n ^ 2 ∧
      ¬ MillerGrh.IsStrongProbablePrime n a

/-- Package A's Miller-witness form, constant `21/5`. -/
def MillerWitnessSharp : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 21 / 5 * Real.log n ^ 2 ∧ Miller.IsMillerWitness n (a : ZMod n)

/-- The executable construction `primRoot215` returns a primitive root mod every prime. -/
def PrimRootExecCorrectSharp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], orderOf ((primRoot215 p : ℕ) : ZMod p) = p - 1

/-- Package A's final statement at `C = 21/5` (with the noncomputable `subgroupScanBound`). -/
def PrimRootFinalSharp : Prop :=
  (∀ (p : ℕ) [Fact p.Prime],
      orderOf ((primRoot Nat.minFac p (subgroupScanBound (21 / 5) p) : ℕ) : ZMod p) = p - 1 ∧
      (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
      (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
  ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
    (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
      ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
          (fun m => M.time (Computability.encodeNat m).length)).sum
        ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k))

/-- Bach-type subgroup bound, unit form (ankeny-grh's and miller-grh's text), constant `21/5`. -/
def SubgroupBoundUnitSharp : Prop := MillerGrh.BachSubgroupBound (21 / 5)

/-- Package A's weak subgroup predicate, constant `21/5`. -/
def SubgroupBoundSharp : Prop := Miller.BachSubgroupBound (21 / 5)

/-- Package A's coprime subgroup predicate, constant `21/5` (equivalent to the unit form). -/
def SubgroupBoundCoprimeSharp : Prop := Miller.BachSubgroupBoundCoprime (21 / 5)

end Statement

end GrhBachBridge
