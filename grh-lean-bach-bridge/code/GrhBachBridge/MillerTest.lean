-- SPDX-License-Identifier: GPL-3.0-only
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl).
-- `millerTestWith_iff_prime` is adapted from `Miller.millerTest_iff_prime` in
-- conjectures/miller-grh/Miller/Test.lean of senamakel/conjectures-lean at commit
-- f34a5482921096c7f0a7c40e43aca1dc21987635 (GPL-3.0); modified 2026-11-27 (the constant `2` and
-- `millerBound` became the parameters `c` and `B`). The `#guard` list follows the same file.
import GrhBachBridge.Final
import GrhBachBridge.Statement

/-!
# A deterministic Miller-type primality test, and an executable primitive root, proved correct
# from grh-lean's GRH with the standard axioms only

miller-grh (senamakel/conjectures-lean, vendored in `Miller/`, namespace renamed to `MillerGrh`)
defines an executable strong-probable-prime test `MillerGrh.sppBool` and proves that
`BachSubgroupBound c` gives a small witness for every odd composite (`MillerGrh.prime_iff_of_bach`).
Its own unconditional test uses the constant `21/5`, whose proof needs eight `native_decide`
axioms. Here the test is parametrised by the base bound (`GrhBachBridge.millerTestWith`, defined
in `Statement.lean`) and instantiated with the constant `1100` of this bridge.

The test with constant `1100` tries at most `550 (⌊log₂ n⌋ + 1)²` bases. That is polynomial in
`log n`, but far more bases than practical tests use (see README).
-/

namespace GrhBachBridge

open MillerGrh

/-- miller-grh's copy of Bach's subgroup bound is the same text as ankeny-grh's. -/
theorem millerGrh_bach_iff_ankeny {c : ℝ} :
    MillerGrh.BachSubgroupBound c ↔ Ankeny.BachSubgroupBound c := Iff.rfl

/-- If Bach's subgroup bound holds with constant `c` and `c (log n)² ≤ B n` for all `n`, the
test with base bound `B` is correct for every odd `n > 1`. -/
theorem millerTestWith_iff_prime {c : ℝ} (h : MillerGrh.BachSubgroupBound c) {B : ℕ → ℕ}
    (hB : ∀ n : ℕ, c * Real.log n ^ 2 ≤ B n) {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    millerTestWith B n = true ↔ n.Prime := by
  have hall : millerTestWith B n = true ↔
      ∀ a, 1 ≤ a → a ≤ min (n - 1) (B n) → IsStrongProbablePrime n a := by
    rw [millerTestWith, List.all_eq_true]
    simp only [List.mem_range'_1, sppBool_iff (by omega : 0 < n)]
    exact ⟨fun H a ha1 ha2 => H a ⟨ha1, by omega⟩, fun H a ha => H a ha.1 (by omega)⟩
  rw [hall]
  constructor
  · intro H
    refine (prime_iff_of_bach h n hn h1).mpr fun a ha0 han hac => H a ha0 ?_
    have : (a : ℝ) ≤ B n := hac.trans (hB n)
    exact le_min (by omega) (by exact_mod_cast this)
  · intro hp a ha1 ha2
    exact isStrongProbablePrime_of_prime hp ha1 (by omega)

theorem cBridge_log_sq_le_millerBound1100 (n : ℕ) :
    cBridge * Real.log n ^ 2 ≤ millerBound1100 n := by
  have h := two_mul_log_sq_le_millerBound n
  simp only [millerBound1100, Nat.cast_mul, Nat.cast_ofNat, cBridge]
  linarith

/-- Bach's subgroup bound with constant `1100` in miller-grh's (unit) form, with no hypothesis. -/
theorem millerGrh_bachSubgroupBound : MillerGrh.BachSubgroupBound cBridge :=
  millerGrh_bach_iff_ankeny.2 (bach_cBridge_of_GRH grh)

/-- **A deterministic Miller-type primality test, proved correct with no remaining analytic
hypothesis.** For odd `n > 1`, `millerTest1100 n = true` if and only if `n` is prime. GRH comes
from grh-lean. (For `n = 0, 1` the test returns `true`; they are outside the domain.) -/
theorem millerTest_iff_prime :
    ∀ n : ℕ, Odd n → 1 < n → (millerTest1100 n = true ↔ n.Prime) :=
  fun _ hn h1 => millerTestWith_iff_prime millerGrh_bachSubgroupBound
    cBridge_log_sq_le_millerBound1100 hn h1

/-- The same with GRH as the only hypothesis. -/
theorem millerTest_iff_prime_of_GRH (hGRH : CharSum.DirichletLNonvanishingRightOfHalf) :
    ∀ n : ℕ, Odd n → 1 < n → (millerTest1100 n = true ↔ n.Prime) :=
  fun _ hn h1 => millerTestWith_iff_prime
    (millerGrh_bach_iff_ankeny.2 (bach_cBridge_of_GRH hGRH)) cBridge_log_sq_le_millerBound1100 hn h1

/-- **Miller witnesses below `n`.** Every odd composite `n` has a base `0 < a < n` with
`a ≤ 1100 (log n)²` to which `n` is not a strong probable prime (from miller-grh's
`exists_witness_of_bach`). -/
theorem miller_witness_lt (n : ℕ) (hn : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) ≤ cBridge * Real.log n ^ 2 ∧
      ¬ IsStrongProbablePrime n a :=
  exists_witness_of_bach millerGrh_bachSubgroupBound hn h1 hnp

/-- **The executable primitive-root construction is correct.** `primRoot1100 p` runs package A's
`primRoot` with oracle `Nat.minFac` and the computable scan bound `550 (⌊log₂ p⌋ + 1)² + 1`.
(For `p = 2` every unit has order `1 = p - 1`.) -/
theorem primRoot1100_orderOf (p : ℕ) [Fact p.Prime] :
    orderOf ((primRoot1100 p : ℕ) : ZMod p) = p - 1 := by
  unfold primRoot1100
  apply PrimRoot.primRoot_orderOf Nat.minFac (fun _ _ _ => rfl)
  intro ℓ hℓ
  obtain ⟨a, h2, hle, h0, h1⟩ := PrimRoot.witness_le_of_subgroupBound bachSubgroupBound ℓ hℓ
  refine ⟨a, h2, ?_, h0, h1⟩
  have hr : (a : ℝ) ≤ millerBound1100 p := hle.trans (cBridge_log_sq_le_millerBound1100 p)
  have : a ≤ millerBound1100 p := by exact_mod_cast hr
  unfold primRootScanBound1100
  omega

/-! ### The headline theorems prove the statements of `Statement.lean` -/

theorem statement_millerTestCorrect : Statement.MillerTestCorrect := millerTest_iff_prime
theorem statement_millerWitnessLt : Statement.MillerWitnessLt := miller_witness_lt
theorem statement_millerWitness : Statement.MillerWitness := miller_witness
theorem statement_primRootExecCorrect : Statement.PrimRootExecCorrect :=
  fun p _ => primRoot1100_orderOf p
theorem statement_primRootFinal : Statement.PrimRootFinal := primRoot_final_subgroup
theorem statement_subgroupBoundUnit : Statement.SubgroupBoundUnit := millerGrh_bachSubgroupBound

/-! ### Sanity checks

`#guard` runs the compiled or interpreted code at build time, not the kernel; a false check is a
build error. These are sanity checks only; the theorems above are the guarantee. -/

-- Primes are accepted.
#guard millerTest1100 3 = true
#guard millerTest1100 97 = true
#guard millerTest1100 7919 = true
#guard millerTest1100 65537 = true
#guard millerTest1100 1000003 = true
-- Carmichael numbers are rejected.
#guard millerTest1100 561 = false
#guard millerTest1100 1105 = false
#guard millerTest1100 41041 = false
#guard millerTest1100 825265 = false
-- Strong pseudoprimes to small bases are rejected.
#guard millerTest1100 2047 = false          -- base 2
#guard millerTest1100 1373653 = false       -- bases 2, 3
#guard millerTest1100 3215031751 = false    -- bases 2, 3, 5, 7
-- Odd prime powers are rejected.
#guard millerTest1100 9 = false
#guard millerTest1100 27 = false
#guard millerTest1100 343 = false
#guard millerTest1100 2187 = false
#guard millerTest1100 1194649 = false       -- 1093², a base-2 Fermat pseudoprime
-- Agreement with `Nat.Prime` on all odd numbers from 3 to 1999.
#guard (List.range 999).all fun k =>
  let n := 2 * k + 3
  millerTest1100 n == decide n.Prime
-- The executable primitive root: for every prime p < 2000, `primRoot1100 p` is a unit and
-- `g^((p-1)/ℓ) ≠ 1 (mod p)` for every prime ℓ ∣ p - 1 (the usual primitive-root test).
#guard (List.range 2000).all fun p =>
  !(decide p.Prime) ||
    (primRoot1100 p % p != 0 &&
      (p - 1).primeFactorsList.all fun ℓ => Nat.powMod (primRoot1100 p) ((p - 1) / ℓ) p != 1)

end GrhBachBridge
