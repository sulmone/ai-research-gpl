-- SPDX-License-Identifier: GPL-3.0-only
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl).
-- `bach_sharp_of_GRH` has the shape of `Ankeny.bach_of_GRH` in conjectures/ankeny-grh/Ankeny/Main.lean
-- of senamakel/conjectures-lean at commit f34a5482921096c7f0a7c40e43aca1dc21987635 (GPL-3.0), with the
-- range `q < 2^17` taken from the kernel-checked certificates of J2Cert; `millerBound215`
-- (Statement.lean) is miller-grh's `millerBoundGRH` (conjectures/miller-grh/Miller/GRH.lean, same
-- commit), restated; modified 2026-11-27. `primRoot215_orderOf` follows `primRoot1100_orderOf`.
import GrhBachBridge.MillerTest
import J2Cert.Data.All
import J2Cert.Final

/-!
# The subgroup bound with ankeny-grh's constant `21/5`, standard axioms only

ankeny-grh proves `BachSubgroupBound (21/5)` from GRH, but its range `q < 2^17` uses eight
`native_decide` calls. `J2Cert` replaces them by kernel-checked certificates
(`J2.closure_top_range`: for `3 ≤ q < 2^17` the units of residue `≤ yOf 21 5 q` generate
`(ZMod q)ˣ`; checked by `decide +kernel`, standard axioms). With ankeny-grh's analytic branch
for `q ≥ 2^17` this gives the constant `21/5` in place of the bridge's `1100`.
-/

namespace GrhBachBridge

open PrimRoot MillerGrh

/-- The sharper constant (ankeny-grh's `cBach`). -/
noncomputable abbrev cSharp : ℝ := 21 / 5

/-- The range `q < 2^17` with constant `21/5`, from the kernel-checked certificates. No GRH is
used here. -/
theorem bach_small_sharp (q : ℕ) [NeZero q] (hq : q < 2 ^ 17) (H : Subgroup (ZMod q)ˣ)
    (hH : H ≠ ⊤) :
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ cSharp * Real.log q ^ 2 :=
  J2.bach_of_closure q (fun h3 => J2.closure_top_range q h3 (by simpa using hq)) H hH

/-- **The subgroup bound from GRH, constant `21/5`, standard axioms only** (unit form, ankeny-grh's
predicate). -/
theorem bach_sharp_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    Ankeny.BachSubgroupBound cSharp := by
  intro q _ H hH
  by_cases hq : q < 2 ^ 17
  · exact bach_small_sharp q hq H hH
  · exact Ankeny.bach_of_numericOK hGRH q (Ankeny.numericOK_of_ge q (not_lt.1 hq)) H hH

/-- The analytic step of package A with constant `21/5`. -/
theorem bachFromGRH_sharp : Miller.BachFromGRH cSharp :=
  fun hGRH => ours_of_ankeny (bach_sharp_of_GRH hGRH)

/-- **The subgroup bound with constant `21/5`, no hypothesis** (package A's weak form). -/
theorem bachSubgroupBound_sharp : Miller.BachSubgroupBound cSharp := bachFromGRH_sharp grh

/-- The coprime form, no hypothesis. -/
theorem bachSubgroupBoundCoprime_sharp : Miller.BachSubgroupBoundCoprime cSharp :=
  coprime_of_ankeny (bach_sharp_of_GRH grh)

/-- Ankeny's (unit) form with constant `21/5`, no hypothesis. -/
theorem ankenyBach_sharp : Ankeny.BachSubgroupBound cSharp := bach_sharp_of_GRH grh

/-- **Final theorem with constant `21/5`, no hypothesis** (same statement as
`primRoot_final_subgroup` with `cBridge = 1100` replaced by `21/5`). -/
theorem primRoot_final_subgroup_sharp :
    (∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (subgroupScanBound cSharp p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k)) :=
  ⟨fun p _ => deterministic_primRoot_subgroup grh bachFromGRH_sharp p Nat.minFac
      (fun _ _ _ => rfl),
    RR_factorize_cost_bits rrTheorem1⟩

/-- **Miller witness theorem with constant `21/5`, no hypothesis.** -/
theorem miller_witness_sharp (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ cSharp * Real.log n ^ 2 ∧ Miller.IsMillerWitness n (a : ZMod n) :=
  Miller.exists_small_millerWitness bachSubgroupBound_sharp n hn hodd hnp

/-! ### The Miller test with constant `21/5` -/

theorem cSharp_log_sq_le_millerBound215 (n : ℕ) :
    cSharp * Real.log n ^ 2 ≤ millerBound215 n := by
  have h := two_mul_log_sq_le_millerBound n
  have h0 := sq_nonneg (Real.log n)
  simp only [millerBound215, Nat.cast_mul, Nat.cast_ofNat, cSharp]
  linarith

/-- Miller-grh's unit form of Bach's bound with constant `21/5`, no hypothesis. -/
theorem millerGrh_bachSubgroupBound_sharp : MillerGrh.BachSubgroupBound cSharp :=
  millerGrh_bach_iff_ankeny.2 ankenyBach_sharp

/-- **The deterministic Miller test with `3 (⌊log₂ n⌋ + 1)²` bases is correct**, no hypothesis. -/
theorem millerTest215_iff_prime :
    ∀ n : ℕ, Odd n → 1 < n → (millerTest215 n = true ↔ n.Prime) :=
  fun _ hn h1 => millerTestWith_iff_prime millerGrh_bachSubgroupBound_sharp
    cSharp_log_sq_le_millerBound215 hn h1

/-- Miller witnesses below `n` with `a ≤ (21/5) (log n)²`, no hypothesis. -/
theorem miller_witness_lt_sharp (n : ℕ) (hn : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) ≤ cSharp * Real.log n ^ 2 ∧
      ¬ IsStrongProbablePrime n a :=
  exists_witness_of_bach millerGrh_bachSubgroupBound_sharp hn h1 hnp

theorem primRoot215_orderOf (p : ℕ) [Fact p.Prime] :
    orderOf ((primRoot215 p : ℕ) : ZMod p) = p - 1 := by
  unfold primRoot215 primRootScanBound215
  apply PrimRoot.primRoot_orderOf Nat.minFac (fun _ _ _ => rfl)
  intro ℓ hℓ
  obtain ⟨a, h2, hle, h0, h1⟩ := PrimRoot.witness_le_of_subgroupBound bachSubgroupBound_sharp ℓ hℓ
  refine ⟨a, h2, ?_, h0, h1⟩
  have hr : (a : ℝ) ≤ millerBound215 p := hle.trans (cSharp_log_sq_le_millerBound215 p)
  have : a ≤ millerBound215 p := by exact_mod_cast hr
  omega

/-! ### The theorems prove the statements of `Statement.lean` -/

theorem statement_millerTestCorrectSharp : Statement.MillerTestCorrectSharp :=
  millerTest215_iff_prime
theorem statement_millerWitnessLtSharp : Statement.MillerWitnessLtSharp := miller_witness_lt_sharp
theorem statement_millerWitnessSharp : Statement.MillerWitnessSharp := miller_witness_sharp
theorem statement_primRootExecCorrectSharp : Statement.PrimRootExecCorrectSharp :=
  fun p _ => primRoot215_orderOf p
theorem statement_primRootFinalSharp : Statement.PrimRootFinalSharp := primRoot_final_subgroup_sharp
theorem statement_subgroupBoundUnitSharp : Statement.SubgroupBoundUnitSharp :=
  millerGrh_bachSubgroupBound_sharp
theorem statement_subgroupBoundSharp : Statement.SubgroupBoundSharp := bachSubgroupBound_sharp
theorem statement_subgroupBoundCoprimeSharp : Statement.SubgroupBoundCoprimeSharp :=
  bachSubgroupBoundCoprime_sharp

/-! ### Sanity checks (compiled code, not the kernel; the theorems above are the guarantee) -/

#guard millerTest215 2147483647 = true
#guard millerTest215 1000003 = true
#guard millerTest215 561 = false
#guard millerTest215 41041 = false
#guard millerTest215 3215031751 = false
#guard millerTest215 (1093 ^ 2) = false
#guard (List.range 999).all fun k =>
  let n := 2 * k + 3
  millerTest215 n == decide n.Prime
#guard millerBound215 (2 ^ 64 - 1) = 12288
#guard millerBound1100 (2 ^ 64 - 1) = 2252800
-- `primRoot215 p` passes the primitive-root test for every prime `p < 2000` (as for primRoot1100).
#guard (List.range 2000).all fun p =>
  !(decide p.Prime) ||
    (primRoot215 p % p != 0 &&
      (p - 1).primeFactorsList.all fun ℓ => Nat.powMod (primRoot215 p) ((p - 1) / ℓ) p != 1)

end GrhBachBridge
