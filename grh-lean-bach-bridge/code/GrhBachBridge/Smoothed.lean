-- SPDX-License-Identifier: GPL-3.0-or-later
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl). New file.
-- Uses the vendored DirichletSmoothing library (Apache-2.0, an independent reviewer).
import GrhBachBridge.Final
import GrhBachBridge.Statement
import DirichletSmoothing.ConcreteBridge
import GrhConsequences.PrimRoot.Analytic
import GrhConsequences.Miller.Analytic

/-!
# Package A's smoothed route, with no remaining analytic hypothesis

Package A states its "smoothed" theorems under the hypothesis
`GRH → ∃ C, CharSum.SmoothedPsiBound C` (a uniform bound on the triangularly weighted prime sum
`psi1 χ x = Σ_{n ≤ x} Λ(n) χ(n) (x − n)`). The vendored DirichletSmoothing library (by an
independent reviewer) proves `CharSum.SmoothedPsiBound (32 + 100 / log 2)` from ankeny-grh's
integer-cutoff estimate `Ankeny.norm_bachSum_le` and erdos-985's
`Erdos985.Analytic.bach_principal_of_GRH` (both in the vendored analytic closure, no
`native_decide`), with GRH from grh-lean (`DirichletSmoothing.Integration.packageA_strongBound`).
Here we feed that bound into package A's smoothed-route theorems.

The resulting constants are large: the witness bound is `16 C² (log n)² + 1` with
`C = 32 + 100 / log 2 ≈ 176.3`, that is about `4.97 · 10⁵ (log n)²`, far above the subgroup
route's `(21/5) (log n)²` (and its constant-1100 version). The point is that this second route, through character sums, is now
also free of analytic hypotheses.
-/

namespace GrhBachBridge

open PrimRoot CharSum

/-- The constant of the smoothed bound. -/
noncomputable abbrev cSmooth : ℝ := 32 + 100 / Real.log 2

lemma cSmooth_pos : 0 < cSmooth := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold cSmooth; positivity

/-- **Package A's strong smoothed bound, with no hypothesis** (the vendored instantiation). -/
theorem smoothedPsiBound : SmoothedPsiBound cSmooth :=
  DirichletSmoothing.Integration.packageA_strongBound

/-- The same bound with GRH as the only hypothesis. -/
theorem smoothedPsiBound_of_GRH (hGRH : CharSum.DirichletLNonvanishingRightOfHalf) :
    SmoothedPsiBound cSmooth :=
  DirichletSmoothing.Integration.concrete_of_GRH hGRH

/-- The strong form implies the weak form (the weak form has an extra factor `(1 + log x)² ≥ 1`). -/
theorem smoothedPsiBoundWeak_of_strong {C : ℝ} (hC0 : 0 ≤ C) (h : SmoothedPsiBound C) :
    SmoothedPsiBoundWeak C := by
  intro N _ hN x hx
  obtain ⟨hup, hlow⟩ := h N hN x hx
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxs : 0 ≤ x * Real.sqrt x := by positivity
  have hfac : (1 : ℝ) ≤ (1 + Real.log x) ^ 2 := by nlinarith
  have hbase : 0 ≤ C * (x * Real.sqrt x) * Real.log N := by positivity
  have hmono : C * (x * Real.sqrt x) * Real.log N
      ≤ C * (x * Real.sqrt x) * (1 + Real.log x) ^ 2 * Real.log N := by
    have := mul_le_mul_of_nonneg_left hfac hbase
    nlinarith
  exact ⟨fun χ hχ => (hup χ hχ).trans hmono, le_trans (by linarith) hlow⟩

/-- Package A's weak smoothed bound, with no hypothesis. -/
theorem smoothedPsiBoundWeak : SmoothedPsiBoundWeak cSmooth :=
  smoothedPsiBoundWeak_of_strong cSmooth_pos.le smoothedPsiBound

/-! ### Package A's smoothed-route theorems, hypotheses discharged -/

/-- Package A's `PrimRoot.deterministic_primRoot`, with both hypotheses discharged
(GRH by grh-lean, `GRH → ∃ C, SmoothedPsiBound C` by the vendored bound). -/
theorem deterministic_primRoot_smoothed :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBound C p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls spf (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1) :=
  deterministic_primRoot grh (fun _ => ⟨cSmooth, smoothedPsiBound⟩)

/-- Package A's `PrimRoot.deterministic_primRoot_weak`, with both hypotheses discharged. -/
theorem deterministic_primRoot_smoothed_weak :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBoundWeak C p) : ℕ) : ZMod p) = p - 1 :=
  deterministic_primRoot_weak grh (fun _ => ⟨cSmooth, smoothedPsiBoundWeak⟩)

/-- Package A's `Miller.miller_witness_of_grh_smoothed` (and the conclusion of its bridge theorem
`GrhBridge.miller_witness_grhLean_smoothed`), with the hypothesis discharged. -/
theorem miller_witness_smoothed :
    ∃ C : ℝ, ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 16 * C ^ 2 * Real.log n ^ 2 + 1 ∧
        Miller.IsMillerWitness n (a : ZMod n) :=
  Miller.miller_witness_of_grh_smoothed grh (fun _ => ⟨cSmooth, smoothedPsiBound⟩)

/-! ### The same with the explicit constant `C = 32 + 100 / log 2` -/

/-- Miller witnesses `a ≤ 16 C² (log n)² + 1`, `C = 32 + 100 / log 2`, with no hypothesis. -/
theorem miller_witness_smoothed_explicit (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 16 * cSmooth ^ 2 * Real.log n ^ 2 + 1 ∧
      Miller.IsMillerWitness n (a : ZMod n) :=
  Miller.exists_millerWitness_of_smoothed cSmooth smoothedPsiBound n hn hodd hnp

/-- Package A's subgroup bound from the smoothed hypothesis, with no hypothesis. -/
theorem subgroupBound_smoothed :
    Miller.SubgroupBound (fun n => 16 * cSmooth ^ 2 * Real.log n ^ 2 + 1) :=
  Miller.subgroupBound_of_smoothed cSmooth smoothedPsiBound

/-- **Primitive roots on the smoothed route, with no hypothesis**, in the shape of package A's
final statements: `primRoot Nat.minFac p (bachBound C p)` with `C = 32 + 100 / log 2`, the
scan and oracle-call counts, and the oracle-call accounting with Rudich–Rousseau's machine. -/
theorem primRoot_final_smoothed :
    (∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (bachBound cSmooth p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k)) :=
  ⟨fun p _ => ⟨primRoot_orderOf_of_smoothed cSmooth smoothedPsiBound Nat.minFac (fun _ _ _ => rfl),
      num_scans_le Nat.minFac p, oracleCalls_length_le Nat.minFac _ _⟩,
    RR_factorize_cost_bits rrTheorem1⟩

/-! ### The smoothed-route statements of `Statement.lean` -/

theorem statement_smoothedBound : Statement.SmoothedBound := smoothedPsiBound
theorem statement_millerWitnessSmoothed : Statement.MillerWitnessSmoothed :=
  miller_witness_smoothed_explicit
theorem statement_primRootFinalSmoothed : Statement.PrimRootFinalSmoothed := primRoot_final_smoothed

end GrhBachBridge
