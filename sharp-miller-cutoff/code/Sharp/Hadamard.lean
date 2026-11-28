-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted from QuasiRH.ZeroSum and Erdos985.Analytic.ExplicitFormula.ZeroSum.Bounds.
import QuasiRH.ZeroSum
import Erdos985.Analytic.ExplicitFormula
import Erdos985.Analytic.Principal

namespace Sharp
open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux
open scoped Classical

noncomputable def D (ρ : ℂ) : ℝ := (1 / (2 - ρ)).re - (1 / (1 - 2 - ρ)).re

private theorem completed_two {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    (deriv (DirichletCharacter.completedLFunction χ) 2 /
      DirichletCharacter.completedLFunction χ 2).re ≤ 1/16 := by
  have he := logDeriv_LFunction_eq hχ (s := 2) (by norm_num)
  rw [eq_sub_iff_add_eq] at he
  rw [← he, add_re]
  have hL := (re_le_norm _).trans (norm_logDeriv_LFunction_two_le χ)
  have hpi := ZeroSumAux.log_pi_gt
  have hγ := DigammaAux.eulerMascheroniConstant_gt
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  have hd := digamma_apply_add_one (1/2) (by
    intro n hn
    have hh := congrArg Complex.re hn
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [digamma_one_half, hlog] at hd
  have hD := congrArg Complex.re hd
  norm_num at hD
  rw [hlog, Complex.ofReal_re] at hD
  unfold gammaLogDeriv parity
  split_ifs <;> norm_num [digamma_one] <;> linarith [Real.log_two_gt_d9]

/-- Subtract the two Hadamard identities and evaluate the derivatives at 2
using the functional equation. Each term carries its analytic multiplicity. -/
theorem sum_D {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    let F := χ.completedLFunction
    let term := fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F ρ : ℝ) * D ρ
    Summable term ∧ ∑' ρ, term ρ ≤ Real.log N + 1/8 := by
  dsimp only
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  obtain ⟨-, b, H⟩ := hadamard_logDeriv (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)
  set f := DirichletCharacter.completedLFunction χ with hf
  set fi := DirichletCharacter.completedLFunction χ⁻¹ with hfi
  set x : ℝ := 2 with hx
  have hs0 : f x ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [hx])
  have hsi : fi x ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi)
      (by simp [hx])
  have hs1 : f (1 - x) ≠ 0 := fun h => hsi (completedLFunction_inv_eq_zero hprim h)
  obtain ⟨sA, eA⟩ := H x hs0
  obtain ⟨sB, eB⟩ := H (1 - x) hs1
  set m : {ρ : ℂ // f ρ = 0} → ℕ := fun ρ => analyticOrderNatAt f ρ with hm
  let r (ρ : {ρ : ℂ // f ρ = 0}) : ℝ := (m ρ : ℝ) *
    ((1 / ((x : ℂ) - ρ)).re - (1 / ((1 : ℂ) - x - ρ)).re)
  have hrsum := Complex.reCLM.hasSum (sA.hasSum.sub sB.hasSum)
  have hterm : ∀ ρ : {ρ : ℂ // f ρ = 0},
      Complex.reCLM ((analyticOrderNatAt f ρ : ℂ) * (1 / ((x : ℂ) - ρ) + 1 / ρ)
        - (analyticOrderNatAt f ρ : ℂ) * (1 / ((1 : ℂ) - x - ρ) + 1 / ρ)) = r ρ := by
    intro ρ
    simp only [Complex.reCLM_apply, sub_re, mul_re, add_re, natCast_re, natCast_im,
      zero_mul, sub_zero, r, hm]
    ring
  simp only [hterm] at hrsum
  -- evaluate the sum
  have hval : Complex.reCLM (∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / ((x : ℂ) - ρ) + 1 / ρ)
      - ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / ((1 : ℂ) - x - ρ) + 1 / ρ))
      = (deriv f x / f x).re + Real.log N + (deriv fi x / fi x).re := by
    have hFE := ZeroSumAux.logDeriv_functional_equation hprim hχ (s := x) hsi
    have e : ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / ((x : ℂ) - ρ) + 1 / ρ)
      - ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / ((1 : ℂ) - x - ρ) + 1 / ρ)
        = deriv f x / f x + (Real.log N + deriv fi x / fi x) := by
      rw [← hFE, eA, eB]; ring
    rw [e]
    simp only [Complex.reCLM_apply, add_re, ofReal_re]
    ring
  rw [hval] at hrsum
  change HasSum (fun ρ : {ρ : ℂ // f ρ = 0} => (m ρ : ℝ) * D ρ) _ at hrsum
  refine ⟨hrsum.summable, ?_⟩
  rw [hrsum.tsum_eq]
  have hB := completed_two hχ
  have hBi := completed_two hχi
  change (deriv f 2 / f 2).re + Real.log N + (deriv fi 2 / fi 2).re ≤ _
  linarith

end Sharp
