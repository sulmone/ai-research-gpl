-- SPDX-License-Identifier: GPL-3.0-only
-- Modified 2026-11-28 from erdos-985 ExplicitFormula/ZeroSum and Principal/Bounds/Xi.
-- Retain the two different real parts at the reflected arguments.
import QuasiRH.Geometry
import Erdos985.Analytic.ExplicitFormula.ZeroSum

namespace QuasiRH

open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux
open scoped Classical

variable {N : ℕ} [NeZero N]

theorem zeroSum_le (h : DirichletSevenEighths) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
          / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) ∧
    ∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
          / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖
      ≤ 16 * (Real.log N + 5 / 3) := by
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  obtain ⟨-, b, H⟩ := hadamard_logDeriv (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)
  set f := DirichletCharacter.completedLFunction χ with hf
  set fi := DirichletCharacter.completedLFunction χ⁻¹ with hfi
  set x : ℝ := 3 / 2 with hx
  have hs0 : f x ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [hx]; norm_num)
  have hsi : fi x ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi)
      (by simp [hx]; norm_num)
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
  have hB := ZeroSumAux.re_logDeriv_completed_three_halves_le hχ
  have hBi := ZeroSumAux.re_logDeriv_completed_three_halves_le hχi
  have hx' : ((x : ℝ) : ℂ) = 3 / 2 := by simp [hx]
  rw [hx'] at hrsum
  -- comparison
  have hcmp : ∀ ρ : {ρ : ℂ // f ρ = 0},
      (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ ≤ 16 * r ρ := by
    intro ρ
    have hw := hadamard_weight (completed_strip h hprim hχ ρ.2)
    simp only [r, hm, hx']
    rw [div_eq_mul_one_div]
    have hc := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (analyticOrderNatAt f ρ) (α := ℝ))
    nlinarith only [hc]
  have hnn : ∀ ρ : {ρ : ℂ // f ρ = 0},
      0 ≤ (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ :=
    fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hsum4 := hrsum.mul_left 16
  have hS : Summable (fun ρ : {ρ : ℂ // f ρ = 0} =>
      (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) :=
    Summable.of_nonneg_of_le hnn hcmp hsum4.summable
  refine ⟨hS, ?_⟩
  have hle := hS.tsum_le_tsum hcmp hsum4.summable
  rw [hsum4.tsum_eq] at hle
  have hpi := ZeroSumAux.log_pi_gt
  linarith

theorem zeroSum_zeta_le (h : DirichletSevenEighths) :
    Summable (fun ρ : {ρ : ℂ // xiZeta ρ = 0} =>
        (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) ∧
    ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖
      ≤ 8 / 20 := by
  have hx0 : xiZeta 0 ≠ 0 := by rw [xiZeta_zero]; norm_num
  have hx1 : xiZeta 1 ≠ 0 := by rw [xiZeta_one]; norm_num
  obtain ⟨-, b, H⟩ := hadamard_logDeriv differentiable_xiZeta hx0 xiZeta_growth
  obtain ⟨-, e0⟩ := H 0 hx0
  obtain ⟨s1, e1⟩ := H 1 hx1
  have hz : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      (analyticOrderNatAt xiZeta ρ : ℂ) * (1 / (0 - (ρ : ℂ)) + 1 / ρ) = 0 := by
    intro ρ; simp
  simp only [hz, tsum_zero, add_zero, deriv_xiZeta_zero, xiZeta_zero, div_one] at e0
  rw [deriv_xiZeta_one, xiZeta_one, div_one] at e1
  set T := ∑' ρ : {ρ : ℂ // xiZeta ρ = 0},
    (analyticOrderNatAt xiZeta ρ : ℂ) * (1 / (1 - (ρ : ℂ)) + 1 / ρ) with hT
  have hTv : T = 2 * completedRiemannZeta₀ 1 := by
    have h01 : completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
      rw [← completedRiemannZeta₀_one_sub]; norm_num
    rw [h01] at e0
    linear_combination e0 - e1
  have hre := Complex.reCLM.hasSum s1.hasSum
  rw [← hT, hTv] at hre
  simp only [Complex.reCLM_apply, re_two_completedRiemannZeta₀_one] at hre
  have hcmp : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ ≤
        8 * ((analyticOrderNatAt xiZeta ρ : ℂ) * (1 / (1 - (ρ : ℂ)) + 1 / ρ)).re := by
    intro ρ
    have hw := xi_weight (xi_strip h ρ.2)
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    rw [div_eq_mul_one_div]
    nlinarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (analyticOrderNatAt xiZeta ρ) (α := ℝ))]
  have hnn : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      0 ≤ (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ :=
    fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hh := hre.mul_left 8
  have hS := Summable.of_nonneg_of_le hnn hcmp hh.summable
  refine ⟨hS, ?_⟩
  have hle := hS.tsum_le_tsum hcmp hh.summable
  rw [hh.tsum_eq] at hle
  linarith [two_add_gamma_sub_log_lt]

end QuasiRH
