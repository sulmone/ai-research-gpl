-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted 2026-11-28 from the erdos-985 StepA and Principal/Bounds/Xi.
import Erdos985.Analytic.ExplicitFormula.StepA
import Erdos985.Analytic.Principal.Bounds.Xi

namespace QuasiRH

open Complex Erdos985.Analytic

def DirichletSevenEighths : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
      DirichletCharacter.LFunction χ s ≠ 0

def InStrip (ρ : ℂ) : Prop := 1 / 8 ≤ ρ.re ∧ ρ.re ≤ 7 / 8

private theorem reflected_strip {ρ : ℂ} (h : ρ.re ≤ 7 / 8)
    (hi : (1 - ρ).re ≤ 7 / 8) : InStrip ρ := by
  simp only [sub_re, one_re] at hi
  exact ⟨by linarith, h⟩

theorem completed_strip (h : DirichletSevenEighths) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hc : χ ≠ 1)
    {ρ : ℂ} (hz : χ.completedLFunction ρ = 0) : InStrip ρ := by
  have upper (ψ : DirichletCharacter ℂ q) (hn : ψ ≠ 1) (s : ℂ)
      (hs : ψ.completedLFunction s = 0) : s.re ≤ 7 / 8 := by
    apply le_of_not_gt
    intro hh
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hh
    exact h ψ hh (fun hh => hn hh.1) (LFunction_eq_zero_of_completed hs0 hs)
  apply reflected_strip (upper χ hc ρ hz)
  exact upper χ⁻¹ (by simpa using hc) _ (completedLFunction_inv_eq_zero hp (by simpa using hz))

theorem xi_strip (h : DirichletSevenEighths) {ρ : ℂ} (hz : xiZeta ρ = 0) : InStrip ρ := by
  have upper (s : ℂ) (hs : xiZeta s = 0) : s.re ≤ 7 / 8 := by
    apply le_of_not_gt
    intro hh
    have h0 : s ≠ 0 := by rintro rfl; norm_num at hh
    have h1 : s ≠ 1 := by rintro rfl; rw [PrincipalAux.xiZeta_one] at hs; norm_num at hs
    rw [xiZeta_eq h0 h1] at hs
    have hc := (mul_eq_zero.mp hs).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    have hn := h (1 : DirichletCharacter ℂ 1) hh (fun he => h1 he.2)
    rw [DirichletCharacter.LFunction_modOne_eq] at hn
    exact hn (by rw [riemannZeta_def_of_ne_zero h0, hc, zero_div])
  apply reflected_strip (upper ρ hz)
  exact upper _ (by rwa [PrincipalAux.xiZeta_one_sub])

-- Compare the squares of the two norms separately. This keeps the denominator
-- positive even for a real zero on either boundary.
theorem kernel_weight {ρ : ℂ} (hs : InStrip ρ) :
    1 / ‖ρ * (ρ + 1)‖ ≤ 8 / (1 + ρ.im ^ 2) := by
  obtain ⟨hl, hu⟩ := hs
  have h₁ : 1 + ρ.im ^ 2 ≤ 64 * ‖ρ‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    nlinarith [mul_nonneg (show 0 ≤ ρ.re - 1/8 by linarith)
      (show 0 ≤ ρ.re + 1/8 by linarith), sq_nonneg ρ.im]
  have h₂ : 1 + ρ.im ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith [sq_nonneg ρ.re]
  have hsquares := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hlarge : 1 + ρ.im ^ 2 ≤ 8 * ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hsquares]
  have hpos : 0 < ‖ρ * (ρ + 1)‖ := by nlinarith [sq_nonneg ρ.im]
  exact (div_le_div_iff₀ hpos (by positivity)).2 (by linarith)

private theorem lorentz_lower (a t : ℝ) (hl : 5 / 8 ≤ a) (hu : a ≤ 11 / 8) :
    1 / (4 * (1 + t ^ 2)) ≤ a / (a ^ 2 + t ^ 2) := by
  have ha : 0 < a := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (show 0 ≤ 4 - a by linarith) ha.le,
    mul_nonneg (show 0 ≤ 4*a - 1 by linarith) (sq_nonneg t)]

theorem hadamard_weight {ρ : ℂ} (hs : InStrip ρ) :
    1 / ‖ρ * (ρ + 1)‖ ≤ 16 * ((1 / ((3/2 : ℂ) - ρ)).re -
      (1 / ((1 : ℂ) - 3/2 - ρ)).re) := by
  have hw := kernel_weight hs
  obtain ⟨hl, hu⟩ := hs
  have ha := lorentz_lower (3/2 - ρ.re) ρ.im (by linarith) (by linarith)
  have hb := lorentz_lower (1/2 + ρ.re) ρ.im (by linarith) (by linarith)
  have e : (1 / ((3/2 : ℂ) - ρ)).re - (1 / ((1 : ℂ) - 3/2 - ρ)).re =
      (3/2 - ρ.re) / ((3/2 - ρ.re)^2 + ρ.im^2) +
      (1/2 + ρ.re) / ((1/2 + ρ.re)^2 + ρ.im^2) := by
    norm_num [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring_nf
  rw [e]
  have hid : 8 / (1 + ρ.im^2) = 32 * (1 / (4 * (1 + ρ.im^2))) := by
    field_simp; ring
  linarith

theorem xi_weight {ρ : ℂ} (hs : InStrip ρ) :
    1 / ‖ρ * (ρ + 1)‖ ≤ 8 * (1 / (1 - ρ) + 1 / ρ).re := by
  have hw := kernel_weight hs
  obtain ⟨hl, hu⟩ := hs
  have cmp (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) :
      a / (1 + ρ.im^2) ≤ a / (a^2 + ρ.im^2) := by
    apply div_le_div_of_nonneg_left h0.le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1 + a by linarith)]
  have ha := cmp ρ.re (by linarith) (by linarith)
  have hb := cmp (1 - ρ.re) (by linarith) (by linarith)
  have e : (1 / (1 - ρ) + 1 / ρ).re =
      (1 - ρ.re) / ((1 - ρ.re)^2 + ρ.im^2) + ρ.re / (ρ.re^2 + ρ.im^2) := by
    simp [Complex.normSq_apply, div_eq_mul_inv]; ring_nf
  have hid : 8 / (1 + ρ.im^2) =
      8 * (ρ.re / (1 + ρ.im^2) + (1 - ρ.re) / (1 + ρ.im^2)) := by ring
  rw [e]
  linarith

end QuasiRH
