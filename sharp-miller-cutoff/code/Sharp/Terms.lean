-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted 2026-11-28 from erdos-985 ExplicitFormula/Bounds/ZeroTerm.
import Sharp.Weight
import Erdos985.Analytic.ExplicitFormula.Bounds.ZeroTerm

namespace Sharp

open Complex Erdos985.Analytic QuasiRH

theorem raw_term (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hs : InStrip ρ) :
    ‖zeroTerm x ρ‖ ≤ ((x : ℝ)^ρ.re + 7) / ‖ρ * (ρ + 1)‖ := by
  obtain ⟨hl, hu⟩ := hs
  have h0 : ρ ≠ 0 := by rintro rfl; norm_num at hl
  have h1 : ρ + 1 ≠ 0 := fun h => by
    have he := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at he
    linarith
  have h1' : 1 + ρ ≠ 0 := by rwa [add_comm]
  have h2 : 2 - ρ ≠ 0 := fun h => by
    have he := congrArg Complex.re h
    norm_num at he
    linarith
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hid : zeroTerm x ρ = 2 / (ρ * (2 - ρ)) - (3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))
      - (x : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
    unfold zeroTerm
    rw [cpow_neg_one]
    field_simp
    ring
  have hratio : ‖ρ + 1‖ ≤ 2 * ‖2 - ρ‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq (2 - ρ)]
    simp [normSq_apply];
      nlinarith [sq_nonneg ρ.im, mul_nonneg (show 0 ≤ 1 - ρ.re by linarith)
        (show 0 ≤ 5 - ρ.re by linarith)]
  have hratio' : ‖ρ‖ ≤ ‖2 - ρ‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    norm_num [normSq_apply]; linarith
  have hp : 0 < ‖ρ * (ρ + 1)‖ := norm_pos_iff.mpr (mul_ne_zero h0 h1)
  have ha := norm_pos_iff.mpr h0
  have hb := norm_pos_iff.mpr h1
  have hc := norm_pos_iff.mpr h2
  have t1 : ‖2 / (ρ * (2 - ρ))‖ ≤ 4 / ‖ρ * (ρ + 1)‖ := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    apply (div_le_div_iff₀ (mul_pos ha hc) (mul_pos ha hb)).2
    nlinarith only [mul_le_mul_of_nonneg_left hratio ha.le]
  have t2 : ‖(3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))‖ ≤ (3 / x) / ‖ρ * (ρ + 1)‖ := by
    rw [norm_div, norm_div, norm_mul, norm_mul, add_comm 1 ρ]
    simp only [Complex.norm_ofNat, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hb)
      (mul_le_mul_of_nonneg_right hratio' hb.le)
  have t3 : ‖(x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ ≤ (x : ℝ)^ρ.re / ‖ρ * (ρ + 1)‖ := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]

  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h3x : 3 / (x : ℝ) ≤ 3 := (div_le_iff₀ (by linarith)).2 (by linarith)
  rw [hid]
  calc _ ≤ ‖2 / (ρ * (2 - ρ)) - (3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))‖
           + ‖(x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ := norm_sub_le _ _
    _ ≤ (‖2 / (ρ * (2 - ρ))‖ + ‖(3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))‖)
           + ‖(x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 4 / ‖ρ * (ρ + 1)‖ + (3 / x) / ‖ρ * (ρ + 1)‖
           + (x : ℝ)^ρ.re / ‖ρ * (ρ + 1)‖ := add_le_add (add_le_add t1 t2) t3
    _ ≤ _ := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hp.le

private theorem term_at_power (y : ℕ) (hy : 12 ≤ y) {z : ℂ} (hs : InStrip z) :
    ‖zeroTerm (y^8) z‖ ≤ ((y:ℝ)^(8*z.re)+7) * (1 / ‖z*(z+1)‖) := by
  have h := raw_term (y^8) (show 0 < y^8 by positivity) hs
  push_cast at h
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg y)] at h
  simpa [div_eq_mul_inv] using h

/-- The member of a reflected pair in the left half contributes at most one two-hundredth. -/
private theorem term_small (y : ℕ) (hy : 12 ≤ y) {z : ℂ} (hs : InStrip z) (hz : z.re ≤ 1/2) :
    ‖zeroTerm (y^8) z‖ ≤ (1/200*(y:ℝ)^7)*D z := by
  have hw := geometry hs 5 (by norm_num) (by linarith [hs.1])
  have h12 : (12:ℝ) ≤ y := by exact_mod_cast hy
  have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ y) (show 8*z.re ≤ 4 by linarith)
  rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast] at hp
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) h12 4
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) h12 3
  have hn : ((y:ℝ)^4+7)*5 ≤ 1/200*(y:ℝ)^7 := by
    nlinarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ (y:ℝ)^4 by positivity), h4]
  have hd : 0 ≤ D z := by linarith [show 0 ≤ 1/‖z*(z+1)‖ by positivity]
  calc _ ≤ _ := term_at_power y hy hs
       _ ≤ ((y:ℝ)^4+7)*(5*D z) := mul_le_mul (by linarith) hw (by positivity) (by positivity)
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hn hd]

theorem pair_terms (y : ℕ) (hy : 12 ≤ y) {z : ℂ} (hs : InStrip z) :
    ‖zeroTerm (y^8) z‖ + ‖zeroTerm (y^8) (1-z)‖ ≤ (9/20*(y:ℝ)^7)*D z := by
  have hr : InStrip (1-z) := by
    obtain ⟨hl,hu⟩ := hs
    constructor <;> simp only [sub_re,one_re] <;> linarith
  have hD : D (1-z) = D z := by
    unfold D
    rw [show (2:ℂ)-(1-z) = -(1-2-z) by ring, show (1:ℂ)-2-(1-z) = -(2-z) by ring]
    simp only [one_div, inv_neg, neg_re]
    ring
  have bound (w : ℂ) (hw : InStrip w) := (term_at_power y hy hw).trans (weighted hw y hy)
  by_cases low : z.re ≤ 1/2
  · have hrb := bound _ hr
    rw [hD] at hrb
    linarith [term_small y hy hs low]
  · have hrb := term_small y hy hr (by simp only [sub_re,one_re]; linarith)
    rw [hD] at hrb
    linarith [bound _ hs]

end Sharp
