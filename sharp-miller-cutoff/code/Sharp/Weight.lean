-- SPDX-License-Identifier: GPL-3.0-only
import Sharp.Hadamard

/-! Compare the triangular kernel with the Hadamard difference at 2.
For high real parts the reciprocal norm has a good constant. Lower real
parts supply a power saving once the factor from the explicit formula is restored. -/
namespace Sharp
open Complex QuasiRH Erdos985.Analytic

theorem geometry {ρ : ℂ} (hs : InStrip ρ) (k : ℝ) (hk : 4/9 ≤ k)
    (hβ : 2 - ρ.re ≤ 3*k*ρ.re) : 1 / ‖ρ*(ρ+1)‖ ≤ k * D ρ := by
  obtain ⟨hl, hu⟩ := hs
  let b := ρ.re
  let A := 2-b
  let C := 1+b
  let v := ρ.im^2
  have hv : 0 ≤ v := sq_nonneg _
  have hb : 0 < b := by dsimp [b]; linarith
  have hA : 1 ≤ A := by dsimp [A,b]; linarith
  have hC : 1 ≤ C := by dsimp [C,b]; linarith
  have hAC := one_le_mul_of_one_le_of_one_le hA hC
  have hδ : (A-C)^2 ≤ 9/16 := by
    have hh : -(3/4) ≤ A-C := by dsimp [A,C,b]; linarith
    have hi : A-C ≤ 3/4 := by dsimp [A,C,b]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hh)]
  have hAC' : 2 ≤ A*C := by
    dsimp [A,C,b]
    nlinarith [mul_nonneg hb.le (show 0 ≤ 1 - ρ.re by linarith)]
  have hNorm : v + b*C ≤ ‖ρ*(ρ+1)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [norm_mul, mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, one_re, one_im, add_zero]
    dsimp [b,C,v]
    nlinarith only [sq_nonneg ρ.im]
  have hE : D ρ = (3*(v+A*C)) / ((v+A^2)*(v+C^2)) := by
    have hx : D ρ = A/(v+A^2) + C/(v+C^2) := by
      norm_num [D, A,C,v,b, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring_nf
    rw [hx]
    have hsum : A + C = 3 := by dsimp [A,C]; ring
    have hA0 : 0 < v+A^2 := by positivity
    have hC0 : 0 < v+C^2 := by positivity
    field_simp
    linear_combination (v+A*C)*hsum
  have hpoly : (v+A^2)*(v+C^2) ≤ (v+A*C)*(4/3*v+A*C) := by
    nlinarith only [mul_nonneg (show 0 ≤ A*C/3-(A-C)^2 by linarith) hv, sq_nonneg v]
  have hsmall : 4/3*v+A*C ≤ 3*k*(v+b*C) := by
    change A ≤ 3*k*b at hβ
    nlinarith only [mul_le_mul_of_nonneg_right hβ (by linarith : 0 ≤ C),
      mul_nonneg (show 0 ≤ 3*k-4/3 by linarith) hv]
  have hvb : 0 < v+b*C := by positivity
  have hd : 0 < (v+A^2)*(v+C^2) := by positivity
  rw [hE, ← mul_div_assoc]
  apply (div_le_div_iff₀ (hvb.trans_le hNorm) hd).2
  rw [one_mul]
  calc _ ≤ (v+A*C)*(4/3*v+A*C) := hpoly
    _ ≤ (v+A*C)*(3*k*(v+b*C)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = k*(3*(v+A*C))*(v+b*C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hNorm (by positivity)

theorem weighted {ρ : ℂ} (hs : InStrip ρ) (y : ℕ) (hy : 12 ≤ y) :
    ((y:ℝ)^(8*ρ.re) + 7) * (1 / ‖ρ*(ρ+1)‖) ≤ (89/200 * (y:ℝ)^7) * D ρ := by
  obtain ⟨hl, hu⟩ := hs
  have hbig : (12:ℝ) ≤ y := by exact_mod_cast hy
  have h1 : (1:ℝ) ≤ y := by linarith
  have h5 := geometry ⟨hl,hu⟩ 5 (by norm_num) (by linarith)
  have hd : 0 ≤ D ρ := by linarith [show 0 ≤ 1 / ‖ρ*(ρ+1)‖ by positivity]
  have leading : (y:ℝ)^(8*ρ.re) * (1 / ‖ρ*(ρ+1)‖) ≤ (4/9 * (y:ℝ)^7) * D ρ := by
    by_cases high : 6/7 ≤ ρ.re
    · have hw := geometry ⟨hl,hu⟩ (4/9) (by norm_num) (by linarith)
      have hp := Real.rpow_le_rpow_of_exponent_le h1 (show 8*ρ.re ≤ 7 by linarith)
      rw [show (7:ℝ) = (7:ℕ) by norm_num, Real.rpow_natCast] at hp
      nlinarith only [mul_le_mul hp hw (by positivity) (by positivity)]
    by_cases low : ρ.re ≤ 3/4
    · have hp := Real.rpow_le_rpow_of_exponent_le h1 (show 8*ρ.re ≤ 6 by linarith)
      rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.rpow_natCast] at hp
      have hy7 : 5*(y:ℝ)^6 ≤ 4/9*(y:ℝ)^7 := by
        nlinarith only [mul_nonneg (show 0 ≤ 4/9*(y:ℝ)-5 by linarith) (pow_nonneg (Nat.cast_nonneg y) 6)]
      nlinarith only [mul_le_mul hp h5 (by positivity) (by positivity), mul_le_mul_of_nonneg_right hy7 hd]
    · have hw := geometry ⟨hl,hu⟩ (5/9) (by norm_num) (by linarith)
      have hp := Real.rpow_le_rpow_of_exponent_le h1 (show 8*ρ.re ≤ 48/7 by linarith)
      have frac : (5/4:ℝ) ≤ (y:ℝ)^(1/7:ℝ) := by
        calc (5/4:ℝ) = ((5/4:ℝ)^7)^(1/7:ℝ) := by
               rw [← Real.rpow_natCast_mul (by norm_num)]; norm_num
             _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have eq : (y:ℝ)^(48/7:ℝ) * (y:ℝ)^(1/7:ℝ) = (y:ℝ)^7 := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      have sc := mul_le_mul_of_nonneg_left frac (show 0 ≤ (y:ℝ)^(48/7:ℝ) by positivity)
      rw [eq] at sc
      have hp' : (y:ℝ)^(8*ρ.re) ≤ (4/5)*(y:ℝ)^7 := by linarith
      nlinarith only [mul_le_mul hp' hw (by positivity) (by positivity)]
  have hn : 35 ≤ ((y:ℝ)^7)/1800 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) hbig 7
    linarith
  nlinarith only [leading, h5, mul_le_mul_of_nonneg_right hn hd]

end Sharp
