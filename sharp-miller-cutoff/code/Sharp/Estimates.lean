-- SPDX-License-Identifier: GPL-3.0-only
-- Explicit-formula remainder and principal estimate adapted from QuasiRH.Estimates.
import Sharp.Terms
import Sharp.Reflection

namespace Sharp
open Complex ArithmeticFunction Erdos985 Erdos985.Analytic QuasiRH
open scoped Classical

noncomputable def mass {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℕ) (z : Zeros χ) : ℝ :=
  (analyticOrderNatAt χ.completedLFunction (z:ℂ) : ℝ) * ‖zeroTerm x z‖

private theorem formula_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℕ) (hx : 1 ≤ x) (hs : Summable (mass χ x)) :
    ‖bachSum χ x‖ ≤ (∑' z, mass χ x z) + (Real.log x + 1.6) := by
  set Λc := DirichletCharacter.completedLFunction χ
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hZnorm : ‖∑' ρ : {ρ : ℂ // Λc ρ = 0}, (analyticOrderNatAt Λc ρ : ℂ) * zeroTerm x ρ‖
      ≤ ∑' z, mass χ x z := by
    have he (z : Zeros χ) : ‖(analyticOrderNatAt Λc (z:ℂ) : ℂ) * zeroTerm x z‖ = mass χ x z := by
      rw [norm_mul, Complex.norm_natCast]; rfl
    have hs' : Summable fun z : Zeros χ => ‖(analyticOrderNatAt Λc (z:ℂ) : ℂ) * zeroTerm x z‖ := by
      simpa only [he] using hs
    simpa only [he] using norm_tsum_le_tsum_norm hs'
  have hG := norm_gammaPart_le χ x hx
  have hL := norm_logDeriv_LFunction_two_le χ
  have hfac : ‖(1 - 1 / (x : ℂ))‖ ≤ 1 := by
    have : (1 - 1 / (x : ℂ)) = ((1 - 1 / (x : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 : 0 < 1 / (x : ℝ) := by positivity
    have h2 : 1 / (x : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hxR
    constructor <;> linarith
  have hlast : ‖(1 - 1 / (x : ℂ)) * (deriv (DirichletCharacter.LFunction χ) 2
      / DirichletCharacter.LFunction χ 2)‖ ≤ 0.6 := by
    rw [norm_mul]
    calc _ ≤ 1 * 0.6 := mul_le_mul hfac hL (norm_nonneg _) zero_le_one
      _ = 0.6 := one_mul _
  rw [explicit_formula hprim hχ x hx]
  calc _ ≤ ‖(∑' ρ : {ρ : ℂ // Λc ρ = 0}, (analyticOrderNatAt Λc ρ : ℂ) * zeroTerm x ρ)
            + gammaPart χ x‖ + ‖(1 - 1 / (x : ℂ)) * (deriv (DirichletCharacter.LFunction χ) 2
              / DirichletCharacter.LFunction χ 2)‖ := norm_sub_le _ _
    _ ≤ (‖∑' ρ : {ρ : ℂ // Λc ρ = 0}, (analyticOrderNatAt Λc ρ : ℂ) * zeroTerm x ρ‖
            + ‖gammaPart χ x‖) + 0.6 := add_le_add (norm_add_le _ _) hlast
    _ ≤ _ := by linarith

/-- Add the two primitive estimates before bounding the zero sum. Reindex
the inverse character through the reflection equivalence, with multiplicity. -/
theorem pair_bound (h : DirichletSevenEighths) {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hp : χ.IsPrimitive) (hc : χ ≠ 1) (y : ℕ) (hy : 12 ≤ y) :
    ‖bachSum χ (y^8)‖ + ‖bachSum χ⁻¹ (y^8)‖ ≤
      (9/20*(y:ℝ)^7)*(Real.log N + 1/8) + 2*(Real.log (y^8:ℕ) + 1.6) := by
  let x := y^8
  let e := reflect hp
  let a := mass χ x
  let b := mass χ⁻¹ x ∘ e
  let m := fun z : Zeros χ => (analyticOrderNatAt χ.completedLFunction (z:ℂ) : ℝ)
  let K := 9/20*(y:ℝ)^7
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hS,hD⟩ := sum_D hp hc
  have hcmp (z : Zeros χ) : a z + b z ≤ K * (m z * D z) := by
    change m z * ‖zeroTerm x z‖ + (analyticOrderNatAt χ⁻¹.completedLFunction (e z) : ℝ) *
      ‖zeroTerm x (1-(z:ℂ))‖ ≤ _
    rw [order_reflect hp hc]
    have hh := mul_le_mul_of_nonneg_left (pair_terms y hy (completed_strip h hp hc z.property))
      (show 0 ≤ m z by exact Nat.cast_nonneg _)
    dsimp only [m,K,x] at *
    linarith only [hh]
  have hsum := hS.mul_left K
  have ha0 (z : Zeros χ) : 0 ≤ a z := by dsimp [a,mass]; positivity
  have hb0 (z : Zeros χ) : 0 ≤ b z := by dsimp [b,mass]; positivity
  have ha := Summable.of_nonneg_of_le ha0 (fun z => (le_add_of_nonneg_right (hb0 z)).trans (hcmp z)) hsum
  have hb := Summable.of_nonneg_of_le hb0 (fun z => (le_add_of_nonneg_left (ha0 z)).trans (hcmp z)) hsum
  have hh := (ha.add hb).tsum_le_tsum hcmp hsum
  rw [ha.tsum_add hb, tsum_mul_left] at hh
  change (∑' z, a z) + (∑' z, mass χ⁻¹ x (e z)) ≤ _ at hh
  rw [e.tsum_eq] at hh
  have hle := hh.trans (mul_le_mul_of_nonneg_left hD hK)
  have hx : 1 ≤ x := by change 0 < y^8; positivity
  have h1 := formula_bound hp hc x hx ha
  have h2 := formula_bound hp.inv (inv_ne_one.mpr hc) x hx (e.summable_iff.mp hb)
  dsimp only [a,x,K] at *
  linarith only [hle,h1,h2]

theorem zeta_error (h : DirichletSevenEighths) (x : ℕ) (hx : 1 ≤ x) :
    |∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) - x / 2| ≤ 2/5 * (x : ℝ) ^ (7/8 : ℝ) + 5.3 := by
  set S : ℝ := ∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x)
  set Z : ℂ := ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, (analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ
  set Γp := gammaPart (1 : DirichletCharacter ℂ 1) x
  set L2 := deriv riemannZeta 2 / riemannZeta 2
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hid := explicit_formula_zeta x hx
  -- real parts
  have hre : S = Z.re + Γp.re + ((x : ℝ) / 2 + Real.log x - 7 / 2 + 3 / x)
      - (1 - 1 / (x : ℝ)) * L2.re := by
    have := congrArg Complex.re hid
    simp only [Complex.ofReal_re] at this
    refine this.trans ?_
    have hL2 : L2.im = 0 := (logDeriv_zeta_two_bound).1
    have e1 : (1 - 1 / (x : ℂ)) = ((1 - 1 / (x : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((x : ℂ) / 2 + (Real.log x : ℂ) - 7 / 2 + 3 / (x : ℂ))
        = (((x : ℝ) / 2 + Real.log x - 7 / 2 + 3 / x : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul]
  -- zero part
  obtain ⟨hsum, hZ⟩ := QuasiRH.zeroSum_zeta_le h
  set A : ℝ := (x : ℝ) ^ (7/8 : ℝ) + 7
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      ‖(analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ‖
        ≤ A * ((analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by
    intro ρ
    rw [norm_mul, Complex.norm_natCast]
    have hs := xi_strip h ρ.2
    have hn := raw_term x hx hs
    have hp := Real.rpow_le_rpow_of_exponent_le hxR hs.2
    have h := hn.trans (div_le_div_of_nonneg_right (add_le_add_left hp 7) (norm_nonneg _))
    calc (analyticOrderNatAt xiZeta ρ : ℝ) * ‖zeroTerm x ρ‖
        ≤ (analyticOrderNatAt xiZeta ρ : ℝ) * (A / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hsumA := hsum.mul_left A
  have hs : Summable fun ρ : {ρ : ℂ // xiZeta ρ = 0} =>
      ‖(analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumA
  have hZn : ‖Z‖ ≤ A * (8 / 20) := by
    calc ‖Z‖ ≤ ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, ‖(analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' ρ : {ρ : ℂ // xiZeta ρ = 0},
            A * ((analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) :=
          hs.tsum_le_tsum hterm hsumA
      _ = A * ∑' ρ : {ρ : ℂ // xiZeta ρ = 0},
            (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := tsum_mul_left
      _ ≤ A * (8 / 20) := mul_le_mul_of_nonneg_left hZ hA0
  have hZre : |Z.re| ≤ A * (8 / 20) := (Complex.abs_re_le_norm Z).trans hZn
  -- the other terms
  obtain ⟨-, hg1, hg2⟩ := gammaPart_one_bound x hx
  obtain ⟨-, hl1, hl2⟩ := logDeriv_zeta_two_bound
  have hf0 : 0 ≤ 1 - 1 / (x : ℝ) := by
    have : 1 / (x : ℝ) ≤ 1 := by rw [div_le_one hx0]; exact hxR
    linarith
  have hf1 : 1 - 1 / (x : ℝ) ≤ 1 := by
    have : 0 < 1 / (x : ℝ) := by positivity
    linarith
  have h3x : 3 / (x : ℝ) ≤ 3 := by rw [div_le_iff₀ hx0]; linarith
  have h3x0 : 0 ≤ 3 / (x : ℝ) := by positivity
  have hfl1 : (1 - 1 / (x : ℝ)) * L2.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf0 hl2
  have hfl2 : -0.6 ≤ (1 - 1 / (x : ℝ)) * L2.re := by nlinarith
  have hT1 : -(5 / 2) ≤ Γp.re + Real.log x - 7 / 2 + 3 / x - (1 - 1 / (x : ℝ)) * L2.re := by
    have : 3 / (2 * (x : ℝ)) ≤ 3 / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith
    linarith
  have hT2 : Γp.re + Real.log x - 7 / 2 + 3 / x - (1 - 1 / (x : ℝ)) * L2.re ≤ 5 / 2 := by
    linarith
  have hkey : S - x / 2 = Z.re + (Γp.re + Real.log x - 7 / 2 + 3 / x
      - (1 - 1 / (x : ℝ)) * L2.re) := by rw [hre]; ring
  rw [hkey]
  calc |Z.re + _| ≤ |Z.re| + |Γp.re + Real.log x - 7 / 2 + 3 / x - (1 - 1 / (x : ℝ)) * L2.re| :=
        abs_add_le _ _
    _ ≤ A * (8 / 20) + 5 / 2 := add_le_add hZre (abs_le.2 ⟨hT1, hT2⟩)
    _ ≤ _ := by dsimp [A]; linarith

end Sharp
