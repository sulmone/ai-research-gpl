-- SPDX-License-Identifier: GPL-3.0-only
-- The conductor comparison and quotient-character construction follow QuasiRH.Escape.
import Sharp.Estimates
import Sharp.Small
import Ankeny.Character
import Ankeny.Split
import DirichletSmoothing.Conductor

namespace Sharp
open Complex ArithmeticFunction Erdos985 Finset QuasiRH
open scoped Classical

private theorem conductor_loss {q f : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ f) (x : ℕ)
    (hval : ∀ p : ℕ, p.Prime → p ≤ x → p.Coprime q → ψ p = 1) :
    (∑ n ∈ range x, (Λ n : ℝ) * (1 - (n : ℝ) / x)) - (bachSum ψ x).re ≤
      2 * ((Nat.log 2 x : ℝ) * Real.log q) := by
  classical
  rw [Ankeny.re_bachSum, ← sum_sub_distrib]
  let bad := fun n : ℕ => ¬ n.Coprime q
  calc _ ≤ ∑ n ∈ range x, (if bad n then 2 * (Λ n : ℝ) else 0) := by
         apply sum_le_sum
         intro n hn
         have hn' := mem_range.mp hn
         obtain ⟨hw0, hw1⟩ := Ankeny.weight_mem hn'
         have hΛ : 0 ≤ (Λ n : ℝ) := vonMangoldt_nonneg
         have hw := mul_nonneg hΛ hw0
         by_cases hc : n.Coprime q
         · rw [ite_eq_right (show ¬ bad n from fun h => h hc)]
           by_cases h0 : Λ n = 0
           · simp [h0]
           obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp h0)
           have hpc := (Nat.coprime_pow_left_iff hk p q).mp hc
           have hpx : p ≤ x :=
             (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p hk.ne')).trans hn'.le
           have he : ψ ((p^k : ℕ) : ZMod f) = 1 := by
             rw [Nat.cast_pow, map_pow, hval p hp hpx hpc, one_pow]
           rw [he, Complex.one_re, mul_one, sub_self]
         · rw [ite_eq_left (show bad n from hc)]
           have ha := (abs_le.mp (Complex.abs_re_le_norm (ψ n))).1
           have hb := DirichletCharacter.norm_le_one ψ (n : ZMod f)
           have hre : -1 ≤ (ψ n).re := by linarith
           nlinarith [mul_le_mul_of_nonneg_left hre hw,
             mul_le_mul_of_nonneg_left hw1 hΛ]
       _ = 2 * ∑ n ∈ (range x).filter bad, (Λ n : ℝ) := by
         rw [mul_sum, sum_filter]
       _ ≤ 2 * ∑ n ∈ (range (x+1)).filter bad, (Λ n : ℝ) := by
         apply mul_le_mul_of_nonneg_left _ (by norm_num)
         apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
         exact filter_subset_filter _ (range_mono (by omega))
       _ ≤ _ := mul_le_mul_of_nonneg_left (DirichletSmoothing.bad_mass q x (NeZero.ne q)) (by norm_num)

/-- At the integer eighth power, the pole exceeds the paired zero contribution,
the two conductor losses, and the remaining explicit-formula terms. -/
private theorem contradiction_at_power (q f y : ℕ) [NeZero q] [NeZero f] (hf : f ∣ q)
    (hy : 12 ≤ y) (hq : Real.log q ≤ 15/7*(y:ℝ))
    (hmargin : 9/20*Real.log q + 1 ≤ (y:ℝ)) (hle :
      ((y^8:ℕ):ℝ) ≤ 2*(2/5 * ((y^8:ℕ):ℝ)^(7/8:ℝ) + 5.3)
        + (9/20*(y:ℝ)^7)*(Real.log f + 1/8) + 2*(Real.log (y^8:ℕ) + 1.6)
        + 4*((Nat.log 2 (y^8):ℝ)*Real.log q)) : False := by
  have hyr : (12:ℝ) ≤ y := by exact_mod_cast hy
  have hfq : Real.log f ≤ Real.log q := Real.log_le_log
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne f))
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hf)
  have hmul := mul_le_mul_of_nonneg_left hfq (show 0 ≤ (y:ℝ)^7 by positivity)
  have hT : ((y^8:ℕ):ℝ) ^ (7/8 : ℝ) = (y:ℝ)^7 := by
    push_cast
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg y)]
    norm_num
  have hx : 144 ≤ y^8 := (by decide : 144 ≤ 12^8).trans (Nat.pow_le_pow_left hy _)
  have hbits := Ankeny.natLog_le_sqrt (y^8) 2 Nat.prime_two hx
  push_cast at hbits
  rw [show (y:ℝ)^8 = ((y:ℝ)^4)^2 by ring, Real.sqrt_sq (by positivity)] at hbits
  have hbad := mul_le_mul hbits hq (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))) (by positivity)
  have hlog : Real.log (y^8:ℕ) ≤ 8*(y:ℝ) := by
    push_cast
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (y:ℝ) by linarith)]
  have hh2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) hyr 2
  have hh6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) hyr 6
  have hy7 := mul_le_mul_of_nonneg_right hh6 (Nat.cast_nonneg (α := ℝ) y)
  have hy75 := mul_le_mul_of_nonneg_right hh2 (show 0 ≤ (y:ℝ)^5 by positivity)
  have hy8 := mul_le_mul_of_nonneg_right hmargin (show 0 ≤ (y:ℝ)^7 by positivity)
  rw [hT] at hle
  push_cast at hle hlog
  linarith only [hle,hmul,hbad,hlog,hy7,hy75,hy8,hyr]

private theorem escape_at_power (h : DirichletSevenEighths) (q y : ℕ) [NeZero q] (hy : 12 ≤ y)
    (hyq : Real.log q ≤ 15/7*(y:ℝ)) (hmargin : 9/20*Real.log q + 1 ≤ (y:ℝ))
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ p ≤ y^8 ∧ ∃ hc : p.Coprime q, ZMod.unitOfCoprime p hc ∉ H := by
  classical
  let x := y^8
  have hx : 1 ≤ x := by change 0 < y^8; positivity
  by_contra hn
  obtain ⟨χ, hχ, htriv⟩ := Ankeny.exists_dirichletCharacter_trivial_on H hH
  let f := χ.conductor
  have hf : f ∣ q := χ.conductor_dvd_level
  let _ : NeZero f := ⟨fun hz => NeZero.ne q (Nat.eq_zero_of_zero_dvd (hz ▸ hf))⟩
  let ψ := χ.primitiveCharacter
  have hψ : ψ ≠ 1 := fun he => hχ (by
    rw [← χ.changeLevel_primitiveCharacter]
    change DirichletCharacter.changeLevel _ ψ = 1
    rw [he, map_one])
  have hv (p : ℕ) (hp : p.Prime) (hx' : p ≤ x) (hc : p.Coprime q) : ψ p = 1 := by
    have hm : ZMod.unitOfCoprime p hc ∈ H := by
      by_contra hm
      exact hn ⟨p, hp, hx', hc, hm⟩
    have he := χ.primitiveCharacter_apply_of_isCoprime (a := (p : ℤ))
      (Nat.isCoprime_iff_coprime.2 hc)
    calc ψ p = χ p := by simpa [ψ] using he
         _ = 1 := by simpa using htriv _ hm
  have hdiff := conductor_loss (q := q) ψ x hv
  have hdi := conductor_loss (q := q) ψ⁻¹ x (by
    intro p hp hp' hc
    rw [MulChar.inv_apply_eq_inv', hv p hp hp' hc, inv_one])
  have hζ := (abs_le.mp (zeta_error h x hx)).1
  have hb := pair_bound h χ.primitiveCharacter_isPrimitive hψ y hy
  have hre := Complex.re_le_norm (bachSum ψ x)
  have hri := Complex.re_le_norm (bachSum ψ⁻¹ x)
  apply contradiction_at_power q f y hf hy hyq hmargin
  change (x:ℝ) ≤ 2 * (2/5*(x:ℝ)^(7/8:ℝ)+5.3) + (9/20*(y:ℝ)^7)*(Real.log f+1/8)
      + 2*(Real.log x+1.6) + 4*((Nat.log 2 x:ℝ)*Real.log q)
  change ‖bachSum ψ x‖ + ‖bachSum ψ⁻¹ x‖ ≤ (9/20*(y:ℝ)^7)*(Real.log f+1/8) + 2*(Real.log x+1.6) at hb
  linarith only [hdiff,hdi,hζ,hb,hre,hri]

private theorem escape_at_real (h : DirichletSevenEighths) (q : ℕ) [NeZero q] (r : ℝ)
    (hr : 12 ≤ ⌊r⌋₊) (hq : Real.log q ≤ 15/7*(⌊r⌋₊:ℝ))
    (hm : 9/20*Real.log q + 1 ≤ (⌊r⌋₊:ℝ)) (hr0 : 0 ≤ r)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ r^8 ∧ ∃ hc : p.Coprime q, ZMod.unitOfCoprime p hc ∉ H := by
  obtain ⟨p,hp,hb,he⟩ := escape_at_power h q _ hr hq hm H hH
  refine ⟨p,hp,?_,he⟩
  exact (by exact_mod_cast hb : (p:ℝ) ≤ (⌊r⌋₊:ℝ)^8).trans (pow_le_pow_left₀ (by positivity) (Nat.floor_le hr0) _)

theorem primeEscape_sevenTenths (h : DirichletSevenEighths) (q : ℕ) [NeZero q]
    (hq : 5 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ (7/10 * Real.log q)^8 ∧
      ∃ hc : p.Coprime q, ZMod.unitOfCoprime p hc ∉ H := by
  by_cases hsmall : Real.log q ≤ 20
  · exact small_escape hq hsmall H hH
  have hh := Nat.lt_floor_add_one (7/10*Real.log q)
  apply escape_at_real h q _ (Nat.le_floor (by push_cast; linarith)) (by linarith) (by linarith) (by positivity) H hH

theorem primeEscape_large (h : DirichletSevenEighths) (q : ℕ) [NeZero q]
    (hq : 50 ≤ Real.log q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ (49/100 * Real.log q)^8 ∧
      ∃ hc : p.Coprime q, ZMod.unitOfCoprime p hc ∉ H := by
  have hh := Nat.lt_floor_add_one (49/100*Real.log q)
  apply escape_at_real h q _ (Nat.le_floor (by push_cast; linarith)) (by linarith) (by linarith) (by positivity) H hH

end Sharp
