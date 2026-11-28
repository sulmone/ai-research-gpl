-- SPDX-License-Identifier: GPL-3.0-only
import Miller.Test

namespace Sharp
open MillerGrh

/-- On the intermediate range, the least prime factor already fits the scan. -/
private theorem chord_factor (t : ℝ) (hl : 4/3 ≤ t) (hu : t ≤ 25) :
    Real.exp (t/8) ≤ 49/50*t := by
  let a := (25-t)/(25-4/3)
  let b := (t-4/3)/(25-4/3)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hh := convexOn_exp.2 (Set.mem_univ (1/6:ℝ)) (Set.mem_univ (25/8:ℝ)) ha hb hab
  simp only [smul_eq_mul] at hh
  rw [show a*(1/6)+b*(25/8)=t/8 by dsimp [a,b]; ring] at hh
  have he := Real.exp_one_lt_d9
  have he0 : Real.exp (1/6) ≤ 49/50*(4/3) := by
    by_contra! h
    have hv := pow_lt_pow_left₀ h (by norm_num) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at hv
    norm_num at hv
    linarith
  have he1 : Real.exp (25/8) ≤ 49/50*25 := by
    by_contra! h
    have hv := pow_lt_pow_left₀ h (by norm_num) (by decide : 8 ≠ 0)
    rw [← Real.exp_nat_mul] at hv
    norm_num at hv
    have h25 := pow_le_pow_left₀ (Real.exp_pos _).le he.le 25
    rw [← Real.exp_nat_mul] at h25
    norm_num at h25
    linarith
  have hlin : a*(49/50*(4/3))+b*(49/50*25) = 49/50*t := by dsimp [a,b]; ring
  linarith only [hh,hlin,mul_le_mul_of_nonneg_left he0 ha,mul_le_mul_of_nonneg_left he1 hb]

theorem minFac_witness {n : ℕ} (h1 : 1 < n) : ¬ IsStrongProbablePrime n n.minFac := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hd : dPart n ≠ 0 := by
    obtain ⟨k,hk⟩ := odd_dPart (by omega : 1 < n)
    omega
  have hnu : ¬ IsUnit (n.minFac : ZMod n) := by
    rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
    exact not_not.mpr (Nat.minFac_dvd _)
  rintro (h | ⟨r,_,h⟩)
  · exact hnu ((isUnit_pow_iff hd).mp (h ▸ isUnit_one))
  · exact hnu ((isUnit_pow_iff (mul_ne_zero (pow_ne_zero _ (by decide)) hd)).mp (h ▸ isUnit_one.neg))

theorem factorWitness {n : ℕ} (hn : 15 ≤ n) (hnp : ¬ n.Prime) (hs : Real.log n ≤ 50) :
    ∃ a : ℕ, a.Prime ∧ 0 < a ∧ a < n ∧ (a:ℝ) ≤ (49/100 * Real.log n)^8 ∧ ¬ IsStrongProbablePrime n a := by
  have hn0 : 0 < n := by omega
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp2 := Nat.minFac_sq_le_self hn0 hnp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hlog : 8/3 ≤ Real.log n := by
    have hpw : (2:ℝ)^27 ≤ (n:ℝ)^7 := by
      exact_mod_cast (by decide : 2^27 ≤ 15^7).trans (Nat.pow_le_pow_left hn _)
    have hh := Real.log_le_log (by positivity) hpw
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_two_gt_d9]
  have hh := chord_factor (Real.log n/2) (by linarith) (by linarith)
  have hh8 := pow_le_pow_left₀ (Real.exp_pos _).le hh 8
  rw [← Real.exp_nat_mul, show ((8:ℕ):ℝ)*(Real.log n/2/8) = Real.log n/2 by norm_num; ring] at hh8
  have heq : (Real.exp (Real.log n/2))^2 = (n:ℝ) := by
    rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(Real.log n/2) = Real.log n by norm_num; ring, Real.exp_log hn']
  have hfac : (n.minFac:ℝ) ≤ Real.exp (Real.log n/2) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.exp_pos _).le).mp
    rw [heq]
    exact_mod_cast hp2
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ n)).mp hnp
  refine ⟨n.minFac,hp,hp.pos,hlt,?_,?_⟩
  · calc _ ≤ _ := hfac.trans hh8
         _ = _ := by ring
  · exact minFac_witness (by omega)

theorem nine_witness : ¬ IsStrongProbablePrime 9 2 := by
  intro h
  have hh := (sppBool_iff (by decide : 0 < 9) 2).mpr h
  have hf : sppBool 9 2 = false := by cbv
  simp [hf] at hh

theorem nine_one : IsStrongProbablePrime 9 1 :=
  (sppBool_iff (by decide : 0 < 9) 1).mp (by cbv)

end Sharp
