-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib

namespace Sharp

/-- A positive representative outside the subgroup has a prime divisor outside it. -/
theorem prime_factor_escape {q : ℕ} (H : Subgroup (ZMod q)ˣ) (a : ℕ)
    (ha : 0 < a) (hc : a.Coprime q) (hn : ZMod.unitOfCoprime a hc ∉ H) :
    ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ ∃ h : p.Coprime q, ZMod.unitOfCoprime p h ∉ H := by
  induction a using induction_on_primes with
  | zero => omega
  | one => exact False.elim (hn (by rw [show ZMod.unitOfCoprime 1 hc = 1 from Units.ext (by simp)]; exact H.one_mem))
  | prime_mul p a hp ih =>
    have ⟨hpq,haq⟩ := Nat.coprime_mul_iff_left.mp hc
    have hpa : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
    by_cases hm : ZMod.unitOfCoprime p hpq ∈ H
    · have hna : ZMod.unitOfCoprime a haq ∉ H := by
        intro hm'
        apply hn
        have he : ZMod.unitOfCoprime (p*a) hc = ZMod.unitOfCoprime p hpq * ZMod.unitOfCoprime a haq :=
          Units.ext (by simp)
        rw [he]
        exact H.mul_mem hm hm'
      obtain ⟨r,hr,hle,hrq,hout⟩ := ih hpa haq hna
      exact ⟨r,hr, hle.trans (Nat.le_mul_of_pos_left _ hp.pos), hrq,hout⟩
    · exact ⟨p,hp,Nat.le_mul_of_pos_right _ hpa,hpq,hm⟩

theorem elementary_escape {q : ℕ} [NeZero q] (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ h : p.Coprime q, ZMod.unitOfCoprime p h ∉ H := by
  classical
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u ∉ H := by
    by_contra! h
    exact hH (eq_top_iff.mpr (fun u _ => h u))
  let a := (u : ZMod q).val
  have ha : 0 < a := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero)
  have hc := ZMod.val_coe_unit_coprime u
  have he : ZMod.unitOfCoprime a hc = u := Units.ext (by simp [a])
  obtain ⟨p,hp,hle,hc',hout⟩ := prime_factor_escape H a ha hc (he ▸ hu)
  exact ⟨p,hp,hle.trans_lt (ZMod.val_lt _),hc',hout⟩

private theorem log_lower {q m d : ℕ} (h : 2^m ≤ q^d) :
    (m:ℝ)*Real.log 2 ≤ (d:ℝ)*Real.log q := by
  have h' : (2:ℝ)^m ≤ (q:ℝ)^d := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h'

/-- The chord through the two endpoints of the exponential covers this entire range. -/
private theorem chord (t : ℝ) (hl : 15/8 ≤ t) (hu : t ≤ 20) : Real.exp (t/8) ≤ 7/10*t := by
  let a := (20-t)/(20-15/8)
  let b := (t-15/8)/(20-15/8)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hh := convexOn_exp.2 (Set.mem_univ (15/64:ℝ)) (Set.mem_univ (5/2:ℝ)) ha hb hab
  simp only [smul_eq_mul] at hh
  have ht : a*(15/64)+b*(5/2) = t/8 := by dsimp [a,b]; ring
  rw [ht] at hh
  have he : Real.exp (1/4) ≤ 13/10 := by
    apply le_of_not_gt
    intro bad
    have he4 := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ) ≤ 13/10) (by decide : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at he4
    norm_num at he4
    linarith [Real.exp_one_lt_d9]
  have he0 : Real.exp (15/64) ≤ 7/10*(15/8) :=
    ((Real.exp_le_exp.mpr (by norm_num : (15/64:ℝ) ≤ 1/4)).trans he).trans (by norm_num)
  have he1 : Real.exp (5/2) ≤ 7/10*20 := by
    have h3 := pow_le_pow_left₀ (Real.exp_pos (1/4)).le he 10
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3 ⊢
    linarith
  have hlin : a*(7/10*(15/8))+b*(7/10*20) = 7/10*t := by dsimp [a,b]; ring
  linarith only [hh,hlin,mul_le_mul_of_nonneg_left he0 ha,mul_le_mul_of_nonneg_left he1 hb]

theorem small_escape {q : ℕ} [NeZero q] (hq : 5 ≤ q) (hlog : Real.log q ≤ 20)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ (7/10 * Real.log q)^8 ∧ ∃ h : p.Coprime q, ZMod.unitOfCoprime p h ∉ H := by
  have htwo := Real.log_two_gt_d9
  by_cases h7 : 7 ≤ q
  · have hle := log_lower (q := q) (m := 11) (d := 4)
       ((by decide : 2^11 ≤ 7^4).trans (Nat.pow_le_pow_left h7 _))
    have hh := chord (Real.log q) (by norm_num at hle; linarith) hlog
    have hp8 := pow_le_pow_left₀ (Real.exp_pos _).le hh 8
    rw [← Real.exp_nat_mul, show ((8:ℕ):ℝ)*(Real.log q / 8) = Real.log q by ring,
      Real.exp_log (by exact_mod_cast (show 0 < q by omega))] at hp8
    obtain ⟨p,hp,hle',hc,hn⟩ := elementary_escape (by omega) H hH
    exact ⟨p,hp,(by exact_mod_cast hle'.le : (p:ℝ) ≤ q) |>.trans hp8,hc,hn⟩
  interval_cases q
  · have hgen : ∀ u : (ZMod 5)ˣ, ∃ k : Fin 4, (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5))^(k:ℕ) = u := by decide
    have hlog5 := log_lower (q := 5) (m := 23) (d := 10) (by decide)
    norm_num at hlog5
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/10)
      (by linarith : (11/10:ℝ) ≤ 7/10*Real.log 5) 8
    refine ⟨2,Nat.prime_two,by norm_num at hh ⊢; linarith,by decide,?_⟩
    intro hm
    apply hH
    apply eq_top_iff.mpr
    intro u _
    obtain ⟨k,rfl⟩ := hgen u
    exact H.pow_mem hm _
  · obtain ⟨p,hp,hle,hc,hn⟩ := elementary_escape (by decide) H hH
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 123/100)
      (by linarith [show 1.77 ≤ Real.log 6 by
                      have h6 := log_lower (q := 6) (m := 18) (d := 7) (by decide)
                      norm_num at h6
                      linarith] : (123/100:ℝ) ≤ 7/10*Real.log 6) 8
    exact ⟨p,hp,(by exact_mod_cast (show p ≤ 5 by omega) : (p:ℝ) ≤ 5) |>.trans (by norm_num at hh ⊢; linarith),hc,hn⟩

theorem three_four {q : ℕ} [NeZero q] (h3 : 3 ≤ q) (h4 : q ≤ 4)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ (Real.log q)^8 ∧ ∃ h : p.Coprime q, ZMod.unitOfCoprime p h ∉ H := by
  obtain ⟨p,hp,hle,hc,hn⟩ := elementary_escape (by omega) H hH
  refine ⟨p,hp,?_,hc,hn⟩
  have ht := Real.log_two_gt_d9
  interval_cases q
  · have hl := log_lower (q := 3) (m := 19) (d := 12) (by decide)
    norm_num at hl ⊢
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1091/1000) (by linarith : (1091/1000:ℝ) ≤ Real.log 3) 8
    have hpl : (p:ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    linarith
  · have hl := log_lower (q := 4) (m := 2) (d := 1) (by decide)
    norm_num at hl ⊢
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/5) (by linarith : (6/5:ℝ) ≤ Real.log 4) 8
    have hpl : (p:ℝ) ≤ 3 := by exact_mod_cast (show p ≤ 3 by omega)
    linarith

end Sharp
