-- SPDX-License-Identifier: GPL-3.0-only
-- Modified 2026-11-28: export the strict improvement away from nine.
-- Miller reduction and bounded test adapted from QuasiRH.Miller.
import Sharp.Escape
import Sharp.FactorWitness

namespace Sharp
open MillerGrh QuasiRH

/-- The two exceptional small moduli use the coefficient one. -/
noncomputable def rootBound (q : ℕ) : ℝ := if q < 5 then Real.log q else 7/10 * Real.log q

theorem leastPrimeEscape_of_strip (h : DirichletSevenEighths) (q : ℕ) [NeZero q]
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, IsLeast {r : ℕ | r.Prime ∧ ∃ hc : r.Coprime q, ZMod.unitOfCoprime r hc ∉ H} p ∧
      (p:ℝ) ≤ (rootBound q)^8 := by
  have h3 : 3 ≤ q := by
    by_contra! hlt
    have hcard : Fintype.card (ZMod q)ˣ ≤ 1 := by
      rw [ZMod.card_units_eq_totient]
      interval_cases q <;> simp at *
    have : Subsingleton (ZMod q)ˣ := Fintype.card_le_one_iff_subsingleton.1 hcard
    exact hH (eq_top_iff.2 fun a _ => (Subsingleton.elim a 1) ▸ H.one_mem)
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ (rootBound q)^8 ∧
      ∃ hc : p.Coprime q, ZMod.unitOfCoprime p hc ∉ H := by
    by_cases h5 : q < 5
    · simpa [rootBound,h5] using three_four h3 (by omega) H hH
    · simpa [rootBound,h5] using primeEscape_sevenTenths h q (by omega) H hH
  obtain ⟨r,hr,hb,hrq⟩ := hex
  let P (r : ℕ) := r.Prime ∧ ∃ hc : r.Coprime q, ZMod.unitOfCoprime r hc ∉ H
  have hrP : P r := ⟨hr,hrq⟩
  have he : ∃ n, P n := ⟨r,hrP⟩
  exact ⟨Nat.find he, ⟨Nat.find_spec he, fun a ha => Nat.find_min' he ha⟩,
    (Nat.cast_le.mpr (Nat.find_min' he hrP)).trans hb⟩

/-- The minimum is over all positive integers with character value outside {0,1}. -/
theorem leastNonresidue_of_strip (h : DirichletSevenEighths) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ IsLeast {a : ℕ | 0 < a ∧ χ a ≠ 0 ∧ χ a ≠ 1} p ∧
      (p:ℝ) ≤ (Real.log q)^8 ∧ (5 ≤ q → (p:ℝ) ≤ (7/10 * Real.log q)^8) := by
  let H := χ.toUnitHom.ker
  have hH : H ≠ ⊤ := by
    intro ht
    apply hχ
    apply MulChar.ext
    intro u
    have hu : u ∈ H := ht ▸ Subgroup.mem_top u
    have he := congrArg (fun w : ℂˣ => (w:ℂ)) (show χ.toUnitHom u = 1 from hu)
    simpa [MulChar.coe_toUnitHom] using he
  have hk (a : ℕ) (ha : a.Coprime q) : ZMod.unitOfCoprime a ha ∈ H ↔ χ a = 1 := by
    change χ.toUnitHom _ = 1 ↔ _
    rw [← Units.val_inj]
    simp
  obtain ⟨p,hp,bnd⟩ := leastPrimeEscape_of_strip h q H hH
  obtain ⟨hprime,hc,hn⟩ := hp.1
  refine ⟨p,hprime,⟨⟨hprime.pos,MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime _ _).mpr hc),
    (hk p hc).not.mp hn⟩,?_⟩,?_,?_⟩
  · intro a ha
    obtain ⟨ha0,haz,hao⟩ := ha
    have hac := (ZMod.isUnit_iff_coprime _ _).mp (MulChar.apply_ne_zero_iff.mp haz)
    obtain ⟨r,hr,hle,he⟩ := prime_factor_escape H a ha0 hac ((hk a hac).not.mpr hao)
    exact (hp.2 ⟨hr,he⟩).trans hle
  · refine bnd.trans (pow_le_pow_left₀ ?_ ?_ 8)
    · unfold rootBound; split <;> positivity
    · unfold rootBound
      split
      · rfl
      · have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
        linarith
  · intro h5
    simpa [rootBound, Nat.not_lt.mpr h5] using bnd

noncomputable def millerConstant : ℝ := 2 / (Real.log 9)^8

theorem constant_range : (49/100:ℝ)^8 ≤ millerConstant ∧ millerConstant ≤ (1/2:ℝ)^8 := by
  have hlo : (2:ℝ)^38 ≤ (9:ℝ)^12 := by norm_num
  have hhi : (9:ℝ)^5 ≤ (2:ℝ)^16 := by norm_num
  have hl := Real.log_le_log (by positivity) hlo
  have hu := Real.log_le_log (by positivity) hhi
  simp only [Real.log_pow, Nat.cast_ofNat] at hl hu
  have l9 : (1091/500:ℝ) ≤ Real.log 9 := by linarith [Real.log_two_gt_d9]
  have u9 : Real.log 9 ≤ (111/50:ℝ) := by linarith [Real.log_two_lt_d9]
  have pos : 0 < (Real.log 9)^8 := by positivity
  unfold millerConstant
  rw [le_div_iff₀ pos, div_le_iff₀ pos]
  constructor
  · have h' := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log 9) u9 8
    linarith
  · have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1091/500) l9 8
    linarith

/-- Integer-only scan. Divide after raising to the eighth power. -/
def bitBound (n : ℕ) := (7*(Nat.log 2 n + 1))^8 / 20^8

theorem bitBound_covers {n a : ℕ} (hn : 1 < n) (ha : (a:ℝ) ≤ millerConstant * (Real.log n)^8) :
    a ≤ bitBound n := by
  let b := Nat.log 2 n + 1
  have hp : (n:ℝ) < (2:ℝ)^b := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have hl := Real.log_lt_log (by exact_mod_cast (show 0 < n by omega)) hp
  rw [Real.log_pow] at hl
  have hb := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hpos := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/2*Real.log n)
    (by linarith [Nat.cast_nonneg (α := ℝ) b] : 1/2*Real.log n ≤ 7*(b:ℝ)/20) 8
  have hC := mul_le_mul_of_nonneg_right constant_range.2 (show 0 ≤ (Real.log n)^8 by positivity)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 20^8)).mpr
  change a*20^8 ≤ (7*b)^8
  exact_mod_cast (by linarith : (a:ℝ)*20^8 ≤ (7*(b:ℝ))^8)

def millerTest (n : ℕ) : Bool :=
  (List.range' 1 (min (n-1) (bitBound n))).all (sppBool n)

/-- Every odd composite except nine has a prime witness through the smaller cutoff. -/
theorem millerWitness_of_ne_nine (h : DirichletSevenEighths) {n : ℕ} (hn : Odd n)
    (h1 : 1 < n) (hnp : ¬ n.Prime) (h9 : n ≠ 9) :
    ∃ a : ℕ, a.Prime ∧ 0 < a ∧ a < n ∧ (a:ℝ) ≤ (49/100 * Real.log n)^8 ∧
      ¬ IsStrongProbablePrime n a := by
  have h15 : 15 ≤ n := by
    by_contra! hlt
    interval_cases n <;> contradiction
  by_cases hs : Real.log n ≤ 50
  · exact factorWitness h15 hnp hs
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨H,hH,hl⟩ := exists_proper_subgroup_liars hn h1 hnp
  obtain ⟨p,hprime,hp,hc,he⟩ := primeEscape_large h n (by linarith) H hH
  by_cases hlt : p < n
  · let u := ZMod.unitOfCoprime p hc
    have hv : (u : ZMod n).val = p := by simp [u, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨p,hprime,hprime.pos,hlt,hp,?_⟩
    intro hs'
    apply he
    exact hl u ((isStrongProbablePrime_val_iff u).mp (hv ▸ hs'))
  · have hlt' := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ n)).mp hnp
    have hprime' := Nat.minFac_prime (show n ≠ 1 by omega)
    have hle : (n.minFac:ℝ) ≤ p := by exact_mod_cast (show n.minFac ≤ p by omega)
    exact ⟨n.minFac,hprime',hprime'.pos,hlt',hle.trans hp,minFac_witness h1⟩

theorem millerWitness_of_strip (h : DirichletSevenEighths) {n : ℕ} (hn : Odd n)
    (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, a.Prime ∧ 0 < a ∧ a ≤ min (n-1) (bitBound n) ∧ (a:ℝ) ≤ millerConstant * (Real.log n)^8 ∧
      ¬ IsStrongProbablePrime n a := by
  by_cases h9 : n = 9
  · subst n
    refine ⟨2,Nat.prime_two,by decide,by decide,?_,nine_witness⟩
    norm_num only [Nat.cast_ofNat]
    rw [millerConstant, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨a,hp,ha,hlt,hb,hw⟩ := millerWitness_of_ne_nine h hn h1 hnp h9
  rw [mul_pow] at hb
  have hbound := hb.trans (mul_le_mul_of_nonneg_right constant_range.1 (by positivity))
  exact ⟨a,hp,ha,le_min (by omega) (bitBound_covers h1 hbound),hbound,hw⟩

/-- The smallest uniform coefficient is attained at 9. This lower bound
holds even when the witness may be any positive integer. -/
theorem optimalConstant_of_strip (h : DirichletSevenEighths) (C : ℝ) :
    (∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
        ∃ a : ℕ, 0 < a ∧ (a:ℝ) ≤ C * (Real.log n)^8 ∧ ¬ IsStrongProbablePrime n a) ↔
      millerConstant ≤ C := by
  constructor
  · intro hall
    obtain ⟨a,ha,hb,hw⟩ := hall 9 (by decide) (by decide) (by decide)
    have h2 : 2 ≤ a := by
      by_contra! hlt
      exact hw ((show a = 1 by omega) ▸ nine_one)
    apply (div_le_iff₀ (by positivity : 0 < (Real.log 9)^8)).mpr
    exact (by exact_mod_cast h2 : (2:ℝ) ≤ a).trans hb
  · intro hC n hn h1 hnp
    obtain ⟨a,_,ha,_,hb,hw⟩ := millerWitness_of_strip h hn h1 hnp
    exact ⟨a,ha,hb.trans (mul_le_mul_of_nonneg_right hC (by positivity)),hw⟩

theorem millerExact_iff_prime (h : DirichletSevenEighths) {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    (∀ a : ℕ, 0 < a → a < n → (a:ℝ) ≤ millerConstant * (Real.log n)^8 →
      IsStrongProbablePrime n a) ↔ n.Prime := by
  constructor
  · intro hall
    by_contra hnp
    obtain ⟨a,_,ha,hle,hb,hw⟩ := millerWitness_of_strip h hn h1 hnp
    exact hw (hall a ha (by omega) hb)
  · exact fun hp _ ha hlt _ => isStrongProbablePrime_of_prime hp ha hlt

theorem millerTest_iff_prime (h : DirichletSevenEighths) {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    millerTest n = true ↔ n.Prime := by
  have hall : millerTest n = true ↔
      ∀ a, 1 ≤ a → a ≤ min (n - 1) (bitBound n) → IsStrongProbablePrime n a := by
    rw [millerTest, List.all_eq_true]
    simp only [List.mem_range'_1, sppBool_iff (by omega : 0 < n)]
    exact ⟨fun H a ha1 ha2 => H a ⟨ha1, by omega⟩, fun H a ha => H a ha.1 (by omega)⟩
  rw [hall]
  constructor
  · intro ha
    by_contra hnp
    obtain ⟨a, _, hpos, hle, _, hf⟩ := millerWitness_of_strip h hn h1 hnp
    exact hf (ha a hpos hle)
  · intro hp a hpos hle
    exact isStrongProbablePrime_of_prime hp hpos (by omega)

end Sharp
