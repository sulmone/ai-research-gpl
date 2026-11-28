-- SPDX-License-Identifier: GPL-3.0-only
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl).
-- `yOf_le`, `subgroup_eq_top_of_le_two` and the shape of `bach_of_closure` are adapted from
-- `Ankeny.yOf_le`, `Ankeny.subgroup_eq_top_of_le_two` and `Ankeny.bach_of_checkRange` in
-- conjectures/ankeny-grh/Ankeny/Finite.lean of senamakel/conjectures-lean at commit
-- f34a5482921096c7f0a7c40e43aca1dc21987635 (GPL-3.0); modified 2026-11-27 (restated for the
-- kernel-checked certificates of J2Cert).
import J2Cert.Sound

/-!
# From "small units generate" to Bach's bound with constant `21/5` on a range of moduli
-/

namespace J2

lemma yOf_le (cn cd q : ℕ) (hcd : 0 < cd) (hq : q ≠ 0) :
    (yOf cn cd q : ℝ) ≤ (cn / cd : ℝ) * Real.log q ^ 2 := by
  set k := Nat.log 2 q
  have hk : Nat.log2 q = k := Nat.log2_eq_log_two
  have hpow : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hq
  have hl2 := Real.log_two_gt_d9
  have hlog : (k : ℝ) * 0.6931471803 ≤ Real.log q := by
    have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log q :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    rw [Real.log_pow] at h1
    have : (k : ℝ) * 0.6931471803 ≤ k * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg _)
    linarith
  have h0 : (0 : ℝ) ≤ (k : ℝ) * 0.6931471803 := by positivity
  have hcdR : (0 : ℝ) < cd := by exact_mod_cast hcd
  unfold yOf
  rw [hk]
  calc (((cn * k ^ 2 * 6931471803 ^ 2 / (cd * 10 ^ 20) : ℕ)) : ℝ)
        ≤ ((cn * k ^ 2 * 6931471803 ^ 2 : ℕ) : ℝ) / ((cd * 10 ^ 20 : ℕ) : ℝ) :=
        Nat.cast_div_le
    _ = (cn / cd : ℝ) * ((k : ℝ) * 0.6931471803) ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ (cn / cd : ℝ) * Real.log q ^ 2 := by gcongr

lemma subgroup_eq_top_of_le_two {q : ℕ} [NeZero q] (hq : q ≤ 2) (H : Subgroup (ZMod q)ˣ) :
    H = ⊤ := by
  have hcard : Fintype.card (ZMod q)ˣ ≤ 1 := by
    rw [ZMod.card_units_eq_totient]
    interval_cases q <;> simp at *
  have : Subsingleton (ZMod q)ˣ := Fintype.card_le_one_iff_subsingleton.1 hcard
  exact eq_top_iff.2 fun a _ => (Subsingleton.elim a 1) ▸ H.one_mem

/-- If the small units generate, every proper subgroup misses a unit of residue
`≤ (21/5) log² q`. -/
theorem bach_of_closure (q : ℕ) [NeZero q]
    (hgen : 3 ≤ q → Subgroup.closure (smallUnits q (yOf 21 5 q)) = ⊤)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2 := by
  by_cases hq : q ≤ 2
  · exact absurd (subgroup_eq_top_of_le_two hq H) hH
  have htop := hgen (by omega)
  by_contra hcon
  push_neg at hcon
  apply hH
  rw [eq_top_iff, ← htop, Subgroup.closure_le]
  intro u hu
  by_contra huH
  have h1 := hcon u huH
  have h2 : ((u : ZMod q).val : ℝ) ≤ yOf 21 5 q := by exact_mod_cast hu
  have h3 := yOf_le 21 5 q (by norm_num) (NeZero.ne q)
  have : ((21 : ℕ) / (5 : ℕ) : ℝ) = 21 / 5 := by norm_num
  rw [this] at h3
  linarith

end J2
