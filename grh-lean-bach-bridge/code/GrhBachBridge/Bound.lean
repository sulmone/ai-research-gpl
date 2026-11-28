-- SPDX-License-Identifier: GPL-3.0-only
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl).
-- `subgroup_eq_top_of_le_two` is adapted from `Ankeny.subgroup_eq_top_of_le_two` in
-- conjectures/ankeny-grh/Ankeny/Finite.lean of senamakel/conjectures-lean at commit
-- f34a5482921096c7f0a7c40e43aca1dc21987635 (GPL-3.0); modified 2026-11-27 (restated for this file).
import Ankeny.Numerics
import GrhConsequences.Miller.Bach

/-!
# Bach's subgroup bound from GRH with standard axioms only

Ankeny's `bach_of_GRH` (constant `21/5`) covers moduli `q < 2^17` by eight `native_decide`
computations. We do not import those. We use only its analytic branch
(`Ankeny.bach_of_numericOK`, `Ankeny.numericOK_of_ge`, for `q ≥ 2^17`) and cover `q < 2^17`
by a trivial argument: a unit outside `H` has least residue `< q`, and `q ≤ 1100 (log q)²`
for `2 ≤ q < 2^17`. The price is the constant `cBridge = 1100` in place of `21/5`.
(`GrhBachBridge/Sharp.lean` recovers `21/5` with kernel-checked certificates for `q < 2^17`;
the constant-1100 theorems here need no certificates.)

Then we translate Ankeny's predicate (a unit outside `H`) into package A's predicate
`Miller.BachSubgroupBound` (a positive integer `a` such that no unit equal to `a` lies in `H`).
Ankeny's predicate implies package A's (`ours_of_ankeny`); the converse holds for package A's
coprime form (`coprime_iff_ankeny`); see README.md, "The two subgroup predicates".
-/

namespace GrhBachBridge

open Real

/-- The constant of this bridge. -/
noncomputable abbrev cBridge : ℝ := 1100

lemma cBach_le_cBridge : Ankeny.cBach ≤ cBridge := by norm_num [Ankeny.cBach, cBridge]

/-- Ankeny's predicate is monotone in the constant. -/
theorem ankeny_mono {c c' : ℝ} (h : Ankeny.BachSubgroupBound c) (hc : c ≤ c') :
    Ankeny.BachSubgroupBound c' := by
  intro q _ H hH
  obtain ⟨a, haH, hle⟩ := h q H hH
  exact ⟨a, haH, hle.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

/-- `q ≤ 1100 (log q)²` for `2 ≤ q < 2^17`. Dyadic split: with `k = ⌊log₂ q⌋ ∈ [1, 16]`,
`q < 2^(k+1)` and `log q ≥ k log 2 > 0.693 k`. -/
lemma small_le (q : ℕ) (h2 : 2 ≤ q) (hq : q < 2 ^ 17) : (q : ℝ) ≤ cBridge * Real.log q ^ 2 := by
  set k := Nat.log 2 q with hk
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
  have hk16 : k ≤ 16 := Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hq)
  have hlt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hpow : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hl2 := Real.log_two_gt_d9
  have hkl : (k : ℝ) * 0.6931471803 ≤ Real.log q :=
    le_trans (mul_le_mul_of_nonneg_left hl2.le (by positivity)) hlog
  have hq' : (q : ℝ) < 2 ^ (k + 1) := by exact_mod_cast hlt
  have hsq : ((k : ℝ) * 0.6931471803) ^ 2 ≤ Real.log q ^ 2 :=
    pow_le_pow_left₀ (by positivity) hkl 2
  have key : (2 : ℝ) ^ (k + 1) ≤ cBridge * ((k : ℝ) * 0.6931471803) ^ 2 := by
    interval_cases k <;> norm_num [cBridge]
  nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ cBridge by norm_num [cBridge])]

/-- `(ZMod q)ˣ` has no proper subgroup for `q ≤ 2` (same proof as `Ankeny.subgroup_eq_top_of_le_two`,
which lives in a file we do not import). -/
lemma subgroup_eq_top_of_le_two {q : ℕ} [NeZero q] (hq : q ≤ 2) (H : Subgroup (ZMod q)ˣ) :
    H = ⊤ := by
  have hcard : Fintype.card (ZMod q)ˣ ≤ 1 := by
    rw [ZMod.card_units_eq_totient]
    interval_cases q <;> simp at *
  have : Subsingleton (ZMod q)ˣ := Fintype.card_le_one_iff_subsingleton.1 hcard
  exact eq_top_iff.2 fun a _ => (Subsingleton.elim a 1) ▸ H.one_mem

/-- The small range, with no computation: a unit outside `H` has least residue `< q`. -/
theorem bach_small_trivial (q : ℕ) [NeZero q] (hq : q < 2 ^ 17) (H : Subgroup (ZMod q)ˣ)
    (hH : H ≠ ⊤) : ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ cBridge * Real.log q ^ 2 := by
  obtain ⟨a, haH⟩ : ∃ a : (ZMod q)ˣ, a ∉ H := by
    by_contra hall
    push_neg at hall
    exact hH (eq_top_iff.2 fun a _ => hall a)
  have h2 : 2 ≤ q := by
    by_contra h
    exact hH (subgroup_eq_top_of_le_two (by omega) H)
  refine ⟨a, haH, ?_⟩
  have hv : (a : ZMod q).val < q := ZMod.val_lt _
  have : ((a : ZMod q).val : ℝ) ≤ q := by exact_mod_cast hv.le
  exact this.trans (small_le q h2 hq)

/-- **Bach's subgroup bound from GRH, constant 1100, standard axioms only** (Ankeny's form). -/
theorem bach_cBridge_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    Ankeny.BachSubgroupBound cBridge := by
  intro q _ H hH
  by_cases hq : q < 2 ^ 17
  · exact bach_small_trivial q hq H hH
  · obtain ⟨a, haH, hle⟩ :=
      Ankeny.bach_of_numericOK hGRH q (Ankeny.numericOK_of_ge q (not_lt.1 hq)) H hH
    exact ⟨a, haH, hle.trans (mul_le_mul_of_nonneg_right cBach_le_cBridge (sq_nonneg _))⟩

/-- **Ankeny's predicate implies package A's coprime predicate** (for any constant). The least
residue of a unit outside `H` is a positive integer, coprime to `n`, and every unit equal to it
is that unit. -/
theorem coprime_of_ankeny {c : ℝ} (h : Ankeny.BachSubgroupBound c) :
    Miller.BachSubgroupBoundCoprime c := by
  intro n hn H hH
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨u, huH, hle⟩ := h n H hH
  refine ⟨(u : ZMod n).val, ?_, hle, ?_, ?_⟩
  · rw [Nat.pos_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
    exact u.ne_zero
  · exact (ZMod.isUnit_iff_coprime _ _).1 (by simpa using u.isUnit)
  · intro v hv
    have : v = u := Units.ext (by simpa using hv)
    exact this ▸ huH

/-- **Ankeny's predicate implies package A's predicate** (for any constant). -/
theorem ours_of_ankeny {c : ℝ} (h : Ankeny.BachSubgroupBound c) : Miller.BachSubgroupBound c :=
  (coprime_of_ankeny h).toBachSubgroupBound

/-- **Converse for the coprime form**: package A's coprime predicate implies Ankeny's, with the
same constant. So `Miller.BachSubgroupBoundCoprime c ↔ Ankeny.BachSubgroupBound c`. (Package A's
plain `Miller.BachSubgroupBound` is weaker: a non-unit `a` counts as omitted.) -/
theorem ankeny_of_coprime {c : ℝ} (h : Miller.BachSubgroupBoundCoprime c) :
    Ankeny.BachSubgroupBound c := by
  intro q _ H hH
  have h2 : 1 < q := by
    by_contra h1
    exact hH (subgroup_eq_top_of_le_two (by omega) H)
  obtain ⟨a, -, hle, hcop, haH⟩ := h q h2 H hH
  refine ⟨ZMod.unitOfCoprime a hcop, haH _ rfl, le_trans ?_ hle⟩
  have : ((ZMod.unitOfCoprime a hcop : ZMod q)).val ≤ a := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact Nat.mod_le a q
  exact_mod_cast this

theorem coprime_iff_ankeny {c : ℝ} :
    Miller.BachSubgroupBoundCoprime c ↔ Ankeny.BachSubgroupBound c :=
  ⟨ankeny_of_coprime, coprime_of_ankeny⟩

/-- Package A's GRH statement and Ankeny's (Erdos985's) are the same `Prop` (both are verbatim
copies of grh-lean's `Statements.lean`). -/
theorem grh_A_iff_erdos985 :
    CharSum.DirichletLNonvanishingRightOfHalf ↔ Erdos985.DirichletLNonvanishingRightOfHalf :=
  Iff.rfl

/-- **The analytic step of package A, closed:** `Miller.BachFromGRH 1100`. -/
theorem bachFromGRH_cBridge : Miller.BachFromGRH cBridge :=
  fun hGRH => ours_of_ankeny (bach_cBridge_of_GRH hGRH)

/-- The coprime form, from GRH. -/
theorem bachCoprime_of_GRH (hGRH : CharSum.DirichletLNonvanishingRightOfHalf) :
    Miller.BachSubgroupBoundCoprime cBridge :=
  coprime_of_ankeny (bach_cBridge_of_GRH hGRH)

end GrhBachBridge
