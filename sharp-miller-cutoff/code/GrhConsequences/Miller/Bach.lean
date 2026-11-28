import GrhConsequences.Miller.Group
import GrhConsequences.CharSum

/-!
# Bach's Miller-witness bound, reduced to the subgroup lemma

`BachSubgroupBound C` is the analytic input (Ankeny; Bach 1990 with `C = 2`, on GRH for
Dirichlet characters mod `n`): every proper subgroup of `(ZMod n)ˣ` omits some positive
integer `a ≤ C (log n)^2`. "Omits" means: no unit of `ZMod n` equal to `a` lies in `H`
(so an `a` sharing a factor with `n` counts as omitted, as in Bach's statement
"the least prime not lying in H").
-/

namespace Miller

open Real CharSum

/-- The analytic hypothesis: every proper subgroup `H` of `(ZMod n)ˣ`, `n > 1`, omits a
positive integer `a ≤ C (log n)^2`.

"Omits" means: no unit equal to `a` mod `n` lies in `H`. So an `a` that shares a factor with
`n` is omitted by every `H`. This is the form of Bach 1990, Theorem 2 ("Let G be a nontrivial
subgroup of Z/(m)* such that n ∈ G for all positive n < x. Then x < 2(log m)²"), where a
non-unit `n` is never in `G`. It is weaker than the unit form `UnitSubgroupBound`, which asks
for a unit outside `H` (Bach's Theorem 3 has constant 3 for that form); see
`bachSubgroupBound_of_unit`. Example: mod 6 with `H = {1}`, `a = 2` is omitted here, while the
least unit outside `H` is 5. -/
def BachSubgroupBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ u : (ZMod n)ˣ, (u : ZMod n) = a → u ∉ H

/-- The variant with `a` coprime to `n` (Bach's `3 (log n)^2` form). -/
def BachSubgroupBoundCoprime (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ C * Real.log n ^ 2 ∧ a.Coprime n ∧
      ∀ u : (ZMod n)ˣ, (u : ZMod n) = a → u ∉ H

/-- The standard (unit) form: every proper subgroup of `(ZMod n)ˣ` omits a *unit* whose least
residue is `≤ C (log n)²`. (This is how `Ankeny.BachSubgroupBound` is stated in the
ankeny-grh project; we state it here in our own words.) -/
def UnitSubgroupBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : (ZMod n)ˣ, a ∉ H ∧ ((a : ZMod n).val : ℝ) ≤ C * Real.log n ^ 2

/-- The unit form implies ours, with the same constant. -/
theorem bachSubgroupBound_of_unit {C : ℝ} (h : UnitSubgroupBound C) : BachSubgroupBound C := by
  intro n hn H hH
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨a, haH, hle⟩ := h n H hH
  refine ⟨(a : ZMod n).val, ?_, hle, ?_⟩
  · rcases Nat.eq_zero_or_pos (a : ZMod n).val with h0 | h0
    · exfalso
      have h00 : (a : ZMod n) = 0 := (ZMod.val_eq_zero _).mp h0
      haveI : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
      exact a.ne_zero h00
    · exact h0
  · intro u hu
    have : u = a := Units.ext (by rw [hu, ZMod.natCast_zmod_val])
    rw [this]; exact haH

lemma BachSubgroupBoundCoprime.toBachSubgroupBound {C : ℝ}
    (h : BachSubgroupBoundCoprime C) : BachSubgroupBound C := by
  intro n hn H hH
  obtain ⟨a, ha0, hab, -, haH⟩ := h n hn H hH
  exact ⟨a, ha0, hab, haH⟩

/-- `a` is a Miller witness for `n`: not a strong liar for the decomposition
`n - 1 = 2^s d`, `d` odd (which is unique, see `twoPow_mul_odd_unique`). -/
def IsMillerWitness (n : ℕ) (a : ZMod n) : Prop :=
  ∀ s d : ℕ, n - 1 = 2 ^ s * d → Odd d → ¬ IsStrongLiar n s d a

lemma twoPow_mul_odd_unique {s d s' d' : ℕ} (hd : Odd d) (hd' : Odd d')
    (h : 2 ^ s * d = 2 ^ s' * d') : s = s' ∧ d = d' := by
  have hv : ∀ t e : ℕ, Odd e → padicValNat 2 (2 ^ t * e) = t := by
    intro t e he
    have he0 : e ≠ 0 := by rintro rfl; simp at he
    rw [padicValNat.mul (by positivity) he0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by simpa [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] using he)]
    simp
  have hs : s = s' := by rw [← hv s d hd, h, hv s' d' hd']
  subst hs
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

/-- **Bach's bound for Miller's test, conditional on the subgroup lemma.** Every odd
composite `n` has a Miller witness `a` with `0 < a ≤ C (log n)^2`. -/
theorem exists_small_millerWitness {C : ℝ} (hB : BachSubgroupBound C) (n : ℕ) (hn : 1 < n)
    (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ C * Real.log n ^ 2 ∧ IsMillerWitness n (a : ZMod n) := by
  obtain ⟨s, d, hd, hsd⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  obtain ⟨H, hH, hliar⟩ := strongLiars_le_proper_subgroup n s d hn hodd hnp hsd hd
  obtain ⟨a, ha0, hab, haH⟩ := hB n hn H hH
  refine ⟨a, ha0, hab, ?_⟩
  intro s' d' hsd' hd' hl
  obtain ⟨rfl, rfl⟩ := twoPow_mul_odd_unique hd hd' (hsd.symm.trans hsd')
  have hu : IsUnit (a : ZMod n) := isUnit_of_isStrongLiar hd.pos hl
  exact haH hu.unit rfl (hliar hu.unit (by simpa using hl))

/-- The case `C = 2` (Bach 1990's constant). -/
theorem exists_millerWitness_le_two_log_sq (hB : BachSubgroupBound 2) (n : ℕ) (hn : 1 < n)
    (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 2 * Real.log n ^ 2 ∧ IsMillerWitness n (a : ZMod n) :=
  exists_small_millerWitness hB n hn hodd hnp

/-- Sanity check on the definition: `1` is never a Miller witness. -/
lemma one_not_millerWitness (n : ℕ) (hn : 1 < n) : ¬ IsMillerWitness n 1 := by
  intro h
  obtain ⟨s, d, hd, hsd⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  exact h s d hsd hd (Or.inl (one_pow d))

/-! ### The same reduction gives the least ℓ-th power nonresidue mod p -/

/-- The kernel of `x ↦ x^k` on `(ZMod p)ˣ`, i.e. `{x | x^k = 1}`. -/
def powKer (n k : ℕ) : Subgroup (ZMod n)ˣ := (powMonoidHom k : (ZMod n)ˣ →* (ZMod n)ˣ).ker

/-- For prime `p` and prime `ℓ ∣ p - 1`, the subgroup `{x | x^((p-1)/ℓ) = 1}` is proper. -/
lemma powKer_ne_top (p ℓ : ℕ) [hp : Fact p.Prime] (hℓ : ℓ.Prime) (hdiv : ℓ ∣ p - 1) :
    powKer p ((p - 1) / ℓ) ≠ ⊤ := by
  intro htop
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
  have hgk : g ^ ((p - 1) / ℓ) = 1 := by
    have : g ∈ powKer p ((p - 1) / ℓ) := htop ▸ Subgroup.mem_top g
    simpa [powKer] using this
  have hdvd := orderOf_dvd_of_pow_eq_one hgk
  rw [hord] at hdvd
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hlt : (p - 1) / ℓ < p - 1 := Nat.div_lt_self hp1 hℓ.one_lt
  have hpos : 0 < (p - 1) / ℓ := Nat.div_pos (Nat.le_of_dvd hp1 hdiv) hℓ.pos
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- **The nonresidue bound from the subgroup bound.** For prime `p` and prime `ℓ ∣ p - 1`, some
positive `a ≤ C (log p)^2` has `a^((p-1)/ℓ) ≠ 1` in `ZMod p` (an `ℓ`-th power nonresidue
when `p ∤ a`). -/
theorem exists_small_nonresidue {C : ℝ} (hB : BachSubgroupBound C) (p ℓ : ℕ)
    [hp : Fact p.Prime] (hℓ : ℓ.Prime) (hdiv : ℓ ∣ p - 1) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ C * Real.log p ^ 2 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  obtain ⟨a, ha0, hab, haH⟩ := hB p hp.out.one_lt _ (powKer_ne_top p ℓ hℓ hdiv)
  refine ⟨a, ha0, hab, fun h => ?_⟩
  have hk : (p - 1) / ℓ ≠ 0 := by
    have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
    exact (Nat.div_pos (Nat.le_of_dvd hp1 hdiv) hℓ.pos).ne'
  have hu : IsUnit (a : ZMod p) := IsUnit.of_pow_eq_one h hk
  apply haH hu.unit rfl
  show hu.unit ^ ((p - 1) / ℓ) = 1
  exact Units.ext (by simpa using h)

/-- Unit form, from the coprime variant: an `ℓ`-th power nonresidue unit. -/
theorem exists_small_nonresidue_unit {C : ℝ} (hB : BachSubgroupBoundCoprime C) (p ℓ : ℕ)
    [hp : Fact p.Prime] (hℓ : ℓ.Prime) (hdiv : ℓ ∣ p - 1) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ C * Real.log p ^ 2 ∧ a.Coprime p ∧
      ∃ u : (ZMod p)ˣ, (u : ZMod p) = a ∧ u ^ ((p - 1) / ℓ) ≠ 1 := by
  obtain ⟨a, ha0, hab, hcop, haH⟩ := hB p hp.out.one_lt _ (powKer_ne_top p ℓ hℓ hdiv)
  refine ⟨a, ha0, hab, hcop, ZMod.unitOfCoprime a hcop, rfl, fun h => ?_⟩
  exact haH _ rfl (by simpa [powKer] using h)

/-! ### Composition with grh-lean's statement

`CharSum.DirichletLNonvanishingRightOfHalf` is grh-lean's `Statements.lean` definition, copied
verbatim (commit 72fead1). `bridge/GrhBridge/Miller.lean` (built against grh-lean) discharges it
with grh-lean's theorem `LFunction_ne_zero_of_half_lt_re`. -/

/-- The one missing analytic step: Bach's subgroup bound from GRH for Dirichlet L-functions. -/
def BachFromGRH (C : ℝ) : Prop := DirichletLNonvanishingRightOfHalf → BachSubgroupBound C

/-- **Deterministic Miller test under GRH.** Given GRH (grh-lean's theorem) and the analytic
step `BachFromGRH 2`, every odd composite `n` has a Miller witness `a ≤ 2 (log n)^2`. -/
theorem miller_witness_of_grh (hGRH : DirichletLNonvanishingRightOfHalf)
    (hBach : BachFromGRH 2) (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 2 * Real.log n ^ 2 ∧ IsMillerWitness n (a : ZMod n) :=
  exists_millerWitness_le_two_log_sq (hBach hGRH) n hn hodd hnp

end Miller
