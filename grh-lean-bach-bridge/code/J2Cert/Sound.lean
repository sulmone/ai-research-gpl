-- SPDX-License-Identifier: GPL-3.0-only
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl).
-- `smallUnits` restates `Ankeny.Checker.smallUnits` of conjectures/ankeny-grh/Ankeny/Checker.lean of
-- senamakel/conjectures-lean at commit f34a5482921096c7f0a7c40e43aca1dc21987635 (GPL-3.0);
-- modified 2026-11-27 (namespace J2). The rest of this file is new.
import Mathlib
import J2Cert.Check

/-!
# Soundness of the certificate checker (`J2Cert/Check.lean`)

`checkQs_sound`: if `checkQs pm gt n lo l = true` and the prime table `(pm, gt)` is valid
(`TableOK pm gt`), then for every `q ∈ [lo, lo + n)` with `q ≥ 3` the units of residue
`≤ yOf 21 5 q` generate `(ZMod q)ˣ`.

`tableOK_of_cert` and `tabOK_sound`: the table is valid if every block of `tabOK` succeeds (Lucas certificates,
by strong induction on the prime).
-/

namespace J2

open Subgroup

/-! ### Arithmetic of the executable functions -/

lemma powModAux_cast (m : ℕ) : ∀ fuel b e acc, e ≤ fuel →
    ((powModAux m fuel b e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e
  | 0, b, e, acc, h => by simp [powModAux, Nat.le_zero.1 h]
  | fuel + 1, b, e, acc, h => by
    by_cases he : e = 0
    · simp [powModAux, he]
    · simp only [powModAux, if_neg he]
      rw [powModAux_cast m fuel _ _ _ (by omega)]
      have hde : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      split_ifs with ho
      · rw [ho] at hde
        conv_rhs => rw [hde]
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        ring
      · have h0 : e % 2 = 0 := by omega
        rw [h0] at hde
        conv_rhs => rw [hde]
        simp only [ZMod.natCast_mod, Nat.cast_mul]
        ring

lemma powMod_cast (b e m : ℕ) : ((powMod b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_cast m e _ e 1 le_rfl]
  simp [ZMod.natCast_mod]

/-- The word as a natural number (no reduction). -/
def wordNat : List ℕ → List ℕ → ℕ
  | s :: gs, a :: as => s ^ a * wordNat gs as
  | _, _ => 1

lemma wordVal_cast (D : ℕ) : ∀ gs as, ((wordVal D gs as : ℕ) : ZMod D) = (wordNat gs as : ZMod D)
  | s :: gs, a :: as => by
    simp only [wordVal, wordNat, ZMod.natCast_mod, Nat.cast_mul, powMod_cast, Nat.cast_pow,
      wordVal_cast D gs as]
  | [], _ => by simp [wordVal, wordNat]
  | _ :: _, [] => by simp [wordVal, wordNat]

/-! ### Small units and the word unit -/

/-- The units of residue `≤ y` (same as ankeny-grh's `Ankeny.Checker.smallUnits`). -/
def smallUnits (q y : ℕ) : Set (ZMod q)ˣ := {u | (u : ZMod q).val ≤ y}

lemma word_mem (q y : ℕ) [NeZero q] : ∀ gs as, (∀ s ∈ gs, s ≤ y ∧ Nat.Coprime s q) →
    ∃ u ∈ Subgroup.closure (smallUnits q y), (u : ZMod q) = (wordNat gs as : ZMod q)
  | s :: gs, a :: as, h => by
    obtain ⟨hy, hc⟩ := h s List.mem_cons_self
    obtain ⟨w, hw, hwv⟩ := word_mem q y gs as fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨ZMod.unitOfCoprime s hc ^ a * w, mul_mem (pow_mem (subset_closure ?_) _) hw, ?_⟩
    · change ((ZMod.unitOfCoprime s hc : (ZMod q)ˣ) : ZMod q).val ≤ y
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans hy
    · simp [wordNat, hwv]
  | [], _, _ => ⟨1, one_mem _, by simp [wordNat]⟩
  | _ :: _, [], _ => ⟨1, one_mem _, by simp [wordNat]⟩

lemma unitsMap_coe {q D : ℕ} (hD : D ∣ q) (u : (ZMod q)ˣ) (x : ℕ) (hu : (u : ZMod q) = x) :
    ((ZMod.unitsMap hD u : (ZMod D)ˣ) : ZMod D) = x := by
  rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast hD]

lemma mem_ker_unitsMap {q d : ℕ} (hd : d ∣ q) (u : (ZMod q)ˣ) (x : ℕ) (hu : (u : ZMod q) = x)
    (hx : x % d = 1 % d) : u ∈ (ZMod.unitsMap hd).ker := by
  rw [MonoidHom.mem_ker, Units.ext_iff, unitsMap_coe hd u x hu, Units.val_one]
  have := (ZMod.natCast_eq_natCast_iff' x 1 d).2 hx
  simpa using this

lemma ker_le_ker {q d D : ℕ} (hd : d ∣ D) (hD : D ∣ q) :
    (ZMod.unitsMap hD).ker ≤ (ZMod.unitsMap (hd.trans hD)).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  rw [← ZMod.unitsMap_comp hd hD, MonoidHom.comp_apply, hu, map_one]

/-! ### Counting -/

lemma card_step {G H : Type*} [Group G] [Group H] [Finite G] (A : Subgroup G) (f : G →* H)
    {x : G} (hx : x ∈ A) : orderOf (f x) * Nat.card (A ⊓ f.ker : Subgroup G) ≤ Nat.card A := by
  set g : A →* H := f.comp A.subtype
  have hker : g.ker = (A ⊓ f.ker).subgroupOf A := by
    ext y
    simp [g, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, y.2]
  have h1 := Subgroup.card_mul_index g.ker
  rw [Subgroup.index_ker, hker] at h1
  have h2 : Nat.card ((A ⊓ f.ker).subgroupOf A) = Nat.card (A ⊓ f.ker : Subgroup G) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [h2] at h1
  have hfin : Finite g.range := Finite.of_surjective (g.rangeRestrict) g.rangeRestrict_surjective
  have h3 : orderOf (f x) ≤ Nat.card g.range := by
    rw [← Nat.card_zpowers]
    apply Subgroup.card_le_of_le
    rw [Subgroup.zpowers_le]
    exact ⟨⟨x, hx⟩, rfl⟩
  calc orderOf (f x) * Nat.card (A ⊓ f.ker : Subgroup G)
      ≤ Nat.card g.range * Nat.card (A ⊓ f.ker : Subgroup G) := Nat.mul_le_mul_right _ h3
    _ = Nat.card A := by rw [← h1, mul_comm]

/-! ### The prime table -/

/-- The table is valid: every `p` in it is prime and `gOf gt p` is a primitive root mod `p`. -/
def TableOK (pm gt : ℕ) : Prop :=
  ∀ p, isP pm p = true → p.Prime ∧ orderOf ((gOf gt p : ℕ) : ZMod p) = p - 1

/-! ### One step of the chain -/

section Chain

variable (q y : ℕ) [NeZero q]

/-- `|K ∩ ker(→ (ZMod d)ˣ)|`, `K` the closure of the small units. -/
noncomputable def cK {d : ℕ} (hd : d ∣ q) : ℕ :=
  Nat.card (Subgroup.closure (smallUnits q y) ⊓ (ZMod.unitsMap hd).ker : Subgroup (ZMod q)ˣ)

lemma cK_step {d D : ℕ} (hdD : d ∣ D) (hD : D ∣ q) {u : (ZMod q)ˣ}
    (hu : u ∈ Subgroup.closure (smallUnits q y)) (hud : u ∈ (ZMod.unitsMap (hdD.trans hD)).ker) :
    orderOf (ZMod.unitsMap hD u) * cK q y hD ≤ cK q y (hdD.trans hD) := by
  have := card_step (Subgroup.closure (smallUnits q y) ⊓ (ZMod.unitsMap (hdD.trans hD)).ker)
    (ZMod.unitsMap hD) (x := u) ⟨hu, hud⟩
  have heq : Subgroup.closure (smallUnits q y) ⊓ (ZMod.unitsMap (hdD.trans hD)).ker ⊓
      (ZMod.unitsMap hD).ker = Subgroup.closure (smallUnits q y) ⊓ (ZMod.unitsMap hD).ker := by
    rw [inf_assoc, inf_eq_right.2 (ker_le_ker hdD hD)]
  rw [heq] at this
  exact this

lemma cK_mono {d D : ℕ} (hdD : d ∣ D) (hD : D ∣ q) : cK q y hD ≤ cK q y (hdD.trans hD) := by
  apply Subgroup.card_le_of_le
  exact inf_le_inf_left _ (ker_le_ker hdD hD)

end Chain

/-! ### Soundness of `stepsOK` -/

lemma stepsOK_dvd (pm gt q r : ℕ) (gs : List ℕ) :
    ∀ t d l l', stepsOK pm gt q r gs t d l = some l' → d ∣ q
  | 0, d, l, l', h => by
    simp only [stepsOK] at h
    split_ifs at h with h1
    exact h1 ▸ dvd_rfl
  | t + 1, d, [], l', h => by simp [stepsOK] at h
  | t + 1, d, p :: l, l', h => by
    simp only [stepsOK] at h
    split_ifs at h <;> first
      | exact (Nat.dvd_mul_right d p).trans (stepsOK_dvd pm gt q r gs t _ _ _ h)
      | simp at h

lemma orderOf_eq_of_newPrime {q d p : ℕ} (hD : d * p ∣ q) (u : (ZMod q)ˣ) (x g : ℕ)
    (hu : ((ZMod.unitsMap hD u : (ZMod (d * p))ˣ) : ZMod (d * p)) = x) (hp : p.Prime) (hpd : ¬ p ∣ d) (hx1 : x % d = 1 % d)
    (hxg : x % p = g % p) (hg : orderOf (g : ZMod p) = p - 1) :
    orderOf (ZMod.unitsMap hD u) = p - 1 := by
  rw [← hg, orderOf_eq_orderOf_iff]
  intro n
  have hcop : Nat.Coprime d p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd))
  have e1 : ((x : ZMod (d * p))) ^ n = 1 ↔ x ^ n ≡ 1 [MOD d * p] := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have e2 : ((g : ZMod p)) ^ n = 1 ↔ g ^ n ≡ 1 [MOD p] := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, hu, Units.val_one, e1, e2,
    ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  have h1 : x ^ n ≡ 1 [MOD d] := by
    have : x ≡ 1 [MOD d] := hx1
    simpa using this.pow n
  have h2 : x ^ n ≡ g ^ n [MOD p] := Nat.ModEq.pow n hxg
  constructor
  · rintro ⟨-, h⟩
    exact h2.symm.trans h
  · intro h
    exact ⟨h1, h2.trans h⟩

lemma orderOf_eq_of_repPrime {q d p : ℕ} (hD : d * p ∣ q) (u : (ZMod q)ˣ) (x : ℕ)
    (hu : ((ZMod.unitsMap hD u : (ZMod (d * p))ˣ) : ZMod (d * p)) = x) (hp : p.Prime) (hx1 : x % (d * p) ≠ 1 % (d * p))
    (hxp : powMod x p (d * p) % (d * p) = 1 % (d * p)) :
    orderOf (ZMod.unitsMap hD u) = p := by
  haveI := Fact.mk hp
  apply orderOf_eq_prime
  · rw [Units.ext_iff, Units.val_pow_eq_pow_val, hu, Units.val_one]
    have := (ZMod.natCast_eq_natCast_iff' _ 1 (d * p)).2 hxp
    rw [powMod_cast] at this
    simpa using this
  · rw [Ne, Units.ext_iff, hu, Units.val_one]
    intro h
    apply hx1
    have : ((x : ℕ) : ZMod (d * p)) = ((1 : ℕ) : ZMod (d * p)) := by simpa using h
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this

lemma wordVal_mod_eq {D x : ℕ} (gs as : List ℕ) (hD : x ∣ D) :
    wordVal D gs as % x = wordNat gs as % x := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have h := wordVal_cast D gs as
  have := congrArg (ZMod.cast : ZMod D → ZMod x) h
  rwa [ZMod.cast_natCast hD, ZMod.cast_natCast hD] at this

theorem stepsOK_sound {pm gt : ℕ} (hT : TableOK pm gt) (q r : ℕ) [NeZero q] (gs : List ℕ)
    (hgs : ∀ s ∈ gs, s ≤ yOf 21 5 q ∧ Nat.Coprime s q) :
    ∀ t d l l', stepsOK pm gt q r gs t d l = some l' → ∀ hd : d ∣ q,
      d.totient * cK q (yOf 21 5 q) hd ≤ Nat.card (Subgroup.closure (smallUnits q (yOf 21 5 q))) →
      q.totient ≤ Nat.card (Subgroup.closure (smallUnits q (yOf 21 5 q)))
  | 0, d, l, l', h, hd, hc => by
    simp only [stepsOK] at h
    split_ifs at h with h1
    subst h1
    have : 1 ≤ cK d (yOf 21 5 d) hd := by
      unfold cK
      exact Nat.one_le_iff_ne_zero.2 (Nat.card_pos (α := (_ : Subgroup (ZMod d)ˣ))).ne'
    nlinarith
  | t + 1, d, [], l', h, _, _ => by simp [stepsOK] at h
  | t + 1, d, p :: l, l', h, hd, hc => by
    set y := yOf 21 5 q
    set K := Subgroup.closure (smallUnits q y)
    simp only [stepsOK] at h
    by_cases hP : isP pm p = true
    swap
    · simp [hP] at h
    rw [if_pos hP] at h
    have hp := (hT p hP).1
    by_cases hdp : d % p = 0
    · rw [if_pos hdp] at h
      split_ifs at h with hc3
      obtain ⟨h1, h2, h3⟩ := hc3
      have hDq : d * p ∣ q := stepsOK_dvd pm gt q r gs t _ _ _ h
      apply stepsOK_sound hT q r gs hgs t (d * p) _ l' h hDq
      obtain ⟨u, huK, huv⟩ := word_mem q y gs (l.take r) hgs
      have hx1 : wordNat gs (l.take r) % d = 1 % d := by
        rw [← wordVal_mod_eq gs _ (Nat.dvd_mul_right d p)]; exact h1
      have huk : u ∈ (ZMod.unitsMap ((Nat.dvd_mul_right d p).trans hDq)).ker :=
        mem_ker_unitsMap _ u _ huv hx1
      have hstep := cK_step q y (Nat.dvd_mul_right d p) hDq huK huk
      have hord : orderOf (ZMod.unitsMap hDq u) = p := by
        refine orderOf_eq_of_repPrime hDq u (wordVal (d * p) gs (l.take r)) ?_ hp h2 h3
        rw [unitsMap_coe hDq u _ huv, wordVal_cast]
      rw [hord] at hstep
      have htot : (d * p).totient = p * d.totient := by
        rw [mul_comm]; exact Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hdp)
      rw [htot]
      calc p * d.totient * cK q y hDq = d.totient * (p * cK q y hDq) := by ring
        _ ≤ d.totient * cK q y hd := Nat.mul_le_mul_left _ hstep
        _ ≤ _ := hc
    · rw [if_neg hdp] at h
      have hpd : ¬ p ∣ d := fun h' => hdp (Nat.mod_eq_zero_of_dvd h')
      have hcop : Nat.Coprime d p :=
        Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)
      by_cases hp2 : p = 2
      · rw [if_pos hp2] at h
        have hDq : d * p ∣ q := stepsOK_dvd pm gt q r gs t _ _ _ h
        apply stepsOK_sound hT q r gs hgs t (d * p) _ l' h hDq
        have htot : (d * p).totient = d.totient := by
          rw [Nat.totient_mul hcop, hp2, Nat.totient_two, mul_one]
        rw [htot]
        exact (Nat.mul_le_mul_left _ (cK_mono q y (Nat.dvd_mul_right d p) hDq)).trans hc
      · rw [if_neg hp2] at h
        split_ifs at h with hc3
        obtain ⟨h1, h2⟩ := hc3
        have hDq : d * p ∣ q := stepsOK_dvd pm gt q r gs t _ _ _ h
        apply stepsOK_sound hT q r gs hgs t (d * p) _ l' h hDq
        obtain ⟨u, huK, huv⟩ := word_mem q y gs (l.take r) hgs
        have hx1 : wordNat gs (l.take r) % d = 1 % d := by
          rw [← wordVal_mod_eq gs _ (Nat.dvd_mul_right d p)]; exact h1
        have hxg : wordNat gs (l.take r) % p = gOf gt p % p := by
          rw [← wordVal_mod_eq gs _ (Nat.dvd_mul_left p d)]; exact h2
        have huk : u ∈ (ZMod.unitsMap ((Nat.dvd_mul_right d p).trans hDq)).ker :=
          mem_ker_unitsMap _ u _ huv hx1
        have hstep := cK_step q y (Nat.dvd_mul_right d p) hDq huK huk
        have hord : orderOf (ZMod.unitsMap hDq u) = p - 1 :=
          orderOf_eq_of_newPrime hDq u _ (gOf gt p) (unitsMap_coe hDq u _ huv) hp hpd hx1 hxg
            (hT p hP).2
        rw [hord] at hstep
        have htot : (d * p).totient = (p - 1) * d.totient := by
          rw [Nat.totient_mul hcop, Nat.totient_prime hp, mul_comm]
        rw [htot]
        calc (p - 1) * d.totient * cK q y hDq = d.totient * ((p - 1) * cK q y hDq) := by ring
          _ ≤ d.totient * cK q y hd := Nat.mul_le_mul_left _ hstep
          _ ≤ _ := hc

/-! ### Soundness of `qOK` and `checkQs` -/

theorem closure_eq_top_of_card {q y : ℕ} [NeZero q]
    (h : q.totient ≤ Nat.card (Subgroup.closure (smallUnits q y))) :
    Subgroup.closure (smallUnits q y) = ⊤ := by
  apply Subgroup.eq_top_of_le_card
  rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem qOK_sound {pm gt : ℕ} (hT : TableOK pm gt) (q : ℕ) (hq : 3 ≤ q) (l l' : List ℕ)
    (h : qOK pm gt q l = some l') :
    haveI : NeZero q := ⟨by omega⟩
    Subgroup.closure (smallUnits q (yOf 21 5 q)) = ⊤ := by
  haveI : NeZero q := ⟨by omega⟩
  match l, h with
  | [], h => simp [qOK] at h
  | r :: l, h =>
    simp only [qOK] at h
    split_ifs at h with hc
    obtain ⟨-, hall⟩ := hc
    have hgs : ∀ s ∈ l.take r, s ≤ yOf 21 5 q ∧ Nat.Coprime s q := by
      intro s hs
      have := List.all_eq_true.1 hall s hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this
    split at h
    · rename_i t l'' _
      apply closure_eq_top_of_card
      refine stepsOK_sound hT q r (l.take r) hgs t 1 l'' l' h (one_dvd q) ?_
      rw [Nat.totient_one, one_mul]
      exact Subgroup.card_le_of_le inf_le_left
    · simp at h

theorem checkQs_sound {pm gt : ℕ} (hT : TableOK pm gt) :
    ∀ n lo l, checkQs pm gt n lo l = true → ∀ q, lo ≤ q → q < lo + n → (hq : 3 ≤ q) →
      haveI : NeZero q := ⟨by omega⟩
      Subgroup.closure (smallUnits q (yOf 21 5 q)) = ⊤
  | 0, lo, l, _, q, h1, h2, _ => by omega
  | n + 1, lo, l, h, q, h1, h2, hq => by
    simp only [checkQs] at h
    split_ifs at h with hlo
    · by_cases hql : q = lo
      · omega
      · exact checkQs_sound hT n (lo + 1) l h q (by omega) (by omega) hq
    · split at h
      · rename_i l' hl'
        by_cases hql : q = lo
        · subst hql; exact qOK_sound hT q hq l l' hl'
        · exact checkQs_sound hT n (lo + 1) l' h q (by omega) (by omega) hq
      · simp at h

/-! ### Soundness of the prime table -/

lemma facOK_sound {pm p g : ℕ} (hIH : ∀ ℓ < p, isP pm ℓ = true → ℓ.Prime) :
    ∀ n acc l l', facOK pm p g n acc l = some l' → ∀ r, r.Prime → r ∣ p - 1 →
      r ∣ acc ∨ (g : ZMod p) ^ ((p - 1) / r) ≠ 1
  | 0, acc, l, l', h, r, _, hr => by
    simp only [facOK] at h
    split_ifs at h with h1
    exact Or.inl (h1 ▸ hr)
  | n + 1, acc, [], l', h, _, _, _ => by simp [facOK] at h
  | n + 1, acc, [_], l', h, _, _, _ => by simp [facOK] at h
  | n + 1, acc, ℓ :: e :: l, l', h, r, hr, hrd => by
    simp only [facOK] at h
    split_ifs at h with h1
    obtain ⟨hlp, hlP, hpow⟩ := h1
    rcases facOK_sound hIH n (acc * ℓ ^ e) l l' h r hr hrd with h2 | h2
    · rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | h3
      · exact Or.inl h3
      · have hl := hIH ℓ hlp hlP
        have : r = ℓ := (Nat.prime_dvd_prime_iff_eq hr hl).1 (hr.dvd_of_dvd_pow h3)
        subst this
        right
        intro h4
        apply hpow
        rw [← ZMod.natCast_eq_natCast_iff', powMod_cast]
        simpa using h4
    · exact Or.inr h2

/-- What one table entry certifies. -/
def LucasCert (pm gt p : ℕ) : Prop :=
  2 ≤ p ∧ ((gOf gt p : ℕ) : ZMod p) ^ (p - 1) = 1 ∧
    ((∀ ℓ < p, isP pm ℓ = true → ℓ.Prime) →
      ∀ r, r.Prime → r ∣ p - 1 → ((gOf gt p : ℕ) : ZMod p) ^ ((p - 1) / r) ≠ 1)

theorem tabOK_sound {pm gt : ℕ} : ∀ n lo l, tabOK pm gt n lo l = true →
    ∀ p, lo ≤ p → p < lo + n → isP pm p = true → LucasCert pm gt p
  | 0, lo, l, _, p, h1, h2, _ => by omega
  | n + 1, lo, l, h, p, h1, h2, hp => by
    simp only [tabOK] at h
    by_cases hP : isP pm lo = true
    · rw [if_pos hP] at h
      split_ifs at h with hc
      obtain ⟨h2p, hpow⟩ := hc
      split at h
      · rename_i nf l'
        split at h
        · rename_i l'' hf
          by_cases hpl : p = lo
          · subst hpl
            refine ⟨h2p, ?_, fun hIH r hr hrd => ?_⟩
            · rw [← powMod_cast]
              have := (ZMod.natCast_eq_natCast_iff' _ 1 p).2 hpow
              simpa using this
            · rcases facOK_sound hIH nf 1 l' l'' hf r hr hrd with h3 | h3
              · exact absurd (Nat.le_of_dvd one_pos h3) (by have := hr.two_le; omega)
              · exact h3
          · exact tabOK_sound n (lo + 1) l'' h p (by omega) (by omega) hp
        · simp at h
      · simp at h
    · rw [if_neg hP] at h
      by_cases hpl : p = lo
      · subst hpl; exact absurd hp hP
      · exact tabOK_sound n (lo + 1) l h p (by omega) (by omega) hp

theorem tableOK_of_cert {pm gt : ℕ} (h : ∀ p, isP pm p = true → LucasCert pm gt p) :
    TableOK pm gt := by
  have hprime : ∀ p, isP pm p = true → p.Prime := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      obtain ⟨h2, hpow, hdiv⟩ := h p hp
      exact lucas_primality p _ hpow (hdiv fun ℓ hl hlP => ih ℓ hl hlP)
  intro p hp
  obtain ⟨h2, hpow, hdiv⟩ := h p hp
  refine ⟨hprime p hp, ?_⟩
  exact orderOf_eq_of_pow_and_pow_div_prime (by omega) hpow
    (hdiv fun ℓ _ hlP => hprime ℓ hlP)

lemma isP_lt {pm p : ℕ} (h : isP pm p = true) : p < 131072 := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end J2
