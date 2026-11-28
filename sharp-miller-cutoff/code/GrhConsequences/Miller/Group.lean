import Mathlib

/-!
# Miller's reduction (group-theory part)

For an odd composite `n` with `n - 1 = 2^s * d`, `d` odd, every strong liar is a unit of
`ZMod n`, and the strong liars lie in a proper subgroup of `(ZMod n)ˣ`.
-/

namespace Miller

/-- `a` is a strong liar for `n` with respect to the decomposition `n - 1 = 2^s * d`:
`a^d = 1` or `a^(2^i d) = -1` for some `i < s`.  A Miller witness is a non-liar. -/
def IsStrongLiar (n s d : ℕ) (a : ZMod n) : Prop :=
  a ^ d = 1 ∨ ∃ i < s, a ^ (2 ^ i * d) = -1

instance (n s d : ℕ) (a : ZMod n) : Decidable (IsStrongLiar n s d a) := by
  unfold IsStrongLiar; infer_instance

/-- The subgroup `{a | a^m = 1 ∨ a^m = -1}` of `(ZMod n)ˣ`. -/
def pmOneSubgroup (n m : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {a | a ^ m = 1 ∨ a ^ m = -1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;> simp [mul_pow, ha, hb]
  inv_mem' := by
    rintro a (ha | ha) <;> simp [inv_pow, ha]

/-- A strong liar is a unit (for `d > 0`). -/
lemma isUnit_of_isStrongLiar {n s d : ℕ} (hd : 0 < d) {a : ZMod n}
    (h : IsStrongLiar n s d a) : IsUnit a := by
  rcases h with h | ⟨i, -, h⟩
  · exact IsUnit.of_pow_eq_one h hd.ne'
  · have h2 : a ^ (2 ^ i * d * 2) = 1 := by rw [pow_mul, h]; norm_num
    exact IsUnit.of_pow_eq_one h2 (by positivity)

/-- If `x * x = 0` in a commutative ring then `(1 + x)^m = 1 + m x`. -/
lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] {x : R} (hx : x * x = 0) (m : ℕ) :
    (1 + x) ^ m = 1 + (m : R) * x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (k : R) * hx

/-- Prime-power case: for `n = p^e`, `e ≥ 2`, `p` odd, and `p ∤ m`, some unit has `a^m ≠ ±1`. -/
lemma exists_not_pm_one_primePow (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 2 ≤ e)
    (hm : ¬ p ∣ m) :
    ∃ a : (ZMod (p ^ e))ˣ, a ^ m ≠ 1 ∧ a ^ m ≠ -1 := by
  set x : ZMod (p ^ e) := ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) with hxdef
  have hxx : x * x = 0 := by
    rw [hxdef, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
    exact pow_dvd_pow p (by omega)
  have hunit : (1 + x) * (1 - x) = 1 := by linear_combination -hxx
  let a : (ZMod (p ^ e))ˣ := ⟨1 + x, 1 - x, hunit, by rw [mul_comm]; exact hunit⟩
  have hpow : ((a ^ m : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = 1 + (m : ZMod (p ^ e)) * x := by
    rw [Units.val_pow_eq_pow_val]
    exact one_add_pow_of_sq_zero hxx m
  refine ⟨a, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun u : (ZMod (p ^ e))ˣ => (u : ZMod (p ^ e))) h
    simp only [hpow, Units.val_one] at h'
    have h0 : (((m * p ^ (e - 1) : ℕ)) : ZMod (p ^ e)) = 0 := by
      push_cast; rw [hxdef] at h'; push_cast at h'; linear_combination h'
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hpe : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [hpe, mul_comm m] at h0
    exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h0)
  · intro h
    have h' := congrArg (fun u : (ZMod (p ^ e))ˣ => (u : ZMod (p ^ e))) h
    simp only [hpow, Units.val_neg, Units.val_one] at h'
    have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have h2 := congrArg (ZMod.castHom hdvd (ZMod p)) h'
    have hx0 : (ZMod.castHom hdvd (ZMod p)) x = 0 := by
      rw [hxdef, map_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self p (by omega)
    simp only [map_add, map_one, map_mul, map_natCast, hx0, mul_zero, add_zero, map_neg] at h2
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)

/-- Two-coprime-factor case, via the Chinese remainder theorem: if some unit `b` has
`b^m = -1`, then some unit `a` has `a^m ≠ ±1`. -/
lemma exists_not_pm_one_coprime (u v m : ℕ) (hc : u.Coprime v) (hu : 2 < u) (hv : 2 < v)
    (b : (ZMod (u * v))ˣ) (hb : b ^ m = -1) :
    ∃ a : (ZMod (u * v))ˣ, a ^ m ≠ 1 ∧ a ^ m ≠ -1 := by
  have : Fact (2 < u) := ⟨hu⟩
  have : Fact (2 < v) := ⟨hv⟩
  let e := ZMod.chineseRemainder hc
  let E : (ZMod (u * v))ˣ ≃* (ZMod u)ˣ × (ZMod v)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  have hEneg : E (-1) = (-1, -1) := by
    ext <;> simp [E, MulEquiv.prodUnits, e]
  refine ⟨E.symm ((E b).1, 1), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun x => (E x).1) h
    simp only [map_pow, MulEquiv.apply_symm_apply, Prod.pow_fst, map_one, Prod.fst_one] at h1
    have h2 : (E b).1 ^ m = -1 := by
      have := congrArg (fun x => (E x).1) hb
      simpa [map_pow, hEneg] using this
    rw [h2] at h1
    have := congrArg (fun x : (ZMod u)ˣ => (x : ZMod u)) h1
    simp at this
    exact ZMod.neg_one_ne_one this
  · intro h
    have h1 := congrArg (fun x => (E x).2) h
    simp only [map_pow, MulEquiv.apply_symm_apply, Prod.pow_snd, one_pow, hEneg] at h1
    have := congrArg (fun x : (ZMod v)ˣ => (x : ZMod v)) h1
    simp at this
    exact ZMod.neg_one_ne_one this.symm

/-- An odd composite `n > 1` is `u * v` with coprime `u, v > 2`, or `p^e` with `p` an odd
prime and `e ≥ 2`. -/
lemma oddComposite_cases (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    (∃ u v, n = u * v ∧ u.Coprime v ∧ 2 < u ∧ 2 < v) ∨
    (∃ p e, p.Prime ∧ p ≠ 2 ∧ 2 ≤ e ∧ n = p ^ e) := by
  have hn0 : n ≠ 0 := by omega
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hoddp : ∀ r, r.Prime → r ∣ n → 2 < r := by
    intro r hr hrn
    have h2 := hr.two_le
    rcases h2.lt_or_eq with h | h
    · exact h
    · subst h; omega
  by_cases hpp : IsPrimePow n
  · right
    obtain ⟨p, e, hp, he, rfl⟩ := hpp
    rw [← Nat.prime_iff] at hp
    refine ⟨p, e, hp, ?_, ?_, rfl⟩
    · exact (hoddp p hp (dvd_pow_self p he.ne')).ne'
    · by_contra h
      have : e = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
  · left
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hq : ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ p := by
      by_contra hcon
      push Not at hcon
      exact hpp (isPrimePow_iff_unique_prime_dvd.mpr
        ⟨p, ⟨hp, hpn⟩, fun q hq => hcon q hq.1 hq.2⟩)
    obtain ⟨q, hq, hqn, hqp⟩ := hq
    refine ⟨p ^ n.factorization p, n / p ^ n.factorization p,
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm, ?_, ?_, ?_⟩
    · exact (Nat.coprime_ordCompl hp hn0).pow_left _
    · have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpn
      calc 2 < p := hoddp p hp hpn
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp.pos h1
    · have hcop : q.Coprime (p ^ n.factorization p) :=
        ((Nat.coprime_primes hq hp).mpr hqp).pow_right _
      have hqv : q ∣ n / p ^ n.factorization p := by
        apply hcop.dvd_of_dvd_mul_left
        rw [Nat.ordProj_mul_ordCompl_eq_self]
        exact hqn
      have hv0 : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn0
      exact lt_of_lt_of_le (hoddp q hq hqn) (Nat.le_of_dvd hv0 hqv)

/-- For odd composite `n`, `m ∣ n - 1`, and a unit `b` with `b^m = -1`, some unit `a` has
`a^m ≠ 1` and `a^m ≠ -1`. -/
lemma exists_not_pm_one (n m : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime)
    (hm : m ∣ n - 1) (b : (ZMod n)ˣ) (hb : b ^ m = -1) :
    ∃ a : (ZMod n)ˣ, a ^ m ≠ 1 ∧ a ^ m ≠ -1 := by
  rcases oddComposite_cases n hn hodd hnp with ⟨u, v, rfl, hc, hu, hv⟩ |
    ⟨p, e, hp, hp2, he, rfl⟩
  · exact exists_not_pm_one_coprime u v m hc hu hv b hb
  · apply exists_not_pm_one_primePow p e m hp hp2 he
    intro hpm
    have h1 : p ∣ p ^ e - 1 := dvd_trans hpm hm
    have h2 : p ∣ p ^ e := dvd_pow_self p (by omega)
    have h3 : p ∣ 1 := by
      have := Nat.dvd_sub h2 h1
      rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

lemma mem_pmOneSubgroup {n m : ℕ} {a : (ZMod n)ˣ} :
    a ∈ pmOneSubgroup n m ↔ a ^ m = 1 ∨ a ^ m = -1 := Iff.rfl

/-- **Miller's reduction.** For odd composite `n > 1` with `n - 1 = 2^s * d`, `d` odd, the
strong liars (as units) lie in a proper subgroup `H` of `(ZMod n)ˣ`. Concretely
`H = {a | a^m = ±1}` with `m = 2^k d`, `k < s` maximal such that some unit `b` has
`b^(2^k d) = -1`. -/
theorem strongLiars_le_proper_subgroup (n s d : ℕ) (hn : 1 < n) (hodd : Odd n)
    (hnp : ¬ n.Prime) (hsd : n - 1 = 2 ^ s * d) (hd : Odd d) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧
      ∀ a : (ZMod n)ˣ, IsStrongLiar n s d (a : ZMod n) → a ∈ H := by
  classical
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · obtain ⟨k, hk⟩ := hd
      obtain ⟨j, hj⟩ := hodd
      simp at hsd
      omega
    · exact h
  let P : ℕ → Prop := fun i => ∃ b : (ZMod n)ˣ, b ^ (2 ^ i * d) = -1
  have hP0 : P 0 := ⟨-1, by simpa using hd.neg_one_pow⟩
  have hk : P (Nat.findGreatest P (s - 1)) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hks : Nat.findGreatest P (s - 1) ≤ s - 1 := Nat.findGreatest_le _
  have hle : ∀ i, i ≤ s - 1 → P i → i ≤ Nat.findGreatest P (s - 1) :=
    fun i hi hPi => Nat.le_findGreatest hi hPi
  generalize Nat.findGreatest P (s - 1) = k at hk hks hle
  refine ⟨pmOneSubgroup n (2 ^ k * d), ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hk
    intro htop
    have hm : 2 ^ k * d ∣ n - 1 := by
      rw [hsd]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) d
    obtain ⟨a, h1, h2⟩ := exists_not_pm_one n _ hn hodd hnp hm b hb
    have : a ∈ pmOneSubgroup n (2 ^ k * d) := htop ▸ Subgroup.mem_top a
    rcases mem_pmOneSubgroup.mp this with h | h
    · exact h1 h
    · exact h2 h
  · intro a ha
    rw [mem_pmOneSubgroup]
    rcases ha with h | ⟨i, his, h⟩
    · left
      have h' : a ^ d = 1 := Units.ext (by simpa using h)
      rw [mul_comm, pow_mul, h', one_pow]
    · have h' : a ^ (2 ^ i * d) = -1 := Units.ext (by simpa using h)
      have hik : i ≤ k := hle i (by omega) ⟨a, h'⟩
      rcases hik.lt_or_eq with hlt | rfl
      · left
        have : 2 ^ k * d = 2 ^ i * d * 2 ^ (k - i) := by
          rw [mul_comm (2 ^ i) d, mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, mul_comm]
        rw [this, pow_mul, h']
        exact Even.neg_one_pow (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      · right; exact h'

end Miller
