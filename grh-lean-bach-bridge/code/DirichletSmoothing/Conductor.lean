import Mathlib

open Finset DirichletCharacter
open scoped ArithmeticFunction
namespace DirichletSmoothing
noncomputable section

/-- A noncoprime prime-power term in the sharp sum divides a single common power of the modulus. -/
theorem bad_support {q M n : ℕ} (hn : n ≤ M)
    (hbad : ¬ n.Coprime q) (hw : ArithmeticFunction.vonMangoldt n ≠ 0) :
    n ∣ q ^ Nat.log 2 M := by
  obtain ⟨k, hk, hkpos, p, _, rfl, hp⟩ :=
    (isPrimePow_nat_iff_bounded_log _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hw)
  have hnp : ¬p.Coprime q := by
    intro h
    exact hbad ((Nat.coprime_pow_left_iff hkpos p q).mpr h)
  have hdiv : p ∣ q := by
    by_contra hd
    exact hnp (hp.coprime_iff_not_dvd.mpr hd)
  exact pow_dvd_pow_of_dvd_of_le hdiv (hk.trans (Nat.log_mono_right hn))

/-- A uniform bound for all von Mangoldt terms removed at primes of the larger modulus. -/
theorem bad_mass (q M : ℕ) (hq : q ≠ 0) :
    ∑ n ∈ (range (M+1)).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n
      ≤ Nat.log 2 M * Real.log q := by
  classical
  let S := (range (M+1)).filter (fun n => ¬ n.Coprime q)
  let w := ArithmeticFunction.vonMangoldt
  have sub : (S.filter (fun n => w n ≠ 0)) ⊆ (q ^ Nat.log 2 M).divisors := by
    intro n h
    rcases mem_filter.mp h with ⟨hs, hw⟩
    rcases mem_filter.mp hs with ⟨hm, hb⟩
    exact Nat.mem_divisors.mpr ⟨bad_support (by have := mem_range.mp hm; omega) hb hw, pow_ne_zero _ hq⟩
  calc ∑ n ∈ S, w n = ∑ n ∈ S.filter (fun n => w n ≠ 0), w n := by
         symm
         exact sum_subset (filter_subset _ _) (fun n h hn => by simpa [h] using hn)
       _ ≤ ∑ n ∈ (q ^ Nat.log 2 M).divisors, w n :=
         sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
       _ = _ := by rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]

def psi1 {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ range (⌊x⌋₊+1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * ((x : ℂ)-n)

theorem level_error {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    (ψ : DirichletCharacter ℂ d) {x : ℝ} (hx : 0 ≤ x) :
    ‖psi1 (changeLevel hd ψ) x - psi1 ψ x‖ ≤
      x * (Nat.log 2 ⌊x⌋₊ * Real.log q) := by
  classical
  let χ := changeLevel hd ψ
  let w := ArithmeticFunction.vonMangoldt
  let D := fun n : ℕ => (w n : ℂ) * χ n * ((x : ℂ)-n) - (w n : ℂ) * ψ n * ((x : ℂ)-n)
  let I := range (⌊x⌋₊ + 1)
  have equal (n : ℕ) (h : n.Coprime q) : χ n = ψ n := by
    have h' := ψ.changeLevel_eq_cast_of_dvd' hd (a := (n : ℤ)) (by exact_mod_cast h.isCoprime)
    simpa [χ] using h'
  calc ‖psi1 (changeLevel hd ψ) x - psi1 ψ x‖ = ‖∑ n ∈ I, D n‖ := by
         simp only [psi1, ← sum_sub_distrib]; rfl
       _ ≤ ∑ n ∈ I, ‖D n‖ := norm_sum_le _ _
       _ ≤ ∑ n ∈ I, (if n.Coprime q then 0 else x * w n) := by
         apply sum_le_sum
         intro n hn
         have hn' : (n : ℝ) ≤ x := Nat.le_floor_iff hx |>.mp (by have := mem_range.mp hn; omega)
         by_cases h : n.Coprime q
         · rw [if_pos h]
           simp [D, equal n h]
         · have hnu : ¬IsUnit (n : ZMod q) := by simpa [ZMod.isUnit_iff_coprime] using h
           have hz : χ n = 0 := MulChar.map_nonunit _ hnu
           have habs : ‖(x : ℂ) - n‖ = x - n := by
             rw [← Complex.ofReal_natCast n, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr hn')]
           have h0 : 0 ≤ w n := ArithmeticFunction.vonMangoldt_nonneg
           simp only [D, hz, mul_zero, zero_mul, zero_sub, norm_neg, norm_mul, if_neg h,
             Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, habs]
           have hχ := ψ.norm_le_one (n : ZMod d)
           calc w n * ‖ψ ↑n‖ * (x - ↑n) ≤ w n * 1 * (x - ↑n) := by gcongr
                _ ≤ x * w n := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ ↑n) h0]
       _ = x * ∑ n ∈ I.filter (fun n => ¬ n.Coprime q), w n := by
         rw [mul_sum, sum_filter]; apply sum_congr rfl; intro n _; by_cases h : n.Coprime q <;> simp [h]
       _ ≤ _ := mul_le_mul_of_nonneg_left (bad_mass q ⌊x⌋₊ (NeZero.ne q)) hx

private theorem log2_floor_le {x : ℝ} (hx : 1 ≤ x) :
    (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ (2 / Real.log 2) * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hp : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
    calc _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
         _ ≤ _ := Nat.floor_le hx0
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) hp
  rw [Real.log_pow] at hlog
  have hsmall := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hsmall
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := (le_div_iff₀ htwo).mpr hlog
       _ ≤ _ := by rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ htwo.le; linarith

/-- The uniform conductor loss, with an explicit constant, for the unnormalized triangular sum. -/
theorem level_error_sqrt {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    (ψ : DirichletCharacter ℂ d) {x : ℝ} (hx : 1 ≤ x) :
    ‖psi1 (changeLevel hd ψ) x - psi1 ψ x‖ ≤
      (2/Real.log 2) * (x * Real.sqrt x) * Real.log q := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos q)
  have hx0 : 0 ≤ x := by linarith
  have hlog := Real.log_nonneg hq
  refine (level_error hd ψ hx0).trans ?_
  calc x * ((Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q) ≤
       x * ((2 / Real.log 2 * Real.sqrt x) * Real.log q) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (log2_floor_le hx) hlog) hx0
       _ = _ := by ring

open Classical in
/-- Centered at the pole contribution precisely for the principal character. -/
def center {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  if χ = 1 then (x : ℂ)^2 / 2 else 0

/-- A primitive, real-cutoff estimate (including conductor one) supplies all induced characters
    at every modulus at least two. -/
theorem all_of_primitive {C : ℝ} (hC : 0 ≤ C)
    (hprim : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ (x : ℝ), 1 ≤ x → ‖psi1 ψ x - center ψ x‖ ≤
        C * (x*Real.sqrt x) * Real.log (2*d)) :
    ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (x : ℝ),
      1 ≤ x → ‖psi1 χ x - center χ x‖ ≤
      (2*C + 2/Real.log 2) * (x*Real.sqrt x) * Real.log q := by
  intro q _ hq χ x hx
  let d := χ.conductor
  have hd : d ∣ q := χ.conductor_dvd_level
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  letI : NeZero d := ⟨hdpos.ne'⟩
  have hψ := hprim d χ.primitiveCharacter χ.primitiveCharacter_isPrimitive x hx
  have hrem := level_error_sqrt hd χ.primitiveCharacter hx
  rw [χ.changeLevel_primitiveCharacter] at hrem
  have hiff : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro he
      calc χ = (changeLevel χ.conductor_dvd_level) χ.primitiveCharacter :=
                 χ.changeLevel_primitiveCharacter.symm
           _ = 1 := by rw [he, changeLevel_one]
    · rintro rfl
      exact primitiveCharacter_one
  have hcent : center χ.primitiveCharacter x = center χ x := by
    by_cases h : χ = 1
    · simp [center, h, hiff.mpr h]
    · simp [center, h, mt hiff.mp h]
  rw [hcent] at hψ
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (d:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd
  have hlog : Real.log (2*(d:ℝ)) ≤ 2*Real.log q := by
    calc Real.log (2*(d:ℝ)) ≤ Real.log ((q:ℝ)^2) := by
           apply Real.log_le_log (by positivity)
           nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg q : (0:ℝ)≤q)]
         _ = 2*Real.log q := by rw [Real.log_pow]; norm_num
  have hx' : 0 ≤ x*Real.sqrt x := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  calc ‖psi1 χ x - center χ x‖ ≤ ‖psi1 χ x - psi1 χ.primitiveCharacter x‖ +
          ‖psi1 χ.primitiveCharacter x - center χ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ (2/Real.log 2)*(x*Real.sqrt x)*Real.log q +
            C*(x*Real.sqrt x)*Real.log (2*(d:ℝ)) := add_le_add hrem hψ
       _ ≤ (2/Real.log 2)*(x*Real.sqrt x)*Real.log q +
            C*(x*Real.sqrt x)*(2*Real.log q) :=
             add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hx'))
       _ = _ := by ring

end
end DirichletSmoothing

