import Mathlib

open scoped BigOperators
open Complex DirichletCharacter

namespace DirichletSmoothing.IntegerReal

noncomputable def rampSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n * ((x : ℂ) - n)

theorem rampSum_eq_sum_positive_part (a : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x)
    {k : ℕ} (hk : ⌊x⌋₊ + 1 ≤ k) :
    rampSum a x = ∑ n ∈ Finset.range k, a n * ((max (x - n) 0 : ℝ) : ℂ) := by
  unfold rampSum
  calc
    _ = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n * ((max (x - n) 0 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnf : n ≤ ⌊x⌋₊ := by simpa using Finset.mem_range.mp hn
      have hnR : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnf
      rw [max_eq_left (sub_nonneg.mpr (hnR.trans (Nat.floor_le hx)))]
      push_cast
      rfl
    _ = _ := by
      refine Finset.sum_subset (Finset.range_mono hk) ?_
      intro n _ hn
      have hnf : ⌊x⌋₊ + 1 ≤ n := le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
      have hnR : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hnf
      rw [max_eq_right (sub_nonpos.mpr ((Nat.lt_floor_add_one x).le.trans hnR)), ofReal_zero, mul_zero]

theorem rampSum_nat (a : ℕ → ℂ) (k : ℕ) :
    rampSum a k = ∑ n ∈ Finset.range k, a n * ((k : ℂ) - n) := by
  simp [rampSum, Finset.sum_range_succ]

private theorem rampSum_nat_succ (a : ℕ → ℂ) (k : ℕ) :
    rampSum a ((k : ℝ) + 1) =
      ∑ n ∈ Finset.range (k + 1), a n * (((k : ℝ) + 1 : ℝ) - n) := by
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, rampSum_nat]
  simp

theorem rampSum_affine (a : ℕ → ℂ) (x : ℝ) :
    let k := ⌊x⌋₊
    let θ := x - (k : ℝ)
    rampSum a x =
      ((1 - θ : ℝ) : ℂ) * rampSum a k + (θ : ℂ) * rampSum a ((k : ℝ) + 1) := by
  dsimp
  rw [rampSum_nat_succ]
  have hleft : rampSum a (⌊x⌋₊ : ℝ) =
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n * ((⌊x⌋₊ : ℂ) - n) := by simp [rampSum]
  rw [hleft, rampSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

noncomputable def centered (a : ℕ → ℂ) (δ x : ℝ) : ℂ :=
  rampSum a x - ((δ * x^2 / 2 : ℝ) : ℂ)

theorem centered_affine (a : ℕ → ℂ) (δ x : ℝ) :
    let k := ⌊x⌋₊
    let θ := x - (k : ℝ)
    centered a δ x =
      ((1 - θ : ℝ) : ℂ) * centered a δ k +
      (θ : ℂ) * centered a δ ((k : ℝ) + 1) +
      ((δ * θ * (1 - θ) / 2 : ℝ) : ℂ) := by
  dsimp [centered]
  rw [rampSum_affine]
  push_cast
  ring

theorem centered_real_of_nat
    (a : ℕ → ℂ) {δ C L : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : ∀ k : ℕ, 1 ≤ k → ‖centered a δ k‖ ≤ C * (k * Real.sqrt k) * L)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖centered a δ x‖ ≤ 4 * C * (x * Real.sqrt x) * L + 1 / 8 := by
  let k := ⌊x⌋₊
  let θ := x - k
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hx)
  have hθ : 0 ≤ θ := sub_nonneg.mpr hkx
  have hθ' : θ ≤ 1 := by linarith [Nat.lt_floor_add_one x]
  have hnext : (k : ℝ) + 1 ≤ 2 * x := by linarith
  have hsqrt : Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt x := by
    have h₁ : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have h₂ : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    by_contra! hh
    have hp := mul_pos (sub_pos.mpr hh)
      (show 0 < Real.sqrt ((k : ℝ) + 1) + 2 * Real.sqrt x by positivity)
    nlinarith
  have hka : (k : ℝ) * Real.sqrt k ≤ 4 * (x * Real.sqrt x) := by
    have hn : (k : ℝ) ≤ 2 * x := by linarith
    have hs : Real.sqrt k ≤ 2 * Real.sqrt x :=
      (Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)).trans hsqrt
    calc
      _ ≤ (2 * x) * (2 * Real.sqrt x) := mul_le_mul hn hs (by positivity) (by positivity)
      _ = _ := by ring
  have hkb : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤ 4 * (x * Real.sqrt x) := by
    calc
      _ ≤ (2 * x) * (2 * Real.sqrt x) := mul_le_mul hnext hsqrt (by positivity) (by positivity)
      _ = _ := by ring
  let M := 4 * C * (x * Real.sqrt x) * L
  have hnorm0 : ‖centered a δ k‖ ≤ M := by
    refine (h k hk).trans ?_
    dsimp [M]
    calc
      _ ≤ C * (4 * (x * Real.sqrt x)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hka hC) hL
      _ = _ := by ring
  have hnorm1' : ‖centered a δ ((k : ℝ) + 1)‖ ≤
      C * (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) * L := by
    simpa [Nat.cast_add] using h (k + 1) (by omega)
  have hnorm1 : ‖centered a δ ((k : ℝ) + 1)‖ ≤ M := by
    refine hnorm1'.trans ?_
    dsimp [M]
    calc
      _ ≤ C * (4 * (x * Real.sqrt x)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkb hC) hL
      _ = _ := by ring
  have hc0 : 0 ≤ δ * θ * (1 - θ) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hδ hθ) (sub_nonneg.mpr hθ')) (by norm_num)
  have hc1 : δ * θ * (1 - θ) / 2 ≤ 1 / 8 := by
    have hp : 0 ≤ θ * (1 - θ) := mul_nonneg hθ (sub_nonneg.mpr hθ')
    nlinarith [mul_le_mul_of_nonneg_right hδ' hp, sq_nonneg (θ - 1 / 2)]
  rw [centered_affine]
  change ‖((1 - θ : ℝ) : ℂ) * centered a δ k +
      (θ : ℂ) * centered a δ ((k : ℝ) + 1) + ((δ * θ * (1 - θ) / 2 : ℝ) : ℂ)‖ ≤ M + 1 / 8
  refine (norm_add_le _ _).trans ?_
  apply add_le_add
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hθ'), Real.norm_of_nonneg hθ]
    calc
      _ ≤ (1 - θ) * M + θ * M :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm0 (sub_nonneg.mpr hθ'))
          (mul_le_mul_of_nonneg_left hnorm1 hθ)
      _ = _ := by ring
  · rw [Complex.norm_real, Real.norm_of_nonneg hc0]
    exact hc1


open ArithmeticFunction

noncomputable def coefficients {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ((Λ n : ℝ) : ℂ) * χ n

noncomputable def normalizedSum {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range k, (Λ n : ℂ) * χ n * (1 - (n : ℂ) / k)

/-- The conclusion of the upstream Ankeny theorem after supplying GRH. -/
def AnkenyIntegerBound : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
    ∀ k : ℕ, 1 ≤ k →
      ‖normalizedSum χ k‖ ≤ (√(k : ℝ) + 2 + 3 / k) * ((2 / 3) * (Real.log N + 5 / 3))
        + (Real.log k + 1) + 0.6

/-- The conclusion of the upstream Erdos985 theorem after supplying GRH. -/
def ZetaIntegerBound : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    |∑ n ∈ Finset.range k, (Λ n : ℝ) * (1 - (n : ℝ) / k) - k / 2| ≤ √k / 20 + 3

private theorem rampSum_eq_mul_normalized {N k : ℕ} (χ : DirichletCharacter ℂ N)
    (hk : 1 ≤ k) :
    rampSum (coefficients χ) k = (k : ℂ) * normalizedSum χ k := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [rampSum_nat, normalizedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [coefficients]
  field_simp

private theorem norm_one_le_sqrt {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Real.sqrt k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simpa using Real.sqrt_le_sqrt hkR

private theorem log_norm_le {N k : ℕ} [NeZero N] (hk : 1 ≤ k) :
    (√(k : ℝ) + 2 + 3 / k) * ((2 / 3) * (Real.log N + 5 / 3)) +
        (Real.log k + 1) + 0.6 ≤
      (4 + 12 / Real.log 2) * Real.sqrt k * Real.log (2 * N) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hs := norm_one_le_sqrt hk
  have h3 : (3 : ℝ) / k ≤ 3 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hfac : Real.sqrt k + 2 + 3 / k ≤ 6 * Real.sqrt k := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlogN' : Real.log N ≤ Real.log (2 * N) := Real.log_le_log (by linarith) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  have hlogk : Real.log k ≤ 2 * Real.sqrt k := by
    have ht := Real.log_le_rpow_div (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (by norm_num : (0 : ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at ht
    linarith
  have h12 : (12 : ℝ) ≤ 12 / Real.log 2 * Real.log (2 * N) := by
    calc
      12 = 12 / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl2 (by positivity)
  have hNmul := mul_le_mul_of_nonneg_right hlogN' (Real.sqrt_nonneg k)
  have h12mul := mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg k)
  have hm := mul_le_mul_of_nonneg_right hfac
    (by positivity : 0 ≤ (2 / 3) * (Real.log (N : ℝ) + 5 / 3))
  linarith

private theorem zeta_centered_norm {k : ℕ} (hk : 1 ≤ k) :
    ‖centered (coefficients (1 : DirichletCharacter ℂ 1)) 1 k‖ =
      (k : ℝ) * |∑ n ∈ Finset.range k, (Λ n : ℝ) * (1 - (n : ℝ) / k) - k / 2| := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold centered
  rw [rampSum_eq_mul_normalized _ hk]
  have he : normalizedSum (1 : DirichletCharacter ℂ 1) k =
      ((∑ n ∈ Finset.range k, (Λ n : ℝ) * (1 - (n : ℝ) / k) : ℝ) : ℂ) := by
    unfold normalizedSum
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]
  rw [he]
  have hn : (k : ℂ) * ↑(∑ n ∈ Finset.range k, (Λ n : ℝ) * (1 - (n : ℝ) / ↑k)) -
      ((1 * (k : ℝ)^2 / 2 : ℝ) : ℂ) =
      (((k : ℝ) * (∑ n ∈ Finset.range k, (Λ n : ℝ) * (1 - (n : ℝ) / k) - k / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

theorem primitive_centered_nat (hA : AnkenyIntegerBound) (hZ : ZetaIntegerBound)
    (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖centered (coefficients χ) (if N = 1 then 1 else 0) k‖ ≤
      (4 + 12 / Real.log 2) * (k * Real.sqrt k) * Real.log (2 * N) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hN : N = 1
  · subst N
    have hχ1 : χ = 1 := DirichletCharacter.level_one χ
    subst χ
    simp only [ite_true]; rw [zeta_centered_norm hk]
    have hs := norm_one_le_sqrt hk
    have hz := mul_le_mul_of_nonneg_left (hZ k hk) (Nat.cast_nonneg (α := ℝ) k)
    have hcoef : (4 + 12 / Real.log 2) * Real.log 2 = 4 * Real.log 2 + 12 := by field_simp
    simp only [Nat.cast_one, mul_one]
    calc
      _ ≤ (k : ℝ) * (Real.sqrt k / 20 + 3) := hz
      _ ≤ _ := by
        have hsmall : Real.sqrt k / 20 + 3 ≤ 12 * Real.sqrt k := by linarith
        have hlarge : 12 * Real.sqrt k ≤ (4 * Real.log 2 + 12) * Real.sqrt k := by
          gcongr
          linarith
        calc
          _ ≤ (k : ℝ) * ((4 * Real.log 2 + 12) * Real.sqrt k) :=
            mul_le_mul_of_nonneg_left (hsmall.trans hlarge) (Nat.cast_nonneg _)
          _ = _ := by rw [← hcoef]; ring
  · have hχ1 : χ ≠ 1 := by
      intro hh
      apply hN
      subst χ
      simpa [IsPrimitive, conductor_one] using hχ.symm
    simp only [hN, ite_false]
    simp only [centered, zero_mul, zero_div, ofReal_zero, sub_zero, rampSum_eq_mul_normalized _ hk,
      norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (k : ℝ) * ((4 + 12 / Real.log 2) * Real.sqrt k * Real.log (2 * N)) :=
        mul_le_mul_of_nonneg_left ((hA N χ hχ hχ1 k hk).trans (log_norm_le hk)) (Nat.cast_nonneg _)
      _ = _ := by ring

theorem primitive_centered_real (hA : AnkenyIntegerBound) (hZ : ZetaIntegerBound)
    (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (x : ℝ) (hx : 1 ≤ x) :
    ‖centered (coefficients χ) (if N = 1 then 1 else 0) x‖ ≤
      (16 + 49 / Real.log 2) * (x * Real.sqrt x) * Real.log (2 * N) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hl2 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hscale : 1 ≤ (1 / Real.log 2) * (x * Real.sqrt x) * Real.log (2 * N) := by
    have ho : 1 ≤ x * Real.sqrt x := by nlinarith
    calc
      1 = (1 / Real.log 2) * 1 * Real.log 2 := by field_simp
      _ ≤ _ := by gcongr
  have hδ : 0 ≤ (if N = 1 then 1 else 0 : ℝ) := by split <;> norm_num
  have hδ' : (if N = 1 then 1 else 0 : ℝ) ≤ 1 := by split <;> norm_num
  refine (centered_real_of_nat (coefficients χ) hδ hδ' (by positivity) (hlog2.le.trans hl2)
    (primitive_centered_nat hA hZ N χ hχ) hx).trans ?_
  convert add_le_add_left (le_trans (by norm_num : (1 : ℝ) / 8 ≤ 1) hscale)
    (4 * (4 + 12 / Real.log 2) * (x * Real.sqrt x) * Real.log (2 * N)) using 1 <;> ring


end DirichletSmoothing.IntegerReal
