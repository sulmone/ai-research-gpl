import DirichletSmoothing.MovingCutoff
import DirichletSmoothing.Sharp
import DirichletSmoothing.ZeroWindow
import Mathlib.NumberTheory.Chebyshev

open MeasureTheory Set
open scoped BigOperators
namespace DirichletSmoothing.Explicit

noncomputable def zeroTerm (m : ℂ → ℕ) (u : ℝ) (z : ℂ) : ℂ :=
  (m z : ℂ) * ((u : ℂ)^z / z)

noncomputable def movingZeros (Z : Set ℂ) (m : ℂ → ℕ) (u : ℝ) : ℂ :=
  ∑ᶠ z ∈ {z ∈ Z | |z.im| < u}, zeroTerm m u z

noncomputable def kernelMass (m : ℂ → ℕ) (z : ℂ) : ℝ :=
  (m z : ℝ) / (‖z‖ * ‖z + 1‖)

theorem movingZeros_integrable (Z : Set ℂ) (m : ℂ → ℕ) {x : ℝ} (hx : 2 ≤ x)
    (hf : {z ∈ Z | |z.im| < x}.Finite) (hr : ∀ z ∈ Z, z.re = 1 / 2) :
    IntervalIntegrable (movingZeros Z m) volume 2 x := by
  classical
  have heq : EqOn (movingZeros Z m)
      (fun u => ∑ z ∈ hf.toFinset, (Ioi |z.im|).indicator (fun u => zeroTerm m u z) u)
      (uIoc 2 x) := by
    intro u hu
    rw [uIoc_of_le hx] at hu
    have hfilter : (hf.toFinset.filter (fun z : ℂ => |z.im| < u) : Set ℂ) =
        {z ∈ Z | |z.im| < u} := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hu.2⟩, h.2⟩⟩
    simp only [movingZeros, ← hfilter, finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _),
      Finset.finite_toSet_toFinset, Finset.sum_filter, indicator_apply, mem_Ioi]
  refine IntervalIntegrable.congr_ae ?_ (ae_restrict_of_forall_mem measurableSet_uIoc heq.symm)
  let f := fun z : ℂ => (Ioi |z.im|).indicator (fun u => zeroTerm m u z)
  rw [show (fun u => ∑ z ∈ hf.toFinset, f z u) = ∑ z ∈ hf.toFinset, f z by
    funext u
    simp]
  apply IntervalIntegrable.sum
  intro z hz
  have hp : IntervalIntegrable (fun u : ℝ => (u : ℂ)^z) volume 2 x :=
    intervalIntegral.intervalIntegrable_cpow' (by linarith [hr z (hf.mem_toFinset.mp hz).1])
  have hterm := (hp.div_const z).const_mul (m z : ℂ)
  exact ⟨hterm.1.indicator measurableSet_Ioi, hterm.2.indicator measurableSet_Ioi⟩

theorem norm_integrated_zeros (Z : Set ℂ) (m : ℂ → ℕ) {x : ℝ} (hx : 2 ≤ x)
    (hf : {z ∈ Z | |z.im| < x}.Finite) (hr : ∀ z ∈ Z, z.re = 1 / 2) :
    ‖∫ u in (2 : ℝ)..x, movingZeros Z m u‖ ≤
      (2 * (x * Real.sqrt x)) * ∑ᶠ z ∈ {z ∈ Z | |z.im| < x}, kernelMass m z := by
  simp only [movingZeros, zeroTerm, integrate_zero_finsum Z m hx hf hr]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have hz' := hf.mem_toFinset.mp hz
  have ha : 0 < max (2 : ℝ) |z.im| := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hxa : max (2 : ℝ) |z.im| ≤ x := max_le hx hz'.2.le
  have hnorm (t : ℝ) (ht : 0 < t) : ‖(t : ℂ)^(z + 1)‖ = t * Real.sqrt t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.add_re, Complex.one_re, hr z hz'.1,
      Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  have hpow := norm_sub_le ((x : ℂ)^(z + 1)) ((max (2 : ℝ) |z.im| : ℝ)^(z + 1))
  rw [hnorm x (by linarith), hnorm _ ha] at hpow
  have hmono := mul_le_mul hxa (Real.sqrt_le_sqrt hxa) (Real.sqrt_nonneg _) (by positivity : 0 ≤ x)
  simp only [norm_mul, norm_div, Complex.norm_natCast, kernelMass]
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hnum : ‖(x : ℂ)^(z + 1) - ((max (2 : ℝ) |z.im| : ℝ) : ℂ)^(z + 1)‖ ≤
      2 * (x * Real.sqrt x) := hpow.trans (by linarith)
  simpa only [mul_comm (m z : ℝ)] using
    mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg (m z) : (0 : ℝ) ≤ m z)


noncomputable def sharp {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊u⌋₊ + 1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n

open Classical in
noncomputable def center {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ = 1 then 1 else 0

noncomputable def sharpCentered {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  sharp χ u - center χ * (u : ℂ)

noncomputable def smoothCentered {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  DirichletSmoothing.psi1 χ x - center χ * ((x : ℂ)^2 / 2)

private theorem sharp_integrable {q : ℕ} (χ : DirichletCharacter ℂ q) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (sharp χ) volume a b := by
  let c := fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n
  let f := fun n : ℕ => (Ici (n : ℝ)).indicator (fun _ : ℝ => c n)
  have hf (n : ℕ) : IntervalIntegrable (f n) volume a b := by
    have hc : IntervalIntegrable (fun _ : ℝ => c n) volume a b := intervalIntegrable_const
    exact ⟨hc.1.indicator measurableSet_Ici, hc.2.indicator measurableSet_Ici⟩
  have hsum : IntervalIntegrable (fun u => ∑ n ∈ Finset.range (⌊b⌋₊ + 1), f n u) volume a b := by
    rw [show (fun u => ∑ n ∈ Finset.range (⌊b⌋₊ + 1), f n u) =
      ∑ n ∈ Finset.range (⌊b⌋₊ + 1), f n by funext u; simp]
    exact IntervalIntegrable.sum _ (fun n _ => hf n)
  refine hsum.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc ?_)
  rw [uIoc_of_le hab]
  intro u hu
  have hu0 : 0 ≤ u := ha.trans hu.1.le
  have hs : (Finset.range (⌊b⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ≤ u) =
      Finset.range (⌊u⌋₊ + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hu0]
    exact ⟨And.right, fun hn => ⟨(Nat.le_floor_iff (ha.trans hab)).mpr (hn.trans hu.2), hn⟩⟩
  simp only [f, indicator_apply, mem_Ici, ← Finset.sum_filter, hs, sharp, c]

private theorem center_integrable (a b : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    IntervalIntegrable (fun u : ℝ => center χ * (u : ℂ)) volume a b :=
  (Complex.continuous_ofReal.intervalIntegrable a b).const_mul _

private theorem sharpCentered_integrable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (sharpCentered χ) volume a b :=
  (sharp_integrable χ ha hab).sub (center_integrable a b χ)

theorem integral_sharpCentered {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in (0 : ℝ)..x, sharpCentered χ u) = smoothCentered χ x := by
  have hcenter : (∫ u in (0 : ℝ)..x, center χ * (u : ℂ)) = center χ * ((x : ℂ)^2 / 2) := by
    rw [intervalIntegral.integral_const_mul]
    have hpow : (∫ u in (0 : ℝ)..x, (u : ℂ)^(1 : ℂ)) =
        ((x : ℂ)^(1 + 1 : ℂ) - ((0 : ℝ) : ℂ)^(1 + 1 : ℂ)) / (1 + 1 : ℂ) :=
      integral_cpow (Or.inl (by norm_num))
    simpa only [Complex.cpow_one, one_add_one_eq_two, Complex.cpow_two, Complex.ofReal_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using congrArg (fun z => center χ * z) hpow
  simp only [sharpCentered, smoothCentered]
  rw [intervalIntegral.integral_sub (sharp_integrable χ le_rfl hx) (center_integrable 0 x χ),
    hcenter, integrate_sharp χ hx, intervalIntegral.integral_of_le hx]
  rfl

private theorem norm_center_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖center χ‖ ≤ 1 := by
  classical
  by_cases h : χ = 1 <;> simp [center, h]

private theorem norm_sharp_le {q : ℕ} (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 ≤ u) :
    ‖sharp χ u‖ ≤ (Real.log 4 + 4) * u := by
  unfold sharp
  apply (norm_sum_le _ _).trans
  have hs : Finset.range (⌊u⌋₊ + 1) = Finset.Icc 0 ⌊u⌋₊ := by
    ext n
    simp
  rw [hs]
  refine le_trans (b := ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n)
    (Finset.sum_le_sum (fun n _ => ?_)) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (χ.norm_le_one n) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  · rw [← Chebyshev.psi_eq_sum_Icc]
    exact Chebyshev.psi_le_const_mul_self hu

private theorem norm_sharpCentered_le {q : ℕ} (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 ≤ u) :
    ‖sharpCentered χ u‖ ≤ (Real.log 4 + 5) * u := by
  have hc : ‖center χ * (u : ℂ)‖ ≤ u := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_center_le_one χ) hu
  calc
    _ ≤ ‖sharp χ u‖ + ‖center χ * (u : ℂ)‖ := norm_sub_le _ _
    _ ≤ (Real.log 4 + 4) * u + u := add_le_add (norm_sharp_le χ hu) hc
    _ = _ := by ring


private theorem log_quarter_square {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  have h := Real.log_le_rpow_div (show 0 ≤ x by linarith) (by norm_num : (0 : ℝ) < 1/4)
  have hp : 0 ≤ x ^ (1/4 : ℝ) := by positivity
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hprod := mul_le_mul h h hl (show 0 ≤ x ^ (1/4 : ℝ) / (1/4 : ℝ) by positivity)
  have hs : (x ^ (1/4 : ℝ))^2 = Real.sqrt x := by
    rw [pow_two, ← Real.rpow_add (by linarith : 0 < x), Real.sqrt_eq_rpow]
    norm_num
  nlinarith

private theorem remainder_majorant {q x u B : ℝ}
    (hq : 1 ≤ q) (hu : 2 ≤ u) (hux : u ≤ x) (hB : 0 ≤ B)
    (hsmall : Real.log (2 * q) ≤ Real.sqrt x) :
    Real.log (q * u * u) ^ 2 + Real.log (q * u) + B * Real.log (2 * q) ≤
      (3 + 130 / Real.log 2 + B) * Real.sqrt x * Real.log (2 * q) := by
  let L := Real.log (2 * q)
  let S := Real.sqrt x
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL0 : 0 ≤ L := hlog2.le.trans hL
  have hq0 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hx1 : 1 ≤ x := hu1.trans hux
  have hS1 : 1 ≤ S := by simpa [S] using Real.sqrt_le_sqrt hx1
  have hqL : Real.log q ≤ L := Real.log_le_log hq0 (by linarith)
  have hqlog : 0 ≤ Real.log q := Real.log_nonneg hq
  have hulog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hsq : Real.log u ^ 2 ≤ 16 * S := by
    have hxlog := Real.log_le_log hu0 hux
    have h := log_quarter_square hx1
    dsimp [S]
    nlinarith
  have hlin : Real.log u ≤ 2 * S := by
    simpa [S, Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using
      (Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 1/2)).trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow hu0.le hux (by norm_num)) (by norm_num))
  have hLsq : L ^ 2 ≤ S * L := by nlinarith [mul_le_mul_of_nonneg_right hsmall hL0]
  have hLL : L ≤ S * L := by nlinarith [mul_le_mul_of_nonneg_right hS1 hL0]
  have hc : 130 * S ≤ (130 / Real.log 2) * S * L := by
    have hcoeff : 130 ≤ (130 / Real.log 2) * L := by
      calc
        130 = (130 / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ S by positivity)]
  have hquad : Real.log (q * u * u) ^ 2 ≤ 2 * L ^ 2 + 8 * Real.log u ^ 2 := by
    rw [Real.log_mul (by positivity) hu0.ne', Real.log_mul hq0.ne' hu0.ne']
    have ht := mul_le_mul (show Real.log q + Real.log u + Real.log u ≤ L + 2 * Real.log u by linarith)
      (show Real.log q + Real.log u + Real.log u ≤ L + 2 * Real.log u by linarith)
      (show 0 ≤ Real.log q + Real.log u + Real.log u by positivity)
      (show 0 ≤ L + 2 * Real.log u by positivity)
    nlinarith [sq_nonneg (L - 2 * Real.log u)]
  rw [Real.log_mul hq0.ne' hu0.ne']
  nlinarith [mul_le_mul_of_nonneg_left hLL hB]

open Classical in
private theorem sharpCentered_eq_original {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) :
    sharpCentered χ u =
     (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n) -
       (if χ = 1 then (u : ℂ) else 0) := by
  have hs : Finset.range (⌊u⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊u⌋₊) := by
    ext n
    simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [sharpCentered, sharp, hs, Finset.sum_insert (by simp)]
  by_cases h : χ = 1 <;> simp [center, h]

open Classical in
/-- The original truncated explicit formula, with its strict cutoffs and original error. -/
def TruncatedExplicitFormula : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ u T : ℝ, 2 ≤ T → T ≤ u →
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ DirichletCharacter.LFunction χ ρ = 0}.Finite ∧
    ‖((∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n) -
       (if χ = 1 then (u : ℂ) else 0)) +
      ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ DirichletCharacter.LFunction χ ρ = 0},
        ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℂ) * ((u : ℂ)^ρ / ρ)‖ ≤
      C * (u * Real.log (q * u * T)^2 / T + Real.log (q * u) +
        ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 ∧ DirichletCharacter.LFunction χ ρ = 0},
          ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) / ‖ρ‖)


private theorem norm_smoothCentered_crude {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖smoothCentered χ x‖ ≤ (Real.log 4 + 5) * x * x := by
  rw [← integral_sharpCentered χ hx]
  have hc : 0 ≤ Real.log 4 + 5 := by positivity
  convert (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := (Real.log 4 + 5) * x) (f := sharpCentered χ) (by
      rw [uIoc_of_le hx]
      intro u hu
      exact (norm_sharpCentered_le χ hu.1.le).trans (mul_le_mul_of_nonneg_left hu.2 hc))) using 1
  rw [abs_of_nonneg (by simpa using hx), sub_zero]

/-- Strong centered bound for primitive characters, conditional on the two original endpoints. -/
theorem primitive_smoothed_bound (hex : TruncatedExplicitFormula)
    (hw : DirichletSmoothing.ZeroWindow.CountZerosWindow) (hGRH : DirichletSmoothing.ZeroWindow.RightHalf) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1 ≤ x → ‖smoothCentered χ x‖ ≤ K * (x * Real.sqrt x) * Real.log (2 * q) := by
  obtain ⟨C, hC, hex⟩ := hex
  obtain ⟨B, hB, hbounds⟩ := DirichletSmoothing.ZeroWindow.dirichlet_majorants hw hGRH
  let A := Real.log 4 + 5
  let R := 3 + 130 / Real.log 2 + B
  let K := 4 * A / Real.log 2 + 2 * B + C * R + A
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro q inst χ hχ x hx
  let L := Real.log (2 * (q : ℝ))
  let S := Real.sqrt x
  let Q := x * S
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL0 : 0 < L := hlog2.trans_le hL
  have hS : 1 ≤ S := by simpa [S] using Real.sqrt_le_sqrt hx
  have hQ : 1 ≤ Q := by
    change 1 ≤ x * S
    nlinarith [mul_le_mul hx hS (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ x)]
  have hQL : 0 ≤ Q * L := by positivity
  have hbase : 4 * A ≤ (4 * A / Real.log 2) * (Q * L) := by
    have h := mul_le_mul hQ hL hlog2.le (by positivity : 0 ≤ Q)
    calc
      4 * A = (4 * A / Real.log 2) * (1 * Real.log 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  change ‖smoothCentered χ x‖ ≤ K * Q * L
  have hcrude := norm_smoothCentered_crude χ (by linarith : 0 ≤ x)
  by_cases hx2 : 2 ≤ x
  · by_cases hsmall : L ≤ S
    · let Z : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ DirichletCharacter.LFunction χ z = 0}
      let m : ℂ → ℕ := fun z => analyticOrderNatAt (DirichletCharacter.LFunction χ) z
      have hline : ∀ z ∈ Z, z.re = 1/2 := by
        intro z hz
        exact DirichletSmoothing.ZeroWindow.primitive_zero_on_line hGRH hχ hz.1 hz.2.1 hz.2.2
      have hset (t : ℝ) :
          {z ∈ Z | |z.im| < t} =
          {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < t ∧ DirichletCharacter.LFunction χ z = 0} := by
        ext z
        simp only [Z, mem_ofPred_eq]
        tauto
      obtain ⟨hlow, htop⟩ := hbounds q χ hχ
      have hf : {z ∈ Z | |z.im| < x}.Finite := by rw [hset]; exact (htop x).1
      have hmass : (∑ᶠ z ∈ {z ∈ Z | |z.im| < x}, kernelMass m z) ≤ B * L := by
        rw [hset]
        exact (htop x).2
      have hzero := (norm_integrated_zeros Z m hx2 hf hline).trans
        (mul_le_mul_of_nonneg_left hmass (by positivity))
      have heach (u : ℝ) (hu : u ∈ Ioc 2 x) :
          ‖sharpCentered χ u + movingZeros Z m u‖ ≤ C * (R * S * L) := by
        have hu2 : 2 ≤ u := hu.1.le
        have hu0 : 0 < u := by linarith
        have he := (hex q χ hχ u u hu2 le_rfl).2
        simp only [sharpCentered_eq_original, movingZeros, zeroTerm, hset, m]
        have hrem :
            u * Real.log (q * u * u)^2 / u + Real.log (q * u) +
              (∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 ∧ DirichletCharacter.LFunction χ ρ = 0},
                ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) / ‖ρ‖) ≤ R * S * L := by
          rw [mul_comm u _, mul_div_assoc, div_self hu0.ne', mul_one]
          exact (add_le_add (le_refl (Real.log (q * u * u)^2 + Real.log (q * u))) hlow).trans (remainder_majorant hq hu2 hu.2 hB.le hsmall)
        have h := he.trans (mul_le_mul_of_nonneg_left hrem hC.le)
        by_cases hc : χ = 1 <;> simpa only [hc, ite_true, ite_false] using h
      have hrint := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 2) (b := x) (f := fun u => sharpCentered χ u + movingZeros Z m u)
        (C := C * (R * S * L)) (by simpa only [uIoc_of_le hx2] using heach)
      rw [abs_of_nonneg (sub_nonneg.mpr hx2), intervalIntegral.integral_add
        (sharpCentered_integrable χ (by norm_num) hx2) (movingZeros_integrable Z m hx2 hf hline)] at hrint
      have hres : ‖(∫ u in (2 : ℝ)..x, sharpCentered χ u) +
            (∫ u in (2 : ℝ)..x, movingZeros Z m u)‖ ≤ (C * R) * (Q * L) := by
        refine hrint.trans ?_
        change C * (R * S * L) * (x - 2) ≤ _
        calc
          _ ≤ C * (R * S * L) * x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by dsimp [Q]; ring
      have hlong : ‖∫ u in (2 : ℝ)..x, sharpCentered χ u‖ ≤ (C * R + 2 * B) * (Q * L) := by
        have h := norm_sub_le ((∫ u in (2 : ℝ)..x, sharpCentered χ u) +
            (∫ u in (2 : ℝ)..x, movingZeros Z m u)) (∫ u in (2 : ℝ)..x, movingZeros Z m u)
        rw [add_sub_cancel_right] at h
        change ‖∫ u in (2 : ℝ)..x, movingZeros Z m u‖ ≤ (2 * Q) * (B * L) at hzero
        linarith [h.trans (add_le_add hres hzero)]
      have hinit : ‖∫ u in (0 : ℝ)..2, sharpCentered χ u‖ ≤ 4 * A := by
        rw [integral_sharpCentered χ (by norm_num)]
        convert norm_smoothCentered_crude χ (x := 2) (by norm_num) using 1
        dsimp [A]
        ring
      rw [← integral_sharpCentered χ (by linarith : 0 ≤ x),
        ← intervalIntegral.integral_add_adjacent_intervals
          (sharpCentered_integrable χ (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2))
          (sharpCentered_integrable χ (by norm_num) hx2)]
      refine (norm_add_le _ _).trans ((add_le_add (hinit.trans hbase) hlong).trans ?_)
      have hlast : 0 ≤ A * (Q * L) := by positivity
      dsimp [K]
      linarith
    · have hsq : S * S = x := Real.mul_self_sqrt (by linarith)
      have hxs : x ≤ S * L := by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (show 0 ≤ S by positivity)]
      have hlarge : A * x * x ≤ A * (Q * L) := by
        calc
          _ ≤ (A * x) * (S * L) := mul_le_mul_of_nonneg_left hxs (by positivity)
          _ = _ := by dsimp [Q]; ring
      refine hcrude.trans (hlarge.trans ?_)
      rw [mul_assoc K Q L]
      apply mul_le_mul_of_nonneg_right _ hQL
      dsimp [K]
      linarith [show 0 ≤ 4 * A / Real.log 2 by positivity, mul_nonneg hC.le hR.le]
  · have hfour : A * x * x ≤ 4 * A := by
      have ht := mul_le_mul (le_of_not_ge hx2) (le_of_not_ge hx2)
        (by linarith : 0 ≤ x) (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [mul_le_mul_of_nonneg_left ht hA.le]
    refine hcrude.trans (hfour.trans (hbase.trans ?_))
    rw [mul_assoc K Q L]
    apply mul_le_mul_of_nonneg_right _ hQL
    dsimp [K]
    linarith [mul_nonneg hC.le hR.le]

end DirichletSmoothing.Explicit
