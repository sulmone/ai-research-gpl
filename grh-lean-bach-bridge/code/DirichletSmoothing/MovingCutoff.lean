import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Finprod

open MeasureTheory Set
open scoped BigOperators

namespace DirichletSmoothing.Explicit

private theorem integral_after_cutoff {f : ℝ → ℂ} {a t x : ℝ}
    (hax : a ≤ x) (htx : t < x) :
    (∫ u in a..x, (Ioi t).indicator f u) = ∫ u in max a t..x, f u := by
  have hmx : max a t ≤ x := max_le hax htx.le
  have hinter : Ioi t ∩ Ioc a x = Ioc (max a t) x := by
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]
    tauto
  rw [intervalIntegral.integral_of_le hax, intervalIntegral.integral_of_le hmx,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hinter]

/-- Integrate one zero with its strict moving height cutoff. -/
theorem integrate_one_zero (ρ : ℂ) (m : ℕ) {x : ℝ} (hx : 2 ≤ x)
    (hρ : ρ.re = 1 / 2) :
    (∫ u in (2 : ℝ)..x, if |ρ.im| < u then (m : ℂ) * ((u : ℂ)^ρ / ρ) else 0) =
      if |ρ.im| < x then
        (m : ℂ) * (((x : ℂ)^(ρ + 1) - ((max (2 : ℝ) |ρ.im| : ℝ) : ℂ)^(ρ + 1)) /
          (ρ * (ρ + 1)))
      else 0 := by
  by_cases ht : |ρ.im| < x
  · rw [ite_eq_left ht]
    have hcut := integral_after_cutoff (f := fun u => (m : ℂ) * ((u : ℂ)^ρ / ρ)) hx ht
    rw [show (∫ u in (2 : ℝ)..x, if |ρ.im| < u then (m : ℂ) * ((u : ℂ)^ρ / ρ) else 0) =
        ∫ u in max (2 : ℝ) |ρ.im|..x, (m : ℂ) * ((u : ℂ)^ρ / ρ) by
      simpa only [indicator_apply, mem_Ioi] using hcut]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, integral_cpow (Or.inl (show -1 < ρ.re by linarith))]
    rw [div_div, mul_comm (ρ + 1) ρ]
  · rw [ite_eq_right ht]
    calc
      _ = ∫ u in (2 : ℝ)..x, (0 : ℂ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx]
        intro u hu
        exact ite_eq_right (not_lt_of_ge (hu.2.trans (le_of_not_gt ht)))
      _ = 0 := intervalIntegral.integral_zero

/-- Integrate a finite sum with a strict cutoff and arbitrary natural multiplicities. -/
theorem integrate_finite_zeros {ι : Type*} (s : Finset ι) (ρ : ι → ℂ) (m : ι → ℕ)
    {x : ℝ} (hx : 2 ≤ x) (hρ : ∀ i ∈ s, (ρ i).re = 1 / 2) :
    (∫ u in (2 : ℝ)..x, ∑ i ∈ s.filter (fun i => |(ρ i).im| < u),
        (m i : ℂ) * ((u : ℂ)^(ρ i) / ρ i)) =
      ∑ i ∈ s.filter (fun i => |(ρ i).im| < x),
        (m i : ℂ) * (((x : ℂ)^(ρ i + 1) -
          ((max (2 : ℝ) |(ρ i).im| : ℝ) : ℂ)^(ρ i + 1)) /
          (ρ i * (ρ i + 1))) := by
  classical
  simp_rw [Finset.sum_filter]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i hi => integrate_one_zero (ρ i) (m i) hx (hρ i hi))
  · intro i hi
    have hp : IntervalIntegrable (fun u : ℝ => (u : ℂ)^(ρ i)) volume 2 x :=
      intervalIntegral.intervalIntegrable_cpow' (by linarith [hρ i hi])
    have hf := (hp.div_const (ρ i)).const_mul (m i : ℂ)
    have hg : IntervalIntegrable ((Ioi |(ρ i).im|).indicator
        (fun u : ℝ => (m i : ℂ) * ((u : ℂ)^(ρ i) / ρ i))) volume 2 x :=
      ⟨hf.1.indicator measurableSet_Ioi, hf.2.indicator measurableSet_Ioi⟩
    convert hg using 1
    funext u
    simp only [indicator_apply, mem_Ioi]

/-- The fixed finite set can be taken from the final cutoff in a moving set sum. -/
theorem integrate_zero_finsum (Z : Set ℂ) (m : ℂ → ℕ) {x : ℝ} (hx : 2 ≤ x)
    (hZ : {ρ ∈ Z | |ρ.im| < x}.Finite) (hρ : ∀ ρ ∈ Z, ρ.re = 1 / 2) :
    (∫ u in (2 : ℝ)..x, ∑ᶠ ρ ∈ {ρ ∈ Z | |ρ.im| < u},
        (m ρ : ℂ) * ((u : ℂ)^ρ / ρ)) =
      ∑ᶠ ρ ∈ {ρ ∈ Z | |ρ.im| < x},
        (m ρ : ℂ) * (((x : ℂ)^(ρ + 1) -
          ((max (2 : ℝ) |ρ.im| : ℝ) : ℂ)^(ρ + 1)) / (ρ * (ρ + 1))) := by
  classical
  have hfilter (u : ℝ) (hu : u ≤ x) :
      (hZ.toFinset.filter (fun ρ : ℂ => |ρ.im| < u) : Set ℂ) = {ρ ∈ Z | |ρ.im| < u} := by
    ext ρ
    simp only [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hu⟩, h.2⟩⟩
  rw [← hfilter x le_rfl, finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _), Finset.finite_toSet_toFinset]
  refine Eq.trans ?_ (integrate_finite_zeros hZ.toFinset id m hx ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro u hu
    dsimp only [id_eq]
    rw [← hfilter u hu.2, finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _), Finset.finite_toSet_toFinset]
  · intro ρ h
    exact hρ ρ (hZ.mem_toFinset.mp h).1

/-- A zero that enters strictly after 2 contributes its entry height as the lower limit. -/
theorem integrate_late_zero (ρ : ℂ) {x : ℝ} (hρ : ρ.re = 1 / 2)
    (h₂ : 2 < |ρ.im|) (hx : |ρ.im| < x) :
    (∫ u in (2 : ℝ)..x, if |ρ.im| < u then (u : ℂ)^ρ / ρ else 0) =
      ((x : ℂ)^(ρ + 1) - ((|ρ.im| : ℝ) : ℂ)^(ρ + 1)) / (ρ * (ρ + 1)) := by
  simpa [hx, max_eq_right h₂.le] using integrate_one_zero ρ 1 (h₂.le.trans hx.le) hρ

end DirichletSmoothing.Explicit
