import DirichletSmoothing.Conductor
open Finset MeasureTheory
namespace DirichletSmoothing.Explicit

/-- Abel summation for the smoothed character sum as defined in Package A. -/
theorem integrate_sharp {N : ℕ} (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 ≤ x) :
    DirichletSmoothing.psi1 χ x =
    ∫ t in Set.Ioc 0 x, ∑ n ∈ Finset.range (⌊t⌋₊ + 1),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n := by
  let c := fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n
  let w := fun t : ℝ => (x : ℂ) - (t : ℂ)
  have hw (t : ℝ) : HasDerivAt w (-1) t := by
    simpa [w] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub (x : ℂ)
  have dw : deriv w = fun _ => (-1 : ℂ) := funext (fun t => (hw t).deriv)
  have hab := sum_mul_eq_sub_integral_mul c (f := w) hx
    (fun t _ => (hw t).differentiableAt) (by rw [dw]; exact continuous_const.integrableOn_Icc)
  have hIcc (n : ℕ) : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext i
    simp
  simp only [dw, w, sub_self, zero_mul, neg_one_mul, integral_neg, sub_neg_eq_add,
    zero_add, hIcc] at hab
  simpa [DirichletSmoothing.psi1, c, mul_comm] using hab

end DirichletSmoothing.Explicit
