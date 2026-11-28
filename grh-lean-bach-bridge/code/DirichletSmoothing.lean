import DirichletSmoothing.Explicit
import DirichletSmoothing.IntegerReal

namespace DirichletSmoothing
noncomputable section
open DirichletCharacter

/-- The uniform triangular-weight estimate used for primitive-root and witness applications.
The principal part here only needs a lower bound; the centered results control both sides. -/
def StrongBound (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psi1 χ x‖ ≤ C*(x*Real.sqrt x)*Real.log q) ∧
    x^2/2 - C*(x*Real.sqrt x)*Real.log q ≤ (psi1 (1 : DirichletCharacter ℂ q) x).re

theorem strong_of_centered {C : ℝ}
    (h : ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (x : ℝ),
      1 ≤ x → ‖psi1 χ x - center χ x‖ ≤ C*(x*Real.sqrt x)*Real.log q) :
    StrongBound C := by
  intro q _ hq x hx
  refine ⟨fun χ hχ => ?_, ?_⟩
  · simpa [center, hχ] using h q hq χ x hx
  · have h' := (Complex.abs_re_le_norm _).trans (h q hq (1 : DirichletCharacter ℂ q) x hx)
    have he : center (1 : DirichletCharacter ℂ q) x = ((x^2 / 2 : ℝ) : ℂ) := by
      simp [center]
    rw [he, Complex.sub_re, Complex.ofReal_re] at h'
    linarith [(abs_le.mp h').1]

/-- From Dirichlet GRH, the primitive truncated explicit formula and the unit-height
zero count, obtain one constant for all moduli, characters and real cutoffs. -/
theorem strongBound_of_GRH_explicitFormula (hGRH : ZeroWindow.RightHalf)
    (formula : Explicit.TruncatedExplicitFormula) (windows : ZeroWindow.CountZerosWindow) :
    ∃ C : ℝ, 0 < C ∧ StrongBound C := by
  obtain ⟨K, hK, bound⟩ := Explicit.primitive_smoothed_bound formula windows hGRH
  refine ⟨2*K+2/Real.log 2, by positivity, strong_of_centered (all_of_primitive hK.le ?_)⟩
  intro d _ ψ hψ x hx
  have hh := bound d ψ hψ x hx
  by_cases hp : ψ = 1 <;> simpa [Explicit.smoothCentered, Explicit.center, center, hp] using hh

/-- Alternate input: quantitative integer estimates for primitive nonprincipal characters
and conductor-one zeta (the interfaces used in the Ankeny development). -/
theorem strongBound_of_integerEstimates
    (hp : IntegerReal.AnkenyIntegerBound) (hz : IntegerReal.ZetaIntegerBound) :
    StrongBound (32+100/Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (0:ℝ) ≤ 16+49/Real.log 2 := by positivity
  have hb := all_of_primitive hc (by
    intro d _ ψ hψ x hx
    have hh := IntegerReal.primitive_centered_real hp hz d ψ hψ x hx
    have hid : d = 1 ↔ ψ = 1 := by
      constructor
      · rintro rfl
        exact DirichletCharacter.level_one ψ
      · rintro rfl
        exact hψ.symm.trans DirichletCharacter.conductor_one
    by_cases h : d=1
    · have hχ := hid.mp h
      simpa [IntegerReal.centered, IntegerReal.rampSum, IntegerReal.coefficients,
        psi1, center, h, hχ] using hh
    · have hχ := mt hid.mpr h
      simpa [IntegerReal.centered, IntegerReal.rampSum, IntegerReal.coefficients,
        psi1, center, h, hχ] using hh)
  have hc' : 2*(16+49/Real.log 2)+2/Real.log 2 = (32:ℝ)+100/Real.log 2 := by ring
  rw [hc'] at hb
  exact strong_of_centered hb

end
end DirichletSmoothing
