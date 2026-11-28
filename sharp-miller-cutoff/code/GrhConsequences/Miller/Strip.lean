import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace CharSum

/-- All Dirichlet L-functions are nonzero to the right of seven eighths,
with the principal character's pole excluded. -/
def DirichletSevenEighths : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    7 / 8 < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0

end CharSum
