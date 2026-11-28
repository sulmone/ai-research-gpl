import MillerSharp.Applications
import OAI.NumberTheory.DirichletL.Nonvanishing

namespace Miller.Closed

/-- Both strip interfaces reduce to the same proposition. -/
theorem sevenEighths_statement_agrees :
    CharSum.DirichletSevenEighths = QuasiRH.DirichletSevenEighths := rfl

/-- Assign the pinned upstream theorem directly at the package type. -/
theorem sevenEighths : CharSum.DirichletSevenEighths :=
  @OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re

theorem primeWitness {n : ℕ} (hn : Odd n) (h₁ : 1 < n) (hc : ¬ n.Prime) : PrimeWitnessAt n :=
  primeWitness_of_sevenEighths sevenEighths hn h₁ hc

theorem primeWitness_of_ne_nine {n : ℕ} (hn : Odd n) (h₁ : 1 < n)
    (hc : ¬ n.Prime) (h₉ : n ≠ 9) : PrimeWitnessAwayFromNine n :=
  Miller.primeWitness_of_ne_nine sevenEighths hn h₁ hc h₉

theorem optimalCoefficient (C : ℝ) : WitnessBound C ↔ 2 / Real.log 9 ^ 8 ≤ C :=
  optimalCoefficient_of_sevenEighths sevenEighths C

theorem leastNonresidue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    LeastNonresidueBound χ := leastNonresidue_of_sevenEighths sevenEighths χ hχ

theorem leastPrimeEscape {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    LeastPrimeEscapeBound H := leastPrimeEscape_of_sevenEighths sevenEighths H hH

theorem sharpCutoff_iff_prime {n : ℕ} (hn : Odd n) (h₁ : 1 < n) :
    PassesSharpCutoff n ↔ n.Prime := Miller.sharpCutoff_iff_prime sevenEighths hn h₁

theorem sharpTest_iff_prime {n : ℕ} (hn : Odd n) (h₁ : 1 < n) :
    Sharp.millerTest n = true ↔ n.Prime := Miller.sharpTest_iff_prime sevenEighths hn h₁

end Miller.Closed
