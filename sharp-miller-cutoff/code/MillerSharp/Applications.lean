import GrhConsequences.Miller.Bach
import GrhConsequences.Miller.Strip
import Sharp.Applications

/-! Public interface to the exponent-eight proof in Sharp.Applications. -/

namespace Miller

/-- Identify the canonical strong test with grh-lean-consequences's predicate, which
quantifies over every decomposition of the predecessor into a power of two and an odd part. -/
theorem sharpWitness_iff {n a : ℕ} (hn : 1 < n) :
    IsMillerWitness n (a : ZMod n) ↔ ¬ MillerGrh.IsStrongProbablePrime n a := by
  have hprod := MillerGrh.two_pow_sPart_mul_dPart n
  have hodd := MillerGrh.odd_dPart hn
  constructor
  · intro h
    exact h _ _ hprod.symm hodd
  · intro h s d hsd hd
    obtain ⟨rfl, rfl⟩ := twoPow_mul_odd_unique hd hodd (hsd.symm.trans hprod.symm)
    exact h

/-- The real cutoff includes its upper endpoint. -/
noncomputable abbrev sharpCutoff (n : ℕ) : ℝ := (2 / Real.log 9 ^ 8) * Real.log n ^ 8

/-- A prime base below the input meets both the real cutoff and the executable scan limit. -/
def PrimeWitnessAt (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < n ∧ p ≤ Sharp.bitBound n ∧ (p : ℝ) ≤ sharpCutoff n ∧
    IsMillerWitness n (p : ZMod n)

theorem primeWitness_of_sevenEighths (h : CharSum.DirichletSevenEighths)
    {n : ℕ} (hn : Odd n) (h₁ : 1 < n) (hc : ¬ n.Prime) : PrimeWitnessAt n := by
  obtain ⟨p, hp, _, hlim, hcut, hw⟩ := Sharp.millerWitness_of_strip h hn h₁ hc
  obtain ⟨hlt, hbit⟩ := le_min_iff.mp hlim
  exact ⟨p, hp, by omega, hbit, hcut, (sharpWitness_iff h₁).mpr hw⟩

/-- Away from the extremal modulus, a smaller uniform cutoff suffices. -/
def PrimeWitnessAwayFromNine (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < n ∧ (p : ℝ) ≤ (49 / 100 * Real.log n) ^ 8 ∧
    IsMillerWitness n (p : ZMod n)

theorem primeWitness_of_ne_nine (h : CharSum.DirichletSevenEighths)
    {n : ℕ} (hn : Odd n) (h₁ : 1 < n) (hc : ¬ n.Prime) (h₉ : n ≠ 9) :
    PrimeWitnessAwayFromNine n := by
  obtain ⟨p, hp, _, hlt, hb, hw⟩ := Sharp.millerWitness_of_ne_nine h hn h₁ hc h₉
  exact ⟨p, hp, hlt, hb, (sharpWitness_iff h₁).mpr hw⟩

/-- Allow any positive base when testing the lower bound on the coefficient. -/
def WitnessBound (C : ℝ) : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ C * Real.log n ^ 8 ∧ IsMillerWitness n (a : ZMod n)

theorem optimalCoefficient_of_sevenEighths (h : CharSum.DirichletSevenEighths) (C : ℝ) :
    WitnessBound C ↔ 2 / Real.log 9 ^ 8 ≤ C := by
  change WitnessBound C ↔ Sharp.millerConstant ≤ C
  rw [← Sharp.optimalConstant_of_strip h C]
  unfold WitnessBound
  constructor <;> intro hall n hn h₁ hc <;>
    obtain ⟨a, hpos, hcut, hw⟩ := hall n hn h₁ hc
  · exact ⟨a, hpos, hcut, (sharpWitness_iff h₁).mp hw⟩
  · exact ⟨a, hpos, hcut, (sharpWitness_iff h₁).mpr hw⟩

/-- The least positive index with character value outside {0,1}, including imprimitive characters. -/
def LeastNonresidueBound {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ p : ℕ, p.Prime ∧ IsLeast {a : ℕ | 0 < a ∧ χ a ≠ 0 ∧ χ a ≠ 1} p ∧
    (p : ℝ) ≤ Real.log q ^ 8 ∧ (5 ≤ q → (p : ℝ) ≤ (7 / 10 * Real.log q) ^ 8)

theorem leastNonresidue_of_sevenEighths (h : CharSum.DirichletSevenEighths)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : LeastNonresidueBound χ :=
  Sharp.leastNonresidue_of_strip h q χ hχ

def LeastPrimeEscapeBound {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) : Prop :=
  ∃ p : ℕ, IsLeast {r : ℕ | r.Prime ∧ ∃ hc : r.Coprime q, ZMod.unitOfCoprime r hc ∉ H} p ∧
    (p : ℝ) ≤ (Sharp.rootBound q) ^ 8

theorem leastPrimeEscape_of_sevenEighths (h : CharSum.DirichletSevenEighths)
    {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) : LeastPrimeEscapeBound H :=
  Sharp.leastPrimeEscape_of_strip h q H hH

def PassesSharpCutoff (n : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a < n → (a : ℝ) ≤ sharpCutoff n → MillerGrh.IsStrongProbablePrime n a

theorem sharpCutoff_iff_prime (h : CharSum.DirichletSevenEighths)
    {n : ℕ} (hn : Odd n) (h₁ : 1 < n) : PassesSharpCutoff n ↔ n.Prime :=
  Sharp.millerExact_iff_prime h hn h₁

theorem sharpTest_iff_prime (h : CharSum.DirichletSevenEighths)
    {n : ℕ} (hn : Odd n) (h₁ : 1 < n) : Sharp.millerTest n = true ↔ n.Prime :=
  Sharp.millerTest_iff_prime h hn h₁

end Miller
