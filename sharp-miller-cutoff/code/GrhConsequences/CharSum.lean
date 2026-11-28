import Mathlib

/-!
# Smoothed character sums: the shared analytic interface

This file holds the definitions used by both the primitive-root results (`PrimRoot`) and the
Miller-witness results (`Miller`), so that each definition exists once.

* `DirichletLNonvanishingRightOfHalf` is grh-lean's statement from `src/Statements.lean`
  (commit 72fead102f663d5c7a407964a13dc0cf9d977207), copied verbatim. It imports only Mathlib.
  grh-lean proves it as `LFunction_ne_zero_of_half_lt_re`; the `bridge/` project checks that
  the two definitions agree (`Iff.rfl`).
* `psi1 χ x = Σ_{n ≤ x} Λ(n) χ(n) (x − n)`, the smoothed (Cesàro) prime sum.
* `SmoothedPsiBound C` and `SmoothedPsiBoundWeak C`: the analytic hypotheses. They are
  **not proved** here. They are the open analytic step (see `PrimRoot/Skeleton.lean`).
* `psi1_eq_psi1_one` and `sq_le_of_trivial_on_primes`: the elementary core used by both
  applications. These are proved.
-/

namespace CharSum

open Finset

/-- grh-lean's statement (verbatim from `src/Statements.lean`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- The smoothed (Cesàro) prime sum twisted by `χ`: `Σ_{n ≤ x} Λ(n) χ(n) (x − n)`. -/
noncomputable def psi1 {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ range (⌊x⌋₊ + 1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * ((x : ℂ) - n)

/-- **Open analytic hypothesis (strong form, in the style of Bach 1990).** Not proved here. -/
def SmoothedPsiBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → ‖psi1 χ x‖ ≤ C * (x * Real.sqrt x) * Real.log N) ∧
    x ^ 2 / 2 - C * (x * Real.sqrt x) * Real.log N ≤ (psi1 (1 : DirichletCharacter ℂ N) x).re

/-- **Open analytic hypothesis (weak form).** Not proved here. This is the form that a route
without zero counting (Borel–Carathéodory, Perron, contour shift) is expected to give. -/
def SmoothedPsiBoundWeak (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖psi1 χ x‖ ≤ C * (x * Real.sqrt x) * (1 + Real.log x) ^ 2 * Real.log N) ∧
    x ^ 2 / 2 - C * (x * Real.sqrt x) * (1 + Real.log x) ^ 2 * Real.log N
      ≤ (psi1 (1 : DirichletCharacter ℂ N) x).re

/-! ### Elementary core (shared by `PrimRoot` and `Miller`) -/

/-- If `χ(q) = 1` for every prime `q ≤ x`, the twisted and untwisted smoothed sums agree.
Valid for any modulus `N` (primes with `χ q = 1` are automatically units mod `N`). -/
theorem psi1_eq_psi1_one {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ)
    (h : ∀ q : ℕ, q.Prime → (q : ℝ) ≤ x → χ q = 1) :
    psi1 χ x = psi1 (1 : DirichletCharacter ℂ N) x := by
  unfold psi1
  apply sum_congr rfl
  intro n hn
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · simp [hΛ]
  · obtain ⟨q, k, hq, hk, rfl⟩ :=
      (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hx : q ^ k ≤ ⌊x⌋₊ := by have := mem_range.mp hn; omega
    have hnx : ((q ^ k : ℕ) : ℝ) ≤ x :=
      (Nat.le_floor_iff' (pow_ne_zero _ hq.ne_zero)).mp hx
    have hqx : (q : ℝ) ≤ x :=
      le_trans (by exact_mod_cast Nat.le_self_pow hk.ne' q) hnx
    have hχq := h q hq hqx
    have hunit : IsUnit (q : ZMod N) := by
      by_contra hu
      rw [MulChar.map_nonunit χ hu] at hχq
      exact zero_ne_one hχq
    have h1 : (1 : DirichletCharacter ℂ N) ((q ^ k : ℕ) : ZMod N) = 1 := by
      rw [Nat.cast_pow]; exact MulChar.one_apply (hunit.pow k)
    have h2 : χ ((q ^ k : ℕ) : ZMod N) = 1 := by
      rw [Nat.cast_pow, map_pow, hχq, one_pow]
    rw [h1, h2]

/-- The core inequality: a nonprincipal `χ` trivial on all primes `≤ x` forces `x² ≤ 4E`
whenever `E` bounds the twisted sum and the principal sum is `≥ x²/2 − E`. -/
theorem sq_le_of_trivial_on_primes {N : ℕ} (χ : DirichletCharacter ℂ N) (x E : ℝ)
    (hup : ‖psi1 χ x‖ ≤ E) (hlow : x ^ 2 / 2 - E ≤ (psi1 (1 : DirichletCharacter ℂ N) x).re)
    (h : ∀ q : ℕ, q.Prime → (q : ℝ) ≤ x → χ q = 1) : x ^ 2 ≤ 4 * E := by
  rw [psi1_eq_psi1_one χ x h] at hup
  have := Complex.re_le_norm (psi1 (1 : DirichletCharacter ℂ N) x)
  linarith

/-! ### The analytic gap, split into two steps (both open; see `PrimRoot/Skeleton.lean`) -/

/-- **Step A (open): the conclusion of the first missing analytic lemma.** Not proved here. -/
def LogDerivBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (s : ℂ), 0 < ε → ε ≤ 1 → 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C / ε ^ 2 * Real.log (N * (‖s‖ + 2))) ∧
    (s ≠ 1 → ‖deriv (fun z => (z - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) z) s
        / ((s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s)‖
        ≤ C / ε ^ 2 * Real.log (N * (‖s‖ + 2)))

/-- Step A as an implication from grh-lean's statement. -/
def GRHtoLogDerivBound : Prop := DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, LogDerivBound C

/-- **Steps B and C** (Perron + contour shift), as an implication between two closed
propositions. The intended proof uses no GRH; the proposition itself is just an implication. -/
def LogDerivToSmoothed : Prop := (∃ C : ℝ, LogDerivBound C) → ∃ C : ℝ, SmoothedPsiBoundWeak C

end CharSum
