/-
Copyright (c) 2023 Ashvni Narayanan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashvni Narayanan, Moritz Firsching, Michael Stoll
(header of Mathlib/NumberTheory/DirichletCharacter/Basic.lean, source of `IsPrimitive.inv`)

Copyright (c) 2024 Michael Stoll, David Loeffler, Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, David Loeffler, Terence Tao
(header of Mathlib/NumberTheory/LSeries/Nonvanishing.lean, source of the other three lemmas)

Modified 2026-11-27 for grh-lean-bach-bridge: the four lemmas were copied from Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 into this file, for Mathlib 56a00585.

Backport for grh-lean-bach-bridge: four lemmas copied from Mathlib fc4f59e5
(`Mathlib/NumberTheory/DirichletCharacter/Basic.lean`, `IsPrimitive.inv`;
`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`, `completedLFunction_ne_zero_of_one_le_re`,
`rootNumber_mul_rootNumber_inv`, `rootNumber_ne_zero`), which are not in Mathlib 56a00585
(the pin of grh-lean). Same names and statements; proofs adapted where needed.
-/
import Mathlib

open Complex

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {n : ℕ} {χ : DirichletCharacter R n}

/-- The inverse of a primitive Dirichlet character is primitive. -/
theorem IsPrimitive.inv (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  grind [isPrimitive_def, conductor_inv]

end DirichletCharacter

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- The completed `L`-function of a Dirichlet character does not vanish for `1 ≤ re s`,
except when `χ` is trivial and `s = 1`. -/
theorem completedLFunction_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hχs : χ ≠ 1 ∨ s ≠ 1)
    (hs : 1 ≤ s.re) : completedLFunction χ s ≠ 0 :=
  fun _ ↦ LFunction_ne_zero_of_one_le_re χ hχs hs
    (by grind [zero_re, LFunction_eq_completed_div_gammaFactor])

variable {χ}

/-- The root numbers of a primitive Dirichlet character and of its inverse multiply to `1`. -/
theorem rootNumber_mul_rootNumber_inv (hχ : χ.IsPrimitive) :
    rootNumber χ * rootNumber χ⁻¹ = 1 := by
  have : completedLFunction χ 2 ≠ 0 :=
    completedLFunction_ne_zero_of_one_le_re χ (by grind) (by simp)
  have : completedLFunction χ 2
      = (N : ℂ) ^ (-(3 / 2 : ℂ)) * rootNumber χ * completedLFunction χ⁻¹ (-1) := by
    convert hχ.completedLFunction_one_sub (-1) <;> norm_num
  have : completedLFunction χ⁻¹ (-1)
      = (N : ℂ) ^ (3 / 2 : ℂ) * rootNumber χ⁻¹ * completedLFunction χ 2 := by
    convert hχ.inv.completedLFunction_one_sub 2 <;> norm_num
  grind [cpow_neg]

theorem rootNumber_ne_zero (hχ : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  grind [rootNumber_mul_rootNumber_inv]

end DirichletCharacter
