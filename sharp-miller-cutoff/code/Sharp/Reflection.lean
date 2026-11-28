-- SPDX-License-Identifier: GPL-3.0-only
import Sharp.Hadamard

namespace Sharp
open Complex DirichletCharacter Erdos985.Analytic
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

abbrev Zeros (χ : DirichletCharacter ℂ N) := {z : ℂ // χ.completedLFunction z = 0}

def reflect (hp : χ.IsPrimitive) : Zeros χ ≃ Zeros χ⁻¹ where
  toFun z := ⟨1-z.val, completedLFunction_inv_eq_zero hp (by simpa using z.property)⟩
  invFun z := ⟨1-z.val, by
    simpa using (completedLFunction_inv_eq_zero hp.inv (s := 1-z.val) (by simpa using z.property))⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

/-- Reflection changes the character to its inverse. The nonzero factor in
the functional equation preserves the order at every zero. -/
theorem order_reflect (hp : χ.IsPrimitive) (hc : χ ≠ 1) (z : Zeros χ) :
    analyticOrderNatAt χ⁻¹.completedLFunction ((reflect hp z):ℂ) =
      analyticOrderNatAt χ.completedLFunction (z:ℂ) := by
  let s := 1-(z:ℂ)
  let F := χ.completedLFunction
  let G := χ⁻¹.completedLFunction
  let A := fun w : ℂ => (N:ℂ)^(w-1/2) * rootNumber χ
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hsl : (N:ℂ) ∈ slitPlane := natCast_mem_slitPlane.mpr (NeZero.ne N)
  have hA : AnalyticAt ℂ A s := by dsimp [A]; fun_prop (disch := assumption)
  have ha0 : A s ≠ 0 := mul_ne_zero (fun h => hN ((Complex.cpow_eq_zero_iff _ _).mp h).1) (rootNumber_ne_zero hp)
  have hfun : F ∘ (fun w : ℂ => 1-w) = A * G := funext hp.completedLFunction_one_sub
  have he := analyticOrderAt_comp_of_deriv_ne_zero (f := F) (g := fun w : ℂ => 1-w) (z₀ := s)
      (by fun_prop) (by simp)
  rw [hfun, analyticOrderAt_mul hA ((differentiable_completedLFunction (inv_ne_one.mpr hc)).analyticAt s),
    hA.analyticOrderAt_eq_zero.mpr ha0, zero_add] at he
  unfold analyticOrderNatAt
  exact congrArg ENat.toNat (by simpa [s,F,G,reflect] using he)

end Sharp
