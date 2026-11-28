import DirichletSmoothing
import Ankeny.Analytic
import GrhConsequences.CharSum
import Main

/-!
External integration check. The standard package build only imports Mathlib.
This module also needs a compatible Ankeny analytic backport, the consequences
library, and the compact grh-lean project. No external proof is reproduced here.
-/
namespace DirichletSmoothing.Integration
open DirichletCharacter

theorem concrete_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    DirichletSmoothing.StrongBound (32 + 100 / Real.log 2) := by
  apply DirichletSmoothing.strongBound_of_integerEstimates
  · intro N _ χ hχ hnon x hx
    exact Ankeny.norm_bachSum_le hGRH hχ hnon x hx
  · exact Erdos985.Analytic.bach_principal_of_GRH hGRH

theorem packageA_strongBound : CharSum.SmoothedPsiBound (32 + 100 / Real.log 2) :=
  concrete_of_GRH LFunction_ne_zero_of_half_lt_re

#print axioms concrete_of_GRH
#print axioms packageA_strongBound
end DirichletSmoothing.Integration
