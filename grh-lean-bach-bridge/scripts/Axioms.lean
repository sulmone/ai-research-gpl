import GrhBachBridge.Final
import GrhBachBridge.MillerTest
import GrhBachBridge.Smoothed
import GrhBachBridge.Sharp

/-! `#print axioms` for every theorem of the bridge (`GrhBachBridge`), every theorem of the
certificate checker (`J2Cert`, except the generated data theorems of `J2Cert/Data/`, which enter
through `J2.tableOK` and `J2.closure_top_range`), the vendored theorems it uses, and the upstream
theorems it combines. Run from `code/` inside the sandbox:
`lake env lean ../scripts/Axioms.lean` (`scripts/sbx-build.sh axioms`). Checked by
`scripts/check_axioms.py`: each record must be exactly `[propext, Classical.choice, Quot.sound]`
(lines marked `-- fewer` may use a subset). -/

-- Constant 21/5 (GrhBachBridge/Sharp.lean): final theorems, test, statements (no hypothesis)
#print axioms GrhBachBridge.bach_small_sharp
#print axioms GrhBachBridge.bach_sharp_of_GRH
#print axioms GrhBachBridge.bachFromGRH_sharp
#print axioms GrhBachBridge.bachSubgroupBound_sharp
#print axioms GrhBachBridge.bachSubgroupBoundCoprime_sharp
#print axioms GrhBachBridge.ankenyBach_sharp
#print axioms GrhBachBridge.primRoot_final_subgroup_sharp
#print axioms GrhBachBridge.miller_witness_sharp
#print axioms GrhBachBridge.cSharp_log_sq_le_millerBound215
#print axioms GrhBachBridge.millerGrh_bachSubgroupBound_sharp
#print axioms GrhBachBridge.millerTest215_iff_prime
#print axioms GrhBachBridge.miller_witness_lt_sharp
#print axioms GrhBachBridge.primRoot215_orderOf
#print axioms GrhBachBridge.statement_millerTestCorrectSharp
#print axioms GrhBachBridge.statement_millerWitnessLtSharp
#print axioms GrhBachBridge.statement_millerWitnessSharp
#print axioms GrhBachBridge.statement_primRootExecCorrectSharp
#print axioms GrhBachBridge.statement_primRootFinalSharp
#print axioms GrhBachBridge.statement_subgroupBoundUnitSharp
#print axioms GrhBachBridge.statement_subgroupBoundSharp
#print axioms GrhBachBridge.statement_subgroupBoundCoprimeSharp
-- The certificate range q < 2^17 (J2Cert): the interface theorem and the assembled table
#print axioms J2.closure_top_range
#print axioms J2.tableOK
-- The checker's soundness (J2Cert/Sound.lean) and the step to Bach's bound (J2Cert/Final.lean)
#print axioms J2.powModAux_cast -- fewer
#print axioms J2.powMod_cast -- fewer
#print axioms J2.wordVal_cast -- fewer
#print axioms J2.word_mem
#print axioms J2.unitsMap_coe -- fewer
#print axioms J2.mem_ker_unitsMap
#print axioms J2.ker_le_ker -- fewer
#print axioms J2.card_step
#print axioms J2.cK_step
#print axioms J2.cK_mono
#print axioms J2.stepsOK_dvd -- fewer
#print axioms J2.orderOf_eq_of_newPrime
#print axioms J2.orderOf_eq_of_repPrime
#print axioms J2.wordVal_mod_eq
#print axioms J2.stepsOK_sound
#print axioms J2.closure_eq_top_of_card
#print axioms J2.qOK_sound
#print axioms J2.checkQs_sound
#print axioms J2.facOK_sound
#print axioms J2.tabOK_sound
#print axioms J2.tableOK_of_cert
#print axioms J2.isP_lt -- fewer
#print axioms J2.yOf_le
#print axioms J2.subgroup_eq_top_of_le_two
#print axioms J2.bach_of_closure

-- Final theorems (no hypothesis)
#print axioms GrhBachBridge.primRoot_final_subgroup
#print axioms GrhBachBridge.miller_witness
#print axioms GrhBachBridge.bachSubgroupBound
#print axioms GrhBachBridge.bachSubgroupBoundCoprime
-- Deterministic primality test (no hypothesis)
#print axioms GrhBachBridge.millerTest_iff_prime
#print axioms GrhBachBridge.miller_witness_lt
#print axioms GrhBachBridge.primRoot1100_orderOf
-- The headline statements as stated in the small context of Statement.lean
#print axioms GrhBachBridge.statement_millerTestCorrect
#print axioms GrhBachBridge.statement_millerWitnessLt
#print axioms GrhBachBridge.statement_millerWitness
#print axioms GrhBachBridge.statement_primRootExecCorrect
#print axioms GrhBachBridge.statement_primRootFinal
#print axioms GrhBachBridge.statement_subgroupBoundUnit
#print axioms GrhBachBridge.millerTest_iff_prime_of_GRH
#print axioms GrhBachBridge.millerTestWith_iff_prime
#print axioms GrhBachBridge.millerGrh_bachSubgroupBound
#print axioms GrhBachBridge.millerGrh_bach_iff_ankeny
#print axioms GrhBachBridge.cBridge_log_sq_le_millerBound1100
-- The smoothed route (package A's SmoothedPsiBound), no remaining analytic hypothesis
#print axioms GrhBachBridge.smoothedPsiBound
#print axioms GrhBachBridge.smoothedPsiBound_of_GRH
#print axioms GrhBachBridge.smoothedPsiBoundWeak_of_strong
#print axioms GrhBachBridge.smoothedPsiBoundWeak
#print axioms GrhBachBridge.cSmooth_pos
#print axioms GrhBachBridge.deterministic_primRoot_smoothed
#print axioms GrhBachBridge.deterministic_primRoot_smoothed_weak
#print axioms GrhBachBridge.miller_witness_smoothed
#print axioms GrhBachBridge.miller_witness_smoothed_explicit
#print axioms GrhBachBridge.subgroupBound_smoothed
#print axioms GrhBachBridge.primRoot_final_smoothed
#print axioms GrhBachBridge.statement_smoothedBound
#print axioms GrhBachBridge.statement_millerWitnessSmoothed
#print axioms GrhBachBridge.statement_primRootFinalSmoothed
-- Vendored DirichletSmoothing (an independent reviewer) and its inputs
#print axioms DirichletSmoothing.strongBound_of_integerEstimates
#print axioms DirichletSmoothing.strongBound_of_GRH_explicitFormula
#print axioms DirichletSmoothing.Integration.concrete_of_GRH
#print axioms DirichletSmoothing.Integration.packageA_strongBound
#print axioms Ankeny.norm_bachSum_le
#print axioms Erdos985.Analytic.bach_principal_of_GRH
-- GRH as the only hypothesis
#print axioms GrhBachBridge.primRoot_of_GRH
#print axioms GrhBachBridge.miller_witness_of_GRH
#print axioms GrhBachBridge.bach_cBridge_of_GRH
#print axioms GrhBachBridge.bachFromGRH_cBridge
#print axioms GrhBachBridge.bachCoprime_of_GRH
-- Statement comparison
#print axioms GrhBachBridge.ours_of_ankeny
#print axioms GrhBachBridge.coprime_of_ankeny
#print axioms GrhBachBridge.ankeny_of_coprime
#print axioms GrhBachBridge.coprime_iff_ankeny
#print axioms GrhBachBridge.grh_statements_agree
#print axioms GrhBachBridge.grh_A_iff_erdos985
-- Small moduli and constants
#print axioms GrhBachBridge.small_le
#print axioms GrhBachBridge.subgroup_eq_top_of_le_two
#print axioms GrhBachBridge.bach_small_trivial
#print axioms GrhBachBridge.cBach_le_cBridge
#print axioms GrhBachBridge.ankeny_mono
-- Ingredients, restated
#print axioms GrhBachBridge.grh
#print axioms GrhBachBridge.rrTheorem1
-- Vendored (ankeny-grh analytic branch, backported) and the Mathlib backport
#print axioms Ankeny.bach_of_numericOK
#print axioms Ankeny.numericOK_of_ge
#print axioms DirichletCharacter.IsPrimitive.inv
#print axioms DirichletCharacter.completedLFunction_ne_zero_of_one_le_re
#print axioms DirichletCharacter.rootNumber_mul_rootNumber_inv
#print axioms DirichletCharacter.rootNumber_ne_zero
#print axioms MillerGrh.prime_iff_of_bach
#print axioms MillerGrh.miller_of_bach
#print axioms MillerGrh.sppBool_iff
#print axioms MillerGrh.millerTest_iff_prime
#print axioms MillerGrh.exists_witness_of_bach
-- Upstream theorems combined here
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms Factoring.subexponentialRate
#print axioms PrimRoot.deterministic_primRoot_subgroup
#print axioms PrimRoot.RR_factorize_cost_bits
#print axioms Miller.exists_small_millerWitness
