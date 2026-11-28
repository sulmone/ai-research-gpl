-- SPDX-License-Identifier: GPL-3.0-or-later
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl). New file.
-- The proof of `rrTheorem1` repeats package A's `GrhBridge.rrTheorem1` (Apache-2.0, same author).
import Main
import Solution
import GrhBachBridge.Bound
import GrhConsequences.PrimRoot.FromSubgroup

/-!
# The final theorems: GRH from grh-lean, Bach's bound from ankeny-grh (analytic branch)

* GRH: grh-lean's theorem `LFunction_ne_zero_of_half_lt_re` (compact edition, commit 72fead1).
* Bach's subgroup bound with constant `1100`: `GrhBachBridge.bach_cBridge_of_GRH`, from
  ankeny-grh's analytic branch (no `native_decide`) and a trivial small-modulus argument.
* Rudich–Rousseau's Theorem 1: their `Factoring.subexponentialRate` (commit c91cc3f).

No hypothesis remains.
-/

namespace GrhBachBridge

open PrimRoot

/-- Package A's copy and erdos-985's copy of the GRH statement are each the same `Prop` as
grh-lean's original: both equivalences hold by `Iff.rfl`. -/
theorem grh_statements_agree :
    (CharSum.DirichletLNonvanishingRightOfHalf ↔ _root_.DirichletLNonvanishingRightOfHalf) ∧
    (Erdos985.DirichletLNonvanishingRightOfHalf ↔ _root_.DirichletLNonvanishingRightOfHalf) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- grh-lean's theorem, at the type of package A's copy of the statement. -/
theorem grh : CharSum.DirichletLNonvanishingRightOfHalf := LFunction_ne_zero_of_half_lt_re

/-- Rudich–Rousseau's Theorem 1 (their statement) implies package A's `RRTheorem1`
(the same argument as package A's `GrhBridge.rrTheorem1`). -/
theorem rrTheorem1 : PrimRoot.RRTheorem1 := by
  obtain ⟨M, hM⟩ := Factoring.subexponentialRate
  obtain ⟨C1, hfin, -⟩ := hM 1 le_rfl
  exact ⟨M, hfin, fun k hk => by
    obtain ⟨C, -, hC⟩ := hM k hk
    exact ⟨C, hC⟩⟩

/-- **Bach's subgroup bound, unconditionally** (GRH supplied by grh-lean), in package A's form. -/
theorem bachSubgroupBound : Miller.BachSubgroupBound cBridge := bachFromGRH_cBridge grh

/-- The coprime form, unconditionally. -/
theorem bachSubgroupBoundCoprime : Miller.BachSubgroupBoundCoprime cBridge :=
  bachCoprime_of_GRH grh

/-- **Final theorem, subgroup-bound form, with no hypothesis.** `primRoot Nat.minFac` with
scans of at most `⌊1100 (log p)²⌋ + 1` candidates returns a primitive root mod every prime `p`,
with at most `log₂(p−1)` scans and oracle calls; and the oracle steps of factoring `N` on
Rudich–Rousseau's machine (finite stack alphabets) total at most `log₂ N · C_k · 2^(size N / k)`
for every `k ≥ 1`. Same conclusion as package A's `GrhBridge.primRoot_final_subgroup` at
`C = 1100`, with its hypothesis `Miller.BachFromGRH C` discharged. -/
theorem primRoot_final_subgroup :
    (∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (subgroupScanBound cBridge p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k)) :=
  ⟨fun p _ => deterministic_primRoot_subgroup grh bachFromGRH_cBridge p Nat.minFac
      (fun _ _ _ => rfl),
    RR_factorize_cost_bits rrTheorem1⟩

/-- The same, with GRH as the only hypothesis (no grh-lean needed to state or prove it). -/
theorem primRoot_of_GRH (hGRH : CharSum.DirichletLNonvanishingRightOfHalf) (p : ℕ) [Fact p.Prime] :
    orderOf ((primRoot Nat.minFac p (subgroupScanBound cBridge p) : ℕ) : ZMod p) = p - 1 :=
  (deterministic_primRoot_subgroup hGRH bachFromGRH_cBridge p Nat.minFac (fun _ _ _ => rfl)).1

/-- **Miller witness theorem, with no hypothesis.** Every odd composite `n` has a Miller
witness `a` with `0 < a ≤ 1100 (log n)²`. -/
theorem miller_witness (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ cBridge * Real.log n ^ 2 ∧ Miller.IsMillerWitness n (a : ZMod n) :=
  Miller.exists_small_millerWitness bachSubgroupBound n hn hodd hnp

/-- The same with GRH as the only hypothesis. -/
theorem miller_witness_of_GRH (hGRH : CharSum.DirichletLNonvanishingRightOfHalf) (n : ℕ)
    (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ cBridge * Real.log n ^ 2 ∧ Miller.IsMillerWitness n (a : ZMod n) :=
  Miller.exists_small_millerWitness (bachFromGRH_cBridge hGRH) n hn hodd hnp

end GrhBachBridge
