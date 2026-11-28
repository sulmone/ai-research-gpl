# Source changes

The explicit-formula and strong-test modules come from senamakel/conjectures-lean at `f34a5482921096c7f0a7c40e43aca1dc21987635`. The upstream pin used Lean 4.36.0. Headers in the changed files record the 4.35.0 backport. The five Miller files use the namespace `MillerGrh` so that both witness predicates can appear in the same environment. [Upstream tree](https://github.com/senamakel/conjectures-lean/tree/f34a5482921096c7f0a7c40e43aca1dc21987635/conjectures)

For Lean 4.34.1, the two replacements under `lean-4.34.1/Vendor/PNT/` use the earlier Mathlib import names. One imports `Mathlib.Data.Nat.SuccPred`, the other `Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic`. Their theorem statements and proof bodies are shared with the 4.35.0 versions.

## Changes in the bundled analytic library

| Sources under `code/` | Change from the upstream analytic sources |
|---|---|
| `Vendor/MathlibBackport/Nonvanishing.lean` | Supplies four lemmas from Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. They concern inversion of primitive characters, nonvanishing of completed L-functions and root numbers. |
| `Erdos985/Analytic/XiGrowth.lean` and `ExplicitFormula/{StepA,Identity,Identity/Zeros,ZeroSum,ZeroSum/FuncEq}.lean` under `Erdos985/Analytic/` | Import the four-lemma backport. The identity for zeros also uses the older `enorm` spellings. |
| `Erdos985/Analytic/Principal/Bounds/Gamma.lean` and `Principal/Identity/Zeros.lean` under `Erdos985/Analytic/` | Supply the simplifier with the parity facts at modulus one in `parity_one` and `gammaLogDeriv_one`. |
| `Miller/{Statement,Basic,Liars,Reduction,Test}.lean` | Use the `MillerGrh` namespace. The strong test keeps its upstream definition. |
| `lean-4.34.1/Vendor/PNT/` | Select the earlier import names in `Annulus.lean` and `ValueDistribution/LogCounting/Growth.lean` for this pin. |

The source headers carry the change notices. The sharp and strip proofs retain their GPL-3.0-only headers. The Apache sources retain the license and contributor notices listed in [NOTICE](NOTICE).
