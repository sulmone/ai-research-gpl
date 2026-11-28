# Vendored: DirichletSmoothing (Apache-2.0)

Author: an independent reviewer (the files name no author). Received in a review handoff on
2026-11-27 as the package "dirichlet-character-smoothing" (Lean v4.35.0, Mathlib 56a00585).
License: Apache License, Version 2.0 (`LICENSE` here, the stock text). These files stay under
that license inside this GPL-3.0 work.

Files (content unchanged; SHA-256 of the received files in `SOURCE-SHA256SUMS`):

| Here | Received as |
|---|---|
| `code/DirichletSmoothing.lean` | `DirichletSmoothing.lean` |
| `code/DirichletSmoothing/{Conductor,Explicit,IntegerReal,MovingCutoff,Sharp,ZeroWindow}.lean` | `DirichletSmoothing/*.lean` |
| `code/DirichletSmoothing/ConcreteBridge.lean` | `optional/ConcreteBridge.lean` (moved, so its module name is now `DirichletSmoothing.ConcreteBridge`; content unchanged) |

Not vendored: the package's 4.33.1 adapter (`optional/archive/`) and anything from the original
unlicensed GRH archive. The library proves transfer results from integer-cutoff estimates (or an
explicit formula) to `StrongBound`, which is package A's `CharSum.SmoothedPsiBound` by
definitional equality; `ConcreteBridge.lean` instantiates it with ankeny-grh's
`Ankeny.norm_bachSum_le` and erdos-985's `Erdos985.Analytic.bach_principal_of_GRH` (vendored here,
GPL-3.0) and grh-lean's GRH.
