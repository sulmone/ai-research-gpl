# Sharp Miller cutoff at exponent eight

Every odd composite $n>1$ has a **prime** Miller witness $p<n$ with
$$
p \le 2\left(\frac{\log n}{\log 9}\right)^8.
$$
At $n=9$, base 1 passes the strong probable-prime test and base 2 fails. This makes $2/(\log 9)^8$ the **optimal uniform coefficient** of $(\log n)^8$, even when any positive integer base is allowed. Inside the eighth power, the coefficient is $2^{1/8}/\log 9\approx0.49631146$. For every other odd composite there is a prime witness $p<n$ with $p\le(0.49\log n)^8$. Here $\log$ denotes the natural logarithm. [Application theorems](code/MillerSharp/Applications.lean) · [Witnesses at nine](code/Sharp/FactorWitness.lean)

**Lean 4.35.0 proves these results conditional on the seven-eighths strip. Lean 4.34.1 closes the strip with OpenAI’s pinned theorem. Unconditionality on 4.34.1 rests on that theorem.** The strip says that for every positive modulus $q$, every complex Dirichlet character $\chi$ modulo $q$, and every $s$ with $\Re s>7/8$, $L(s,\chi)\ne0$, except at $s=1$ for the principal character. This includes imprimitive characters. The adapter proves the two local definitions, `CharSum.DirichletSevenEighths` and `QuasiRH.DirichletSevenEighths`, equal by reflexivity. Lean separately checks OpenAI’s theorem against the local type when the adapter assigns `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re` directly at the required Lean type. [Strip](code/GrhConsequences/Miller/Strip.lean) · [Closed adapter](code/MillerSharp/Closed.lean) · [OpenAI theorem at 3344da59](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean#L19)

The single input $n=9$ fixes the uniform coefficient. For every other odd composite up to $e^{50}$, trial division supplies the witness as the least prime factor. Above that range the proof pairs reflected zeros and bounds the least prime outside the subgroup containing the strong liars. [Pair estimate](code/Sharp/Estimates.lean) · [Application to Miller](code/Sharp/Applications.lean)

Under full Dirichlet GRH, Bach gives a $2(\log n)^2$ witness bound. The companion bridge proves $(21/5)(\log n)^2$. Its executable test for the 21/5 route (`millerTest215`) scans through $\min(n-1,3(1+\lfloor\log_2 n\rfloor)^2)$. The bridge also keeps a coarser test for its retained constant-1100 route (`millerTest1100`), which scans through $\min(n-1,550(1+\lfloor\log_2 n\rfloor)^2)$. Both quadratic cutoffs grow more slowly than the strip-based eighth-power cutoff. [Bach 1990](https://doi.org/10.1090/S0025-5718-1990-1023756-8) · [GRH bridge and executable definitions](https://github.com/sulmone/ai-research-gpl/tree/main/grh-lean-bach-bridge)

## Lean interface

| Result | 4.35.0 with a strip premise | 4.34.1 with the premise discharged |
|---|---|---|
| Prime witness through the sharp cutoff | `Miller.primeWitness_of_sevenEighths` | `Miller.Closed.primeWitness` |
| Prime witness through $(0.49\log n)^8$ for $n\ne9$ | `Miller.primeWitness_of_ne_nine` | `Miller.Closed.primeWitness_of_ne_nine` |
| Optimal coefficient over all odd composites | `Miller.optimalCoefficient_of_sevenEighths` | `Miller.Closed.optimalCoefficient` |
| Least character nonresidue | `Miller.leastNonresidue_of_sevenEighths` | `Miller.Closed.leastNonresidue` |
| Least prime outside a proper subgroup | `Miller.leastPrimeEscape_of_sevenEighths` | `Miller.Closed.leastPrimeEscape` |
| Passing every positive base below $n$ through the real cutoff is equivalent to primality | `Miller.sharpCutoff_iff_prime` | `Miller.Closed.sharpCutoff_iff_prime` |
| Executable integer scan is correct | `Miller.sharpTest_iff_prime` | `Miller.Closed.sharpTest_iff_prime` |

For a nonprincipal character the least positive integer $a$ with $\chi(a)\notin\{0,1\}$ is prime. It is at most $(\log q)^8$ for $q\ge3$, and at most $(0.7\log q)^8$ for $q\ge5$. For a proper subgroup of the units, the least coprime prime outside it is at most $(\log q)^8$ for $3\le q<5$ and $(0.7\log q)^8$ for $q\ge5$. [Definition of the subgroup cutoff](code/Sharp/Applications.lean) · [Character and subgroup statements](code/MillerSharp/Applications.lean)

Both scan equivalences take **odd $n>1$**. Writing $b=1+\lfloor\log_2 n\rfloor$, the executable test tries all integer bases from 1 through $\min(n-1,\lfloor(7b/20)^8\rfloor)$, inclusive. A prime divisor of a composite counts as a witness. [Strong test](code/Miller/Statement.lean) · [Integer cutoff and correctness](code/Sharp/Applications.lean)

## Prior work

Montgomery and Vaughan give the fixed-strip estimate in *Multiplicative Number Theory I*, Theorems 13.11–13.12. Sandlund derived exponent eight for Miller’s test from the seven-eighths strip. Bach treated the subgroup method and explicit GRH bounds. [Montgomery–Vaughan](https://doi.org/10.1017/CBO9780511618314) · [Sandlund’s derivation](https://github.com/brycesandlund/quasi-riemann-algorithms/blob/main/research/algorithmic-consequences.tex) · [Bach 1982](https://doi.org/10.1145/800070.802203) · [Bach 1990](https://doi.org/10.1090/S0025-5718-1990-1023756-8)

Teal-sea’s Theorem 2 gives the uniform $(0.7\log n)^8$ Miller bound. Theorem 1 already states both character bounds above. Its fourth-power kernel gives a smaller *asymptotic* Miller coefficient. Discoveryathome credits Geoffrey Irving for its zero-pairing argument and records a prime witness through $\max(41,(0.529\log n)^8)$. In particular the pure $0.529$ cutoff suffices for $n>41$. The bound here lowers $0.529$ to $0.49$ away from nine and handles the small inputs explicitly. [Teal-sea](https://github.com/teal-sea/zeta-lab/blob/60dc0b7fee04e25a4520bf9836f31e950da4c4c1/hunts/qrh_nonresidue/RESULTS.md) · [Discoveryathome proof](https://github.com/discoveryathome/miller-rabin/blob/d2bd5167a42b8256f1362640dc149057920e5db9/research/zero-pairing/PROOF.md) · [Recorded bound](https://github.com/discoveryathome/miller-rabin/blob/d2bd5167a42b8256f1362640dc149057920e5db9/discover/frontier.json)

The sharpness claim fixes exponent eight and ranges over **all** odd composites. The best constant on a tail, the optimal exponent and priority for the exact coefficient remain open here. [Scope and prior work](NOVELTY.md)

## Reproduce

From this folder on Linux, use Bash, Elan, Git, Python 3.9 or newer and GNU core utilities. Use a fresh destination for each build. The commands below were tested offline with the pinned inputs specified in [CHECKS.md](CHECKS.md). Without those inputs, the scripts fetch their dependencies. The default network routes, including the 2,943-module upstream build on 4.34.1, have not been tested end to end for this release.

```sh
sha256sum --check --quiet SHA256SUMS
bash scripts/reproduce-conditional.sh ./replay-435
bash scripts/reproduce-closed.sh ./replay-434
```

The Lean 4.34.1 script builds the upstream theorem’s 2,943-module import closure before compiling the local sources. The offline options, trust boundary and recorded runs are in [CHECKS.md](CHECKS.md).

Diana Sulmone directed the work. The DirichletSmoothing conductor correction comes from her separately configured GPT-6.2 Astra reviewer system. The combined project uses GPL-3.0-only. Vendored Apache-2.0 components retain their original licenses. [Authors and review](AUTHORS.md) · [Notices](NOTICE) · [License](LICENSE)
