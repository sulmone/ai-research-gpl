# Reproducing the proof

The two builds use different versions of Lean and Mathlib. The 4.35.0 interface accepts the seven-eighths strip as an ordinary theorem argument. Its axiom list therefore cannot demonstrate that the strip holds. On 4.34.1 the proof term for that argument is OpenAI’s nonvanishing theorem. [Conditional interface](code/MillerSharp/Applications.lean) · [Closed interface](code/MillerSharp/Closed.lean)

| Input | Lean 4.35.0 | Lean 4.34.1 |
|---|---|---|
| Mathlib revision | `56a005855ea17e0b0958f73ec801ae140b0a1679` | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| OpenAI Lean revision | The strip is explicit | `3344da59991ed94f9ba711217b29c1d760badfa6` |
| Local sources | 104 modules | Same 104 modules with two compatible import paths, plus `MillerSharp.Closed` |
| Entry point | `scripts/reproduce-conditional.sh` | `scripts/reproduce-closed.sh` |

## Commands

Install Elan, Bash, Git, Python 3.9 or later, GNU coreutils and tar. Run both scripts from the project folder. Each creates its output directory and refuses an existing one. Both command lines were checked with the offline inputs below. The default network fetches and complete upstream source build have not been tested end to end for this release.

```sh
sha256sum --check --quiet SHA256SUMS
bash scripts/reproduce-conditional.sh ./replay-435
bash scripts/reproduce-closed.sh ./replay-434
```

The 4.35.0 script copies the sources into a fresh Lake project, fetches the revisions in the manifest and retrieves prebuilt Mathlib objects. With a complete local Mathlib cache, set `MATHLIB_PACKAGES` to the absolute path of the packages directory containing the pinned Mathlib and its eight dependencies. The script checks their Git revisions before building. [Manifest](code/lake-manifest.json) · [4.35.0 driver](scripts/reproduce-conditional.sh)

The 4.34.1 script fetches Mathlib and openai/math. It obtains PrimeNumberTheoremAnd at `c39a751132c88b6e8080b74c74023fd95b3d8be0` and Rellich–Kondrachov at `70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23`. These external dependencies serve OpenAI’s proof. The local proof uses a separate, vendored PrimeNumberTheoremAnd snapshot at a4fb6989. The script applies the two patches shipped in the pinned OpenAI tree. It builds the 2,943 required upstream modules in import order, followed by all local modules. [4.34.1 driver](scripts/reproduce-closed.sh) · [Source closure builder](scripts/build-oai.py) · [Pinned patches](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches)

For the offline 4.34.1 route, set the following variables to absolute paths before running the same script.

| Variable | Expected input |
|---|---|
| `MATHLIB_CHECKOUT` | Pinned Mathlib checkout with its prebuilt library and dependencies |
| `OPENAI_MATH_CHECKOUT` | Pinned openai/math checkout containing `lean/OAI/` |
| `OAI_OBJECT_DIR` | Matching compiled upstream library with `OAI/NumberTheory/DirichletL/Nonvanishing.olean` and its OAI imports |
| `OAI_EXTRA_LIBS` | Optional colon-separated library directories for imports housed in other packages |

The offline script checks both Git revisions, compares the endpoint source with its pinned blob, recompiles it and compares the object byte for byte with the cache. It then uses the matching object and its imports to compile the closed adapter. This route trusts the supplied dependency objects. The public source route rebuilds the upstream import closure.

Both scripts run the axiom checks, nine executable guards and a targeted kernel replay for each local module. The check log for each module must name that module. The theorem inventory enumerates public theorem constants in the local namespaces imported by the conditional interface. A separate list adds the closed declarations and the upstream theorem on 4.34.1. The checker accepts subsets of `propext`, `Classical.choice` and `Quot.sound`. The seven headline theorems on each pin use exactly those three axioms. Lean’s `leanchecker` replays the compiled module with the Lean kernel. Its imports come from the compiled libraries. [Checker](scripts/check.sh) · [Module list](scripts/modules.txt) · [Axiom inventory](scripts/ProofTheoremNames.lean) · [Guards](scripts/Examples.lean)

## Recorded run

On 28 November 2026, both public drivers ran on Linux in a network-disabled bubblewrap sandbox. The machine enforced a 16 GiB limit, zero swap and affinity to four CPUs. Each pin started with an empty local object directory. The builds ran one after the other, and the driver invoked the kernel checker for each named local module. Some names also select local submodules with the same prefix.

| Observed result | 4.35.0 | 4.34.1 |
|---|---:|---:|
| Local modules compiled from source | 104 | 105 |
| Targeted kernel replays accepted | 104 | 105 |
| Named conditional axiom records accepted | 60 | 60 |
| Public theorem records accepted from the local libraries in the conditional import closure | 1,103 | 1,103 |
| Extra records for the closed interface and upstream theorem | — | 10 |
| Executable guards passed | 9 | 9 |

The 60 named records and the 1,103 public theorem records agreed across pins. These lists overlap. The ten additional records cover the nine closed declarations and OpenAI’s theorem. The closed record also contains Lean’s printed type for the upstream theorem. The library inventory below contains the axiom records, with wrapped lines joined and compiler diagnostics omitted. The drivers retain the original output under `checks/` inside the chosen destination. The compilers emitted style, module-system and deprecation warnings. [Named conditional records](checks/conditional-axioms.txt) · [Closed and upstream records](checks/closed-axioms.txt) · [Library inventory](checks/proof-axioms.txt)

The 4.35.0 build used read-only cached Mathlib and checked all nine package revisions against the manifest. The 4.34.1 build used the offline route. Its recompiled OpenAI theorem object had SHA-256 `60c49aed11e88a0d1115eb231972cf0ce167b503daf23a7fef73ed96f476ad7a`, identical to the cached object. The 4.34.1 source order covered 2,924 pinned OpenAI files, four PrimeNumberTheoremAnd files and fifteen Rellich–Kondrachov files. All 2,924 OpenAI source files matched their pinned Git blobs. This run checked the local composition using cached upstream imports. A fresh network download and compilation of all 2,943 upstream modules remain outside this run.
