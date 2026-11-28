# Authors

- Diana Sulmone

The Lean code and the text were produced with AI systems under the author's direction. Most of
the mathematics is not ours: the analytic proof comes from senamakel/conjectures-lean, GRH from
grh-lean (see NOTICE).

## AI disclosure

- **Author and responsibility.** Diana Sulmone directed this work and decided to publish it.
  She takes responsibility for its release. She did not check the Lean files line by line; they
  were checked by the Lean kernel and by the process below, not by a human referee.
- **Coordination.** The author's self-hosted home AI system coordinated the work: it assigned
  the research jobs, ran the checks in a sandbox and kept the logs.
- **Who did what.**
    - Claude Opus 5.5 (Anthropic) chose the route, backported the vendored files to Lean
      v4.35.0, vendored the five miller-grh files (renaming their namespace), wrote
      `GrhBachBridge/Bound.lean`, `Final.lean` and `Statement.lean`, adapted
      `GrhBachBridge/MillerTest.lean` from miller-grh's `Miller/Test.lean` (the base bound
      became a parameter), ran the builds and the checks, and wrote this folder's text and
      scripts.
    - The DirichletSmoothing library (`code/DirichletSmoothing/`, Apache-2.0) is by an
      independent reviewer, AI-assisted according to its own provenance file. The author's
      pipeline reproduced its build and its concrete instantiation before it was vendored here.
      Claude Opus 5.5 wrote `GrhBachBridge/Smoothed.lean`, which connects it to package A.
    - GPT-6.2 Astra (OpenAI, through Codex), as a member of the review committee of package A,
      proposed the route: use only the analytic branch of ankeny-grh, which has no
      `native_decide`, and cover small moduli by a weaker argument. In a later list of research
      jobs it proposed restoring the constant 21/5 with kernel-checked certificates.
    - Claude Opus 5.5 designed the certificates for `q < 2^17`, wrote the generator
      (`certgen/`), the checker and its soundness proof (`code/J2Cert/Check.lean`, `Sound.lean`,
      `Final.lean`; `yOf_le` and the proof shape adapted from ankeny-grh) and
      `GrhBachBridge/Sharp.lean`, and ran the builds. The certificate data is generated and
      checked by the kernel.
    - A locally hosted open-weight model (GLM-5.3-Flash) is available to the pipeline for
      drafts; it wrote no file of this repository.
- **Machine checks.** Lean v4.35.0 kernel, Mathlib commit
  56a005855ea17e0b0958f73ec801ae140b0a1679. `#print axioms` shows only `propext`,
  `Classical.choice` and `Quot.sound` for every theorem of the bridge (exactly these three for
  all but seven arithmetic lemmas of `J2Cert/Sound.lean`, which use a subset), checked by
  script and again from the Lean environment (`scripts/AxiomsEnv.lean`);
  `leanchecker` (Lean's own kernel, re-run on the compiled files; not an independent kernel)
  accepts every bridge, certificate and vendored module. See CHECKS.md.
- **Review committee.** Round 1 (2026-11-27): GPT-6.2 Astra (OpenAI, through Codex,
  read-only access to the files) "not ready"; Gemini 4 Carbon (Google, text only) and Claude
  Fable 5.2 (Anthropic, text only) "ready after revisions". Every objection and our answer are
  in DEFENSE-R1.md. Round 2 (this revision): in round 2.1 Astra answered "not ready" and Carbon and Fable "ready after revisions"; in round 2.2 all three answered "ready after revisions". The objections and changes are in DEFENSE-R2.md. The model that wrote this work never reviewed it. The committee and the
  authoring models overlap by vendor: Fable, like the authoring models, is an Anthropic model.
- **What is not established.** No human referee has checked these statements or the vendored
  proofs, and no human has read the final statements. That is the main remaining risk: the
  kernel checks the proofs, but only reading checks that the statements say what the README
  says. To make that reading small, `code/GrhBachBridge/Statement.lean` states the headline
  theorems in a context of Mathlib, package A's core and six small vendored files only.
