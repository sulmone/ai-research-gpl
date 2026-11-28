# ai-research-gpl

GPL-3.0 companion to [`sulmone/ai-research`](https://github.com/sulmone/ai-research). It holds the research code that builds on GPL-3.0 sources, so the main repository can stay Apache-2.0.

Each project lives in its own folder, with its own README, checks and review record. Nothing here is peer-reviewed unless a project says so.

## Projects

| Folder | What it is | Status |
|---|---|---|
| [`grh-lean-bach-bridge/`](grh-lean-bach-bridge/) | Lean 4: from the machine-checked GRH (lsernau/grh-lean) to an Ankeny-type subgroup bound, Miller witnesses and a deterministic Miller-type primality test proved correct, with constant 21/5 and the standard axioms only. senamakel's ankeny-grh has the same constant with eight `native_decide` axioms; here the range `q < 2^17` is covered by certificates checked by the Lean kernel. It builds on senamakel/conjectures-lean (GPL-3.0) and on `ai-research/grh-lean-consequences` (Apache-2.0). | Reviewed by the AI committee (round 2.2: all three reviewers ready after revisions; no human referee). Release gate rehearsal passed. Second-machine replay: 270/270 bridge modules, identical axiom records |
| [`sharp-miller-cutoff/`](sharp-miller-cutoff/) | Sharp prime Miller witness cutoff $2(\log n/\log 9)^8$ for every odd composite, with equality at 9. Lean 4.35.0 assumes the seven-eighths strip. Lean 4.34.1 closes it with OpenAI’s pinned theorem. | Checked offline on both Lean pins |

## How each project is checked

The process is the same as in the main repository; see its [`docs/REVIEW-PROCESS.md`](https://github.com/sulmone/ai-research/blob/main/docs/REVIEW-PROCESS.md). Every Lean build is re-run from a clean state in a sandbox with no network. `#print axioms` must show only `propext`, `Classical.choice` and `Quot.sound`. Third-party sources are vendored with their commits pinned and every change listed. A committee of independent AI reviewers examines each project before release.

## Author and AI disclosure

Author: Diana Sulmone. The work was produced by AI systems under her direction and coordinated by her self-hosted home AI system. Each project states exactly which systems did what, what is machine-checked, and what has not been checked by a human.

## License

GNU General Public License v3.0; see [`LICENSE`](LICENSE). Vendored files keep their upstream licenses and notices; each project's `NOTICE` lists them.
