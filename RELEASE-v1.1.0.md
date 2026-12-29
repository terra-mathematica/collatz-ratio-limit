## Integer roots and boundedness criteria

This release extends the capped Collatz ratio limit to **every fixed positive integer coprime to three**, including 1. It also proves finite total variation of the normalized Syracuse cylinder probabilities at each positive integer, a uniform lower bound on units, and a joint smoothing estimate retaining the total gap length.

At height one, boundedness of every positive Collatz orbit is equivalent to sublinear growth of the capped tree size. Two finite formulations use one selected tree per interval or pairs of starts with a common record endpoint. **The required decay remains open.** Boundedness alone allows other cycles.

- [Read the paper](https://github.com/terra-mathematica/collatz-ratio-limit/blob/v1.1.0/integer/guide/Collatz-Integer-Trace.pdf) or use the PDF attached below.
- [Inspect the audit](https://github.com/terra-mathematica/collatz-ratio-limit/blob/v1.1.0/integer/AUDIT.md) and [the Lean statements](https://github.com/terra-mathematica/collatz-ratio-limit/blob/v1.1.0/integer/statements.txt).
- [Rebuild the proof and replay the proof terms](https://github.com/terra-mathematica/collatz-ratio-limit/blob/v1.1.0/integer/README.md) using Lean 4.37.0. The archive under **Source code** includes both proof developments, LaTeX, BibTeX, checksums and reproducible finite experiments.

The original `analytic/` development from v1.0.0 is unchanged. The new proof uses its definitions directly. The two sets of proof checks are separate. The computational tables are finite evidence only.

Terra Mathematica made extensive use of OpenAI's ChatGPT 6.3 in developing the mathematics, implementing and debugging the Lean proofs, checking computations and preparing the exposition. See the paper and the source notices for prior work and acknowledgements.
