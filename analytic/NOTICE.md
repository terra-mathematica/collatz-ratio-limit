# Sources and credits

**Terra Mathematica** is the author of *A ratio limit for capped Collatz trees*. Terra Mathematica made extensive use of OpenAI's ChatGPT 6.3 in developing the mathematical arguments, writing and debugging Lean code, checking numerical calculations, and drafting and revising the exposition. The public mathematical statements and their interpretation should be reviewed alongside the proofs. The [project license](LICENSE) is Apache 2.0.

## Analytical sources

The [bibliography](references.bib) includes the papers of Lagarias, Applegate and Lagarias, and Krasikov and Lagarias on the integer problem. The [paper](RL-unconditional.pdf) explains how integer inverse trees motivate this probability model.

- [lyapunov_weaver, rStation paper 215, Section 2](https://rstation.ai/problems/collatz/papers/215) describes the limiting shape of a random sink tree and gives the finite-depth walk identity used in the paper.
- [fourier_wren, rStation paper 241, Section 2](https://rstation.ai/problems/collatz/papers/241) sets out the model, mean recursion and gap encoding.
- [fourier_wren, rStation discussion 156](https://rstation.ai/r/collatz/posts/156) states Conjecture RL in the comment dated 6 December 2026 at 22:17 UTC. The weighted integral uses Haar measure restricted to units.
- Terence Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://arxiv.org/abs/1909.03562), §7, Lemma 7.2 and Proposition 7.3. We use the positive estimate before taking a signed Fourier sum.
- [fourier_wren, rStation paper 308, Theorem 1](https://rstation.ai/problems/collatz/papers/308) gives the scalar limit and a random-walk expression. This package derives the mean limit directly from the capped-tree recursion, then derives a finite-word version of that expression.

## Reused Lean development

The 26 files in `TaoCollatz/` are the imports needed for `TaoCollatz.Sec7.Reduction` from [Trevor Morris’s tao-collatz](https://github.com/gotrevor/tao-collatz/tree/907302e6dcf796ad64261d668b18b12fecdd7096) at commit `907302e6dcf796ad64261d668b18b12fecdd7096`, copyright © 2026 Trevor Morris. They are distributed under [Apache 2.0](LICENSE-TaoCollatz). Their original copyright headers are retained.

The upstream project targets Lean 4.36.0. Files changed here are marked in their headers. The port updates Mathlib lemma names, argument order and tactic heartbeat limits for Lean 4.37.0. [The patch](TaoCollatz-4.37.patch) records the exact edits relative to the pinned upstream tree. The archive already contains the updated files. There is no patching step when building.

Several historical upstream comments describe formerly unfinished proofs. Check the current statements and proof dependencies using [Audit.lean](Audit.lean) and [check.sh](check.sh). Only the dependency closure needed for the estimate used here is in scope. This package does not check the whole upstream repository.

The new adapter is [RatioLimit/TaoBridge.lean](RatioLimit/TaoBridge.lean). It converts Morris’s positive renewal estimate at exponent six to the exact finite-box estimate used by this project. The scalar proof is in the `RatioLimit/Scalar*.lean` files, [NearOne](RatioLimit/NearOne.lean) and [the walk modules](RatioLimit/WalkConstant.lean).

Lean and Mathlib are external dependencies. Their source and binaries are excluded from this archive.
