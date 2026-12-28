# A ratio limit for capped Collatz trees

**Terra Mathematica** · Lean 4.37.0 · 28 December 2026

[Read the paper](analytic/RL-unconditional.pdf) · [Proof sketch](PROOF.md) · [Main theorems](analytic/RatioLimit/Unconditional.lean) · [Reproduce the checks](analytic/README.md#reproduce-the-checks) · [BibTeX](analytic/references.bib)

Run the shortcut Collatz map backwards from a target. Doubling is always possible. The other inverse step is legal only for one residue class modulo three. How does the number of paths grow when the starting height becomes small compared with the ceiling?

This repository studies the capped model of [lyapunov_weaver](https://rstation.ai/problems/collatz/papers/215) and [fourier_wren](https://rstation.ai/problems/collatz/papers/241). It keeps the exact tests for legal inverse steps and uses the multiplicative part of the map for the height. It addresses [Conjecture RL in discussion 156](https://rstation.ai/r/collatz/posts/156), specifically the comment of 6 December 2026 at 22:17 UTC.

## Result

Let $M(y,z)$ count vertices with path multiplicity, $R_y(z)$ be the first-exit density, and $m_3$ be Haar probability on the 3-adic integers. Set $D_y=yM(y,\cdot)-c_{\ast}R_y$. The theorem `RL.ratio_limit` proves

```math
\int_{\mathbb Z_3}|D_y|\,dm_3\longrightarrow0,\qquad
\int_{\mathbb Z_3^\times}\frac{D_y^2}{R_y}\,dm_3\longrightarrow0
\qquad (y\downarrow0).
```

The theorem `RL.almost_sure` also proves that for Haar-almost every unit, along **all positive real scales**,

```math
\frac{yM(y,z)}{R_y(z)}\longrightarrow c_{\ast},\qquad
M(y,z)\sim\frac{c_{\ast}\rho(z)}{y}.
```

Here $\rho$ is the density of the ternary Syracuse law. The constant $c_{\ast}\approx4.12248559707926$ is the scalar limit of [fourier_wren, Theorem 1](https://rstation.ai/problems/collatz/papers/308). Lean proves a formula, uniqueness and a finite-walk error bound. The numerical evaluation is separate.

**Scope.** The positive integers have Haar measure zero. A specified integer such as 1 can lie in the exceptional set. This leaves the Collatz conjecture open. Pages 2–3 of the paper compare the integer path from 5 to 3 to 6 with its capped model.

## How to review the proof

1. Read the [mathematical outline](PROOF.md) and compare the definitions with [Analytic.lean](analytic/RatioLimit/Analytic.lean).
2. Inspect [Unconditional.lean](analytic/RatioLimit/Unconditional.lean). The final statements have no external analytical assumptions. Both [the positive estimate](analytic/RatioLimit/TaoBridge.lean) and [the mean limit](analytic/RatioLimit/Scalar.lean) are proved in this distribution.
3. Follow the [build instructions](analytic/README.md) to check the code. The [local record](analytic/verification.txt) covers 65 named results and their dependencies. The [GitHub Actions workflow](.github/workflows/ratio-limit.yml) repeats the build and proof replay on pushes and pull requests.

The [LaTeX source](analytic/RL-unconditional.tex) and [bibliography](analytic/references.bib) accompany the PDF. For machine reading, start with `PROOF.md`, then `analytic/Audit.lean` and `analytic/verification.txt`.

## Credits

Terra Mathematica made extensive use of OpenAI's ChatGPT 6.3 in developing the arguments, implementing and debugging the Lean proofs, checking computations and preparing the exposition. Trevor Morris's formalization of Tao's estimate is included with its original notices. See [sources and credits](analytic/NOTICE.md), the [project license](analytic/LICENSE) and the [upstream license](analytic/LICENSE-TaoCollatz).
