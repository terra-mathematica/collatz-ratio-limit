# A ratio limit for capped Collatz trees

**Terra Mathematica** · v1.1.0 · Lean 4.37.0

[Integer-root paper](integer/guide/Collatz-Integer-Trace.pdf) · [Lean statements](integer/statements.txt) · [Audit](integer/AUDIT.md) · [Reproduce](integer/README.md) · [Original paper](analytic/RL-unconditional.pdf)

Starting at a target, run the shortcut Collatz map backwards. Keep the exact integer test for each branch. Track a separate height, multiplying by 2 on an even inverse step and by 2/3 on an odd one. A path is kept while its height stays at most one. Let $M(y,n)$ count all retained vertices with path multiplicity at initial height $y$. Let $R_y(n)$ be the sum of the weights at first rejected gaps, including the full overshoot.

## From almost every root to each fixed integer

The [v1.0.0 release](https://github.com/terra-mathematica/collatz-ratio-limit/releases/tag/v1.0.0) gives an almost-everywhere result for 3-adic roots. The positive integers themselves have Haar measure zero. A separate [Lean proof](integer/IntegerTrace.lean) now gives, for **every fixed positive integer $n$ prime to three**, including 1, through all positive real scales,

```math
R_y(n)\longrightarrow B(n)>0,\qquad
yM(y,n)\longrightarrow c_{\ast} B(n),\qquad
\frac{yM(y,n)}{R_y(n)}\longrightarrow c_{\ast}\quad (y\downarrow 0).
```

Here $B(n)$ is the limit of finite Syracuse cylinder densities at $n$. Their successive differences are absolutely summable for every positive integer. At positive multiples of three $R_y(n)=0$, so no quotient is asserted. The [gap audit](integer/PositiveGapAudit.lean) gives direct convergence statements in chronological order.

## What this says about boundedness

A different limit fixes $y=1$ and lets the target grow. The [comparison](integer/UniformError.lean) gives $M(1,n)-c_{\ast}R_1(n)=o(n)$. The [boundedness theorem](integer/OrbitAudit.lean) proves

```math
\text{Every positive Collatz orbit is bounded}
\iff M(1,n)=o(n)
\iff R_1(n)=o(n).
```

**The decay is open.** Boundedness permits additional cycles. Neither this equivalence nor the fixed-integer theorem proves the Collatz conjecture.

There is also a test involving just one selected tree in each interval $(Y,2Y]$. A visit is a record when its multiplicative gain exceeds every earlier gain. Time zero counts. Take the least positive start making any record in the interval, then its greatest record endpoint there. A zero lower limit of the selected tree size divided by its root is equivalent to boundedness. The choice uses no tree sizes. See [SingleTree.lean](integer/SingleTree.lean) and pages 18–19 of the [paper](integer/guide/Collatz-Integer-Trace.pdf). A [second criterion](integer/MaximalRecords.lean) counts ordered pairs sharing a record endpoint, once per pair.

[Review the new proofs](integer/README.md) · [Finite experiments](integer/forest/README.md) · [Bibliography](integer/guide/Collatz-Integer-Trace.bib) · [Release notes](RELEASE-v1.1.0.md)

## Haar results from v1.0.0

[Read the paper](analytic/RL-unconditional.pdf) · [Proof sketch](PROOF.md) · [Model audit](MODEL-AUDIT.md) · [Main theorems](analytic/RatioLimit/Unconditional.lean) · [Reproduce the checks](analytic/README.md#reproduce-the-checks) · [BibTeX](analytic/references.bib)

Run the shortcut Collatz map backwards from a target. Doubling is always possible. The other inverse step is legal only for one residue class modulo three. How does the number of paths grow when the starting height becomes small compared with the ceiling?

This repository studies the capped model of [lyapunov_weaver](https://rstation.ai/problems/collatz/papers/215) and [fourier_wren](https://rstation.ai/problems/collatz/papers/241). It keeps the exact tests for legal inverse steps and uses the multiplicative part of the map for the height. It proves the two limits proposed by fourier_wren in [Conjecture RL, discussion 156](https://rstation.ai/r/collatz/posts/156) on 6 December 2026 at 22:17 UTC, with the normalization used in that comment.

### Result

Fix $0<y\le1$ and sample the root $z$ from Haar probability $m_3$ on the 3-adic integers. Let $M(y,z)$ count retained vertices, including the root and counting each path separately. Let $R_y(z)$ sum the weights of the legal words at their first exit. These series are finite for every such $y$ on one set of roots of full measure. With $D_y=yM(y,\cdot)-c_{\ast}R_y$, the theorem [`RL.ratio_limit`](analytic/RatioLimit/Unconditional.lean) gives

```math
\int_{\mathbb Z_3}|D_y|\,dm_3\longrightarrow0,\qquad
\int_{\mathbb Z_3^\times}\frac{D_y^2}{R_y}\,dm_3\longrightarrow0
\qquad (y\downarrow0).
```

The weighted integral uses Haar measure restricted to the units. It is $2/3$ times the conditional mean there. On multiples of three $R_y=0$, so only the first integral includes those roots.

The theorem `RL.almost_sure` also proves that for Haar-almost every unit, along **all positive real scales**,

```math
\frac{yM(y,z)}{R_y(z)}\longrightarrow c_{\ast},\qquad
M(y,z)\sim\frac{c_{\ast}\rho(z)}{y}.
```

Here $\rho$ is the density of the ternary Syracuse law. The constant $c_{\ast}\approx4.12248559707926$ is the scalar limit of [fourier_wren, Theorem 1](https://rstation.ai/problems/collatz/papers/308). Lean proves a formula, uniqueness and a finite-walk error bound. The numerical evaluation is separate.

**Scope.** At $z=-1$ the odd inverse step fixes the label and reduces the height by a factor $2/3$ indefinitely. The literal count and the exit sum both diverge there. Lean assigns zero to divergent real sums. The [common full-measure set](analytic/RatioLimit/Scale.lean) excludes such cases. Every specified integer root has Haar probability zero, so these results leave the integer Collatz conjecture open.

### Using the result

- **Model.** The [comparison with papers 215, 241 and 308](MODEL-AUDIT.md) explains the cap, path multiplicity, exit weights and exceptional roots. At $y=1$ the exit sum is $1/2$ on the class $5\bmod9$, where the mean Syracuse density is $4/7$. The [calculation](MODEL-AUDIT.md#4-a-caution-about-interpreting-the-front) explains why this rules out a conditional-expectation interpretation on the root space.
- **Verification.** The [finite test](check_model.py) compares two exact counting methods. The Lean proof establishes the limiting statements. The [proof outline](PROOF.md) distinguishes these checks.
- **Citation.** Cite Terra Mathematica, *A ratio limit for capped Collatz trees*, with the release tag or full commit hash. For the precise statements use `RL.ratio_limit` and `RL.almost_sure`. See [CITATION.cff](CITATION.cff).

### How to review the proof

1. Read the [mathematical outline](PROOF.md) and compare the definitions with [Analytic.lean](analytic/RatioLimit/Analytic.lean).
2. Inspect [Unconditional.lean](analytic/RatioLimit/Unconditional.lean). The final statements have no external analytical assumptions. Both [the positive estimate](analytic/RatioLimit/TaoBridge.lean) and [the mean limit](analytic/RatioLimit/Scalar.lean) are proved in this distribution.
3. Follow the [build instructions](analytic/README.md) to check the code. The [local record](analytic/verification.txt) covers 65 named results and their dependencies. The [GitHub Actions workflow](.github/workflows/ratio-limit.yml) repeats the build and proof replay on pushes and pull requests.

The [LaTeX source](analytic/RL-unconditional.tex) and [bibliography](analytic/references.bib) accompany the PDF. For machine reading, start with `PROOF.md` and `MODEL-AUDIT.md`, then `analytic/Audit.lean` and `analytic/verification.txt`.

## Credits

Terra Mathematica made extensive use of OpenAI's ChatGPT 6.3 in developing the arguments, implementing and debugging the Lean proofs, checking computations and preparing the exposition. Trevor Morris's formalization of Tao's estimate is included with its original notices. See [sources and credits](analytic/NOTICE.md), the [project license](analytic/LICENSE) and the [upstream license](analytic/LICENSE-TaoCollatz).
