# A ratio limit for capped Collatz trees in Lean 4

**Terra Mathematica** · [Mathematical outline](../PROOF.md) · [LaTeX](RL-unconditional.tex) · [BibTeX](references.bib)

[Reader’s guide](RL-unconditional.pdf) · [Final statements](RatioLimit/Unconditional.lean) · [Sources](NOTICE.md) · [Lean audit](Audit.lean) · [Model audit](../MODEL-AUDIT.md) · [Verification record](verification.txt)

For a capped inverse tree at height $y$ with root $z$, let $M(y,z)$ count vertices with path multiplicity and let $R_y$ be the first-exit likelihood. Write $m_3$ for Haar probability on the 3-adic integers. The theorem `RL.ratio_limit` proves both limits in [discussion 156](https://rstation.ai/r/collatz/posts/156). It takes no hypotheses. With $D_y=yM-c_{\ast}R_y$, as $y$ tends to zero through positive real values,

```math
\int_{\mathbb Z_3} |D_y|\,dm_3 \to 0,\qquad
\int_{\mathbb Z_3^\times} D_y^2/R_y\,dm_3 \to 0.
```

The second integral uses Haar measure restricted to units, of total measure $2/3$. On nonunits $R_y=0$ and the whole even run is counted in $M$. The theorem `RL.ratio_integrable` justifies both integrals. On a common full-measure subset of units, `RL.simultaneous_bounds` gives a positive denominator at every real scale $0<y\le1$. The first limit fixes the constant uniquely by `RL.ratio_constant_unique`.

## How the analytical estimates are proved

Both former analytical inputs are now theorems. Neither is assumed in the main results. For ease of review the earlier parameterized proofs remain in the project with names ending in `_of_inputs`. The [public theorems](RatioLimit/Unconditional.lean) apply those results to the proved estimates.

1. [`RL.tao_input`](RatioLimit/TaoBridge.lean) uses Trevor Morris’s formalization of Tao’s positive estimate for the unrestricted walk. We use `TaoCollatz.renewal_white_encounters` at $n=2j$ and exponent six, with the representative of the negative frequency. A pair with total three has exactly two splits. If the ceiling retains just one, the surviving contribution has modulus $1/2$. This is why the positive estimate still works after pruning. See [the port and source credits](NOTICE.md).
2. [`RL.wren_mean`](RatioLimit/Scalar.lean) proves the scalar limit used from fourier_wren’s paper. The proof starts with the Haar mean $F(y)=\int yM(y,z)\,dm_3(z)$, which vanishes for $y>1$. For $0<y\le1$ it obeys $F(y)=y+F(2y)/2+F(2y/3)/2$. Propagating the upper limit to both children gives an arbitrarily fine multiplicative grid, and the monotonicity of $F(y)/y$ fills the gaps. A weighted comparison principle extends a lower bound from a single interval $[s,2s]$ to all smaller scales. No renewal theorem or quantitative convergence rate for $F$ is required.

## The constant

Integrating the recursion gives the formula used in `RL.cStar`,

```math
c_{\ast} = \frac{2-\int_{2/3}^1 F(y)\,dy/y}{\log(4/3)},\qquad 3\le c_{\ast}\le6.
```

A separate corollary [`RL.walk_constant_error`](RatioLimit/WalkConstant.lean) takes the uniform average $W_n$ of the minimum prefix product over words of length $n$ with factors $2$ and $2/3$. The empty prefix has product one. Lean proves

```math
0\le W_n-\tfrac12\log(4/3)c_{\ast}\le2q^n,\qquad
q=\tfrac12(\sqrt{1/2}+\sqrt{3/2})<1.
```

This controls the **walk horizon**. The ratio limits as $y\downarrow0$ are qualitative. For an optional rational computation run `python3 walk_bounds.py`. The program groups words by their first product below one and uses $q<29/30$ and a geometric bound on the series for $2\operatorname{atanh}(1/7)$. At $n=1500$ it gives

```math
4.12248559707926058536\le c_{\ast}\le 4.12248559707926058538.
```

The decimal evaluation is outside Lean. Run `python3 walk_crosscheck.py` to compare two integer recursions for all the finite averages up to length 1500. None of the Lean theorems relies on that computation.

## Almost-sure and maximal convergence

Write $c=c_{\ast}$. The theorem `RL.almost_sure` gives a density $\rho$ of the ternary Syracuse law. For Haar-almost every root, as $y\downarrow0$ through **all positive real scales**,

```math
 yM(y,z)\to c\rho(z),\qquad R_y(z)\to\rho(z).
```

On a common full-measure set of units, $\rho(z)>0$, $yM(y,z)/R_y(z)\to c$ and $M(y,z)\sim c\rho(z)/y$. After fixing any such typical unit one may let the scale multiplier $u(y)$ depend on the tree. If $u(y)\to\lambda>0$, then $M(u(y)y,z)/M(y,z)\to1/\lambda$.

The maximal estimates in [Unconditional](RatioLimit/Unconditional.lean) put the supremum **inside** the integral, with the scale chosen separately at each root. For example, for every real $1\le p<\infty$,

```math
\int_{\mathbb Z_3^\times}\sup_{0<y\le\delta}
\left|\frac{yM(y,z)}{R_y(z)}-c\right|^p\,dm_3(z)\to0\qquad(\delta\downarrow0).
```

The result also holds with the weight $R_y$ inside the supremum. The exact index type for `leftSup` is `Set.Ioc (0:ℝ) δ` in [ScaleSup](RatioLimit/ScaleSup.lean). The finite bounds, measurability and integrability used to interpret these suprema are proved. The positive integers form a Haar-null set. None of these results proves the Collatz conjecture or rules out escape at any specified integer.

## Reading the proof

The [definitions of `M`, `Φ` and `R`](RatioLimit/Analytic.lean) use words of gaps between odd steps. The [model audit](../MODEL-AUDIT.md) compares them with the original tree and first-exit formula, including the boundary $Y_i=2/3$. Its counterexample to a conditional-expectation interpretation is a separate hand calculation. The formal proof uses the explicit sum over exit words.

For divergent families Lean assigns zero to the real sum. The infinite tree at $z=-1$ illustrates why the distinction matters. In [Scale.lean](RatioLimit/Scale.lean), `RL.ae_counted` and `RL.ae_scale_summable` give ordinary convergent sums simultaneously for every $0<y\le1$ on a common full-measure set.

| Declaration | Source | Role |
| --- | --- | --- |
| `RL.ratio_limit`, `RL.almost_sure`, `RL.maximal_ratios` | [Unconditional](RatioLimit/Unconditional.lean) | Main statements with the proved inputs substituted. |
| `RL.meanΦ_rec_full`, `RL.near_one`, `RL.scalar_converges` | [ScalarTree](RatioLimit/ScalarTree.lean), [NearOne](RatioLimit/NearOne.lean), [ScalarLimit](RatioLimit/ScalarLimit.lean) | Recursion, grid and comparison. |
| `RL.cStar_bounds`, `RL.mean_identity` | [Scalar](RatioLimit/Scalar.lean), [ScalarBounds](RatioLimit/ScalarBounds.lean), [ScalarIdentity](RatioLimit/ScalarIdentity.lean) | Bound and identify the limit. |
| `RL.walkMean_error`, `RL.walk_paths` | [ScalarWalk](RatioLimit/ScalarWalk.lean), [WalkPaths](RatioLimit/WalkPaths.lean) | Relate integrated finite-depth counts to the minimum prefix product. |
| `RL.tao_input` | [TaoBridge](RatioLimit/TaoBridge.lean), [Reduction](TaoCollatz/Sec7/Reduction.lean) | Obtain the exact positive estimate from the renewal result. |
| `RL.projection_identity` | [Projection](RatioLimit/Projection.lean) | Compute the increment when revealing one more ternary digit. |
| `RL.uniform_pruning_limit` | [Envelope](RatioLimit/Envelope.lean) | Sum discrepancies uniformly over the allowed masks. |
| `RL.actual_bounds`, `RL.ratio_limit_of_inputs` | [Weighted](RatioLimit/Weighted.lean) | Tree bounds and passage to the second limit. |
| `RL.syracuse_unique`, `RL.positive_density_of_inputs` | [Common](RatioLimit/Common.lean), [Results](RatioLimit/Results.lean) | Identify the density and prove positivity on the units. |
| `RL.project_ae`, `RL.ae_scale_bounds`, `RL.grid_interpolate` | [HighAE](RatioLimit/HighAE.lean), [Scale](RatioLimit/Scale.lean), [Grid](RatioLimit/Grid.lean) | Go from sequences of scales to a limit along the full real parameter. |
| `RL.simultaneous_bounds`, `RL.maximal_ratios_of_inputs` | [Pathwise](RatioLimit/Pathwise.lean) | Uniform bounds on a common set and maximal limits. |

## Exact finite checks

From the repository root, run `python3 check_model.py` with Python 3.8 or newer. The test checks the fingerprint of the 110 Lean files, then compares direct tree traversal with the congruence formulas at 31 heights for all 729 classes modulo $3^6$. The depth bound includes the exit letter. Both algorithms include every terminal even run and sum the rejected tails exactly. This is a separate test of the model. The commands below run the formal checks.

## Reproduce the checks

Use a Linux machine with Lean installed through [elan](https://github.com/leanprover/elan), Git, Python 3 and Bash. Start in the `analytic` directory. The toolchain file selects Lean 4.37.0. Mathlib is pinned by commit in [lakefile.toml](lakefile.toml). The first run downloads external dependencies.

```bash
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
mapfile -t modules < mathlib-modules.txt
lake exe cache get "${modules[@]}"
lake build
lake env lean -DwarningAsError=true Audit.lean
```

For the full export and replay, run the following command after `lake build`.

```bash
lake env bash check.sh
```

This repeats the statement audit and exports the [65 named theorems](targets.txt) including their dependencies. [validate.py](validate.py) checks for missing targets and axioms outside the allowed list. The script replays the proof terms using `leanchecker --from-export`, `con-leche --verified` and `con-ron --verified`. All three must exit successfully. They are separate checks of the same proof objects. The script removes the temporary export on exit. The local export hash in the log identifies that run. Other builds can produce different serializations.

The final statements and their dependencies should both be reviewed. A conditional result can pass a check for unexpected axioms even when its hypotheses are still open. In [the verification record](verification.txt), check the statements of `RL.ratio_limit` and `RL.almost_sure` and the proofs of `RL.tao_input` and `RL.wren_mean`. The local build used a path manifest for cached dependencies. The archive uses the pinned public Git dependency. The [GitHub Actions workflow](../.github/workflows/ratio-limit.yml) repeats the build and replay on a fresh runner. Consult the run for the specific commit you are citing. The verification record describes the original local run.

To check the distributed file hashes from this directory, run `sha256sum --check SHA256SUMS`. The full project is distributed under [Apache 2.0](LICENSE). See [NOTICE.md](NOTICE.md) for attribution and port details.

## Rebuild the paper

The guide is a single LaTeX file. From the directory containing the source and bibliography run the following commands. A Debian installation with the TeX Live base, recommended and extra LaTeX packages, Latin Modern and BibTeX suffices.

```bash
pdflatex -halt-on-error RL-unconditional.tex
bibtex RL-unconditional
pdflatex -halt-on-error RL-unconditional.tex
pdflatex -halt-on-error RL-unconditional.tex
```

The PDF includes hyperlinks, a worked example and a proof sketch. A rebuild may have different PDF metadata and therefore a different digest. Verify the distributed checksums before recompiling. The Lean build is independent of TeX.
