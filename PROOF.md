# A ratio limit for capped Collatz trees

**Terra Mathematica** · Mathematical outline and source index

This file is a self-contained summary of the model, quantifiers and proof. The [paper](analytic/RL-unconditional.pdf) gives the calculations. The [LaTeX source](analytic/RL-unconditional.tex) preserves the equations in plain text. All Lean names below belong to the namespace `RL` unless otherwise indicated.

## 1. Which inverse tree?

The shortcut Collatz map divides even integers by two and sends odd $n$ to $(3n+1)/2$. The conjecture says that the inverse generations of 1 contain every positive integer. Its two inverse steps from $v$ are $2v$ and, for $v=2\bmod 3$, $(2v-1)/3$.

The capped model studied in [paper 215](https://rstation.ai/problems/collatz/papers/215) and [paper 241](https://rstation.ai/problems/collatz/papers/241) starts from a real height $0<y\le 1$ and a 3-adic root $z$. Haar probability $m_3$ gives each residue class modulo $3^n$ probability $3^{-n}$. The root is chosen once. The entire tree is then deterministic.

| Edge from $(Y,x)$ | Arithmetic test | Child |
| --- | --- | --- |
| Even | Always | $(2Y,2x)$ |
| Odd | $2x\equiv 1\pmod{3}$ | $(2Y/3,(2x-1)/3)$ |

Keep a path if every height is at most 1, with equality allowed. The count $M(y,z)$ includes the root and counts paths with multiplicity. For an integer target $v$ and cap $X$ the actual scaled odd step has a correction $-1/(3X)$ omitted from the model height. At $v=5$, $X=6$, the integer path $5\to3\to6$ stays within the cap. Its model heights are $5/6,5/9,10/9$, so its last step is rejected.

## 2. Exit density and Syracuse law

An auxiliary word has independent gap lengths $e_i\ge1$ with probabilities $2^{-e_i}$. A gap consists of $e_i-1$ even steps and one odd step. Define

```math
D_n=\sum_{i=1}^n e_i,\qquad
B_n=\sum_{i=1}^n 3^{i-1}2^{-D_i},\qquad
Y_n=y2^{D_n}3^{-n}.
```

Arithmetic legality is $z\equiv B_n\bmod 3^n$. In the residue, negative powers of two use modular inversion. Let $T$ be the first $i\ge1$ with $Y_i>2/3$. The height immediately before that odd step is $3Y_i/2$, so this is precisely when the path first fails the ceiling test. The gap that causes the rejection is included.

A stopped word of $n$ gaps places its probability $2^{-D_n}$ uniformly on its legal cylinder, whose Haar measure is $3^{-n}$. Their sum is the first-exit density $R_y$ of integral one. The unrestricted compatible random residues $B_n\bmod 3^n$ define the ternary Syracuse law. Its density relative to Haar measure is denoted by $\rho$.

The Lean definitions use words of natural numbers with each gap stored as $e_i-1$. As usual for real sums in Lean, a nonsummable series is assigned zero. The proof establishes the required summability. See [the definitions](analytic/RatioLimit/Analytic.lean), [exit probabilities](analytic/RatioLimit/PrefixExitSum.lean) and [simultaneous estimates](analytic/RatioLimit/Scale.lean).

## 3. Statements and quantifiers

Let $U=\mathbb Z_3^\times$ be the units and $\Phi_y(z)=yM(y,z)$. With $D_y^{\rm err}=\Phi_y-c_{\ast}R_y$, [`ratio_limit`](analytic/RatioLimit/Unconditional.lean) states

```math
\int_{\mathbb Z_3}|D_y^{\rm err}|\,dm_3\to0,\qquad
\int_U\frac{(D_y^{\rm err})^2}{R_y}\,dm_3\to0
\qquad (y\downarrow0).
```

The second integral uses restricted Haar measure of total mass $2/3$. At a nonunit there is no legal odd edge and $R_y=0$. On a common full-measure set of units the denominator is positive for every $0<y\le1$.

The [`almost_sure` theorem](analytic/RatioLimit/Unconditional.lean) gives one density $\rho$ and a set of full Haar measure on which $\Phi_y\to c_{\ast}\rho$ and $R_y\to\rho$ along **all** real $y\downarrow0$. Almost every unit satisfies $\rho>0$ and hence $\Phi_y/R_y\to c_{\ast}$ and $M(y,z)\sim c_{\ast}\rho(z)/y$. The maximal theorems place the supremum over $0<y\le\delta$ inside the integral. The countable set of positive integers is Haar-null. This does not settle the conjecture at any specified integer.

## 4. Proof in six steps

1. **Mean.** The odd child exists with Haar probability $1/3$. Given legality, its label is Haar. The even label is also Haar. For $F(y)=\int\Phi_y\,dm_3$, zero above one, this yields $F(y)=y+F(2y)/2+F(2y/3)/2$ on $(0,1]$. Along a sequence realizing the upper limit, both child values tend to that limit. The irrational log ratio supplies arbitrarily fine multiplicative grids. Monotonicity of $F(y)/y$ and a comparison using the weight $\sqrt y$ extend a lower bound from one interval to all smaller scales. Thus $F$ converges. See [ScalarTree](analytic/RatioLimit/ScalarTree.lean), [NearOne](analytic/RatioLimit/NearOne.lean) and [ScalarLimit](analytic/RatioLimit/ScalarLimit.lean).
2. **Constant.** Integration against $dy/y$ cancels the overlapping scales. The resulting formula is $c_{\ast}=(2-\int_{2/3}^1 F(y)\,dy/y)/\log(4/3)$ and $3\le c_{\ast}\le6$. This proves the scalar limit used from [paper 308](https://rstation.ai/problems/collatz/papers/308). See [ScalarIdentity](analytic/RatioLimit/ScalarIdentity.lean) and [Scalar](analytic/RatioLimit/Scalar.lean). [WalkConstant](analytic/RatioLimit/WalkConstant.lean) separately relates it to finite-word minima. The geometric error bound concerns word length, not convergence in $y$.
3. **Fixed digits.** Write $P_n$ for Haar averaging over a residue class modulo $3^n$. Shorter contributions cancel in $P_n-P_{n-1}$. On each remaining prefix the continuation reduces to the scalar mean at its terminal height, extended by zero for rejected prefixes. For each fixed $n$, the increment of the error tends to zero in $L^1$. See [Projection](analytic/RatioLimit/Projection.lean).
4. **Fine digits.** The positive marked-pair estimate in [Tao, Section 7](https://arxiv.org/abs/1909.03562) is supplied by [Morris's Lean development](https://github.com/gotrevor/tao-collatz). At fixed pair totals, the intermediate height test depends only on the split inside that pair. For a marked pair with two equiprobable splits, keeping just one leaves a contribution of modulus $1/2$. This preserves the bound. Combining it with a count of the possible initial prefixes gives a uniform increment bound $b_k=O((1+k)^{-3})$ from digit $k$ to $k+1$. See [TaoBridge](analytic/RatioLimit/TaoBridge.lean), [PairLimit](analytic/RatioLimit/PairLimit.lean) and [Envelope](analytic/RatioLimit/Envelope.lean).
5. **Integral limits.** Summing the increments gives the first limit. The deterministic comparison $R_y/2\le\Phi_y\le40R_y$ on units bounds the squared error divided by $R_y$ by $(40+c_{\ast})$ times the absolute error. Treating the exit density separately gives the common limit and positivity on units. See [Weighted](analytic/RatioLimit/Weighted.lean), [Common](analytic/RatioLimit/Common.lean) and [Positivity](analytic/RatioLimit/Positivity.lean).
6. **Almost every root.** The stronger sum $\sum_{k\ge0}(k+1)b_k<\infty$ makes projection errors absolutely summable for almost every root along a prescribed sequence $0<y_n\le256^{-n}$. The first digits are controlled by the scalar limit and a geometric tail estimate. Intersect the full-measure sets over countably many grids. Between consecutive grid points $0<u\le v\le1$, use monotonicity of $M$ and the estimate $|R_u-R_v|\le3v(M(u,z)-M(v,z))$. This gives the full real limit. An integrable bound then gives maximal convergence. See [HighAE](analytic/RatioLimit/HighAE.lean), [LowAE](analytic/RatioLimit/LowAE.lean), [Grid](analytic/RatioLimit/Grid.lean) and [Pathwise](analytic/RatioLimit/Pathwise.lean).

## 5. Formal audit

The names `TaoInput` and `WrenMean` denote propositions proved in this distribution. Lemmas ending in `_of_inputs` are intermediate reductions. The public theorems instantiate them with `tao_input` and `wren_mean`. Check the [final statements](analytic/RatioLimit/Unconditional.lean) before interpreting the [axiom report](analytic/verification.txt). A theorem can have an ordinary axiom report even when its statement still has unproved hypotheses.

The [source notes](analytic/NOTICE.md) identify prior work, AI assistance and the port. [Build instructions](analytic/README.md#reproduce-the-checks) and [BibTeX entries](analytic/references.bib) are included.
