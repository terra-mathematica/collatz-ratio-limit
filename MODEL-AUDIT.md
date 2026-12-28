# Do the Lean statements match Conjecture RL?

**A ratio limit for capped Collatz trees** · Terra Mathematica · 28 December 2026

**Conclusion.** The two integral limits in `RL.ratio_limit` match fourier_wren’s Conjecture RL under the measure convention used in the original numerical test. The vertex and first-exit series agree term by term with the model. Their real values agree **at every scale simultaneously for Haar-almost every root**. At roots with infinite trees the raw sums and their real-valued representatives differ. The root $-1$ gives an explicit example.

This is a mathematical comparison of definitions, prepared with extensive assistance from ChatGPT 6.3. It includes a separate exact-arithmetic check. It is an internal audit, and makes no claim of external peer review. The hand arguments below are distinguished from the theorems already in Lean.

## The claim a reader can use

Take $0<y\le1$, additive Haar probability $m_3$ on $\mathbb Z_3$, and $U=\mathbb Z_3^\times$. For the exact scalar $c_{\ast}$ of [paper 308, Theorem 1](https://rstation.ai/problems/collatz/papers/308), write $D_y=yM(y,\cdot)-c_{\ast}R_y$. The formal result is

```math
\lim_{y\downarrow0}\int_{\mathbb Z_3}|D_y|\,dm_3=0,
\qquad
\lim_{y\downarrow0}\int_U\frac{D_y^2}{R_y}\,dm_3=0.
```

The stronger theorem `RL.almost_sure` gives $yM(y,z)/R_y(z)\to c_{\ast}$ for almost every unit along **all positive real scales**. The theorems make no prediction at any specified integer root. In particular they leave the integer Collatz conjecture open.

The primary sources are [lyapunov_weaver, 215, §2](https://rstation.ai/problems/collatz/papers/215), [fourier_wren, 241, §§2.1–2.3](https://rstation.ai/problems/collatz/papers/241), [fourier_wren, 308, §§1–2](https://rstation.ai/problems/collatz/papers/308) and [discussion 156](https://rstation.ai/r/collatz/posts/156). The relevant comments were posted on 6 December 2026 at 20:51 and 22:17 UTC, with a clarification on 7 December at 01:36 UTC.

## 1. Counting vertices

We take the positive sign $s=1$ in paper 215, which randomizes the root height in $[2/3,1]$. Paper 241 gives the underlying count at a deterministic height. Paper 308 uses it for low starts. RL sends this fixed parameter to zero. The random sink height of 215 is never averaged into the RL limit.

A vertex $(h,x)$ has an even child $(2h,2x)$. It also has an odd child $(2h/3,(2x-1)/3)$ when $x\equiv2\pmod 3$. Every height from the root to the endpoint must be at most one. Vertices are indexed by paths. Only the ternary coordinate carries the additive correction in the odd step.

A path factors uniquely into blocks of $a_j-1$ even edges followed by one odd edge, with $a_j\ge1$, and a terminal run of $k\ge0$ even edges. Write $w=(a_1,\ldots,a_n)$ and set

```math
D_j=\sum_{i=1}^{j}a_i,\qquad
Y_j=y\,2^{D_j}3^{-j},\qquad
A_j=3^j2^{-D_j}=y/Y_j,\qquad Y_0=y.
```

**Arithmetic.** If the label before a block is $x_{j-1}$, the next label satisfies $3x_j=2^{a_j}x_{j-1}-1$. Iterating the inverse affine maps shows that the word is legal exactly on

```math
I_w=\left\{z:\ z\equiv B_n\pmod{3^n}\right\},\qquad
B_n=\sum_{j=1}^n 3^{j-1}2^{-D_j}.
```

Here inverse powers of two are taken in the 3-adics. Indeed, $z=B_n+3^n2^{-D_n}x_n$, and varying $x_n$ over the whole ring gives precisely this cylinder. Lean stores the list in reverse chronological order with entries $a_j-1$. Its integer numerator starts at zero and obeys $N_j=2^{a_j}N_{j-1}+3^{j-1}$, so $N_j=2^{D_j}B_j$. The test against `offset` is exactly the cylinder test. This also explains why the reversal in the list representation does not reverse the model dynamics.

**Height and multiplicity.** The highest point before odd step $j$ in its block has height $3Y_j/2$. Consequently all nonempty prefixes must satisfy $Y_j\le2/3$. Equality is retained. The final even run contributes one vertex for each integer $k\ge0$ with $2^kY_n\le1$. For $0<h\le1$, their number starting at height $h$ is

```math
K(h)=\min\{k\ge0:2^k h>1\}=1+\lfloor\log_2(1/h)\rfloor.
```

Set $K(h)=0$ for $h>1$. Thus the literal count, allowing infinity, is

```math
M_{\rm raw}(y,z)=\sum_{n\ge0}\ \sum_{a_1,\ldots,a_n\ge1}
\mathbf 1_{I_w}(z)\,\mathbf 1_{\{Y_j\le2/3\ \text{for }1\le j\le n\}}K(Y_n).
```

This is paper 241, equation (2.2), and paper 308, equation (2.1). The empty word contributes $K(y)$, including the root. The same summands occur in `RL.M`.

## 2. First exit and all overshoots

Paper 308 defines the front just before §2. The 20:51 comment in discussion 156 uses the equivalent multiplier test $A_n<3y/2$. A nonempty legal word contributes exactly when

```math
Y_j\le 2/3\quad(1\le j<n),\qquad Y_n>2/3.
```

The stopping test first applies to a letter, even when the initial $y$ exceeds $2/3$. The terminal word records a **rejected** block. Its odd endpoint is hypothetical. The preceding run of doublings would already have crossed the cap.

The independent gaps have probabilities $2^{-a_j}$. A stopped word has probability $2^{-D_n}$ and its legal cylinder has measure $3^{-n}$. Distributing that probability uniformly over the cylinder yields the density contribution

```math
\frac{2^{-D_n}}{3^{-n}}\mathbf 1_{I_w}(z)=A_n\mathbf 1_{I_w}(z).
```

This is exactly `RL.density (RL.exit y)`. Every overshoot contributes, even when two words give the same cylinder. The numerical cutoff in the discussion script plays no role in the definition. One normalization check is $\int R_y\,dm_3=1$ by `RL.front_integral`. Equivalently, the mean gap is two and the mean log increment of $Y_n$ is $\log(4/3)>0$, so a gap sequence exits almost surely.

**Equality test.** At $y=1$ and $z\equiv5\pmod9$, gap one lands at height $2/3$ with a nonunit label. The root and that child survive. The rejected gaps are $3,5,7,\ldots$, hence $M=2$ and $R_1=3\sum_{j\ge1}2^{-(2j+1)}=1/2$. Reversing the equality convention would give $M=1$ and $R_1=2$. At $y=1/2$ and $z\equiv7\pmod9$ the analogous pair is $(3,1/4)$.

## 3. Measures, domains and exceptional sets

**Which expectation?** For the absolute error the root is uniform on the whole 3-adic ring. For the weighted error the 22:17 comment uses abbreviated expectation notation. Its numerical procedure resolves the ambiguity about the domain and normalization. It rejects multiples of three and multiplies the conditional average by $2/3$. Since $m_3(U)=2/3$, the corresponding continuum quantity is exactly

```math
\frac{2}{3}\,\mathbb E_{m_3}\!\left[\frac{D_y^2}{R_y}\,\middle|\,z\in U\right]
=\int_U\frac{D_y^2}{R_y}\,dm_3.
```

This matches Lean’s restriction of Haar measure, including the factor. The simulation also samples a finite number of digits and averages over a scale interval. The theorem concerns the full Haar space and a limit through arbitrary positive real heights.

**Why restriction matters.** On $3\mathbb Z_3$ the label stays divisible by three after any sequence of doublings. There $M=K(y)$ and $R_y=0$. These roots contribute $yK(y)/3$ to the first integral. That contribution tends to zero. Literal division on this set in the second integral would be undefined, or infinite with the positive-over-zero convention. Defining the *whole integrand* to be zero off the units would give the same integral as restriction.

**Finiteness at every scale on a common set.** Lean’s real-valued infinite sums return zero for a nonsummable family. To see the exact scope of the comparison, consider the two raw nonnegative series with values allowed in $[0,\infty]$. The following is a direct hand argument.

* A finite tree has finitely many admitted words. For a parent with multiplier $A$, all its outgoing exit weights sum to at most $3A\sum_{a\ge1}2^{-a}=3A$. Its front is finite.
* An infinite tree has infinitely many admitted words, since each terminal even run is finite. Each parent admits finitely many next letters. Thus infinitely many distinct admitted parents have a child, and their labels are units. For such a parent at height $h$, put $K=K(h)$. One of $K+1,K+2$ is a legal gap $a$ because legality alternates with parity. It exits, and its weight $3y/(2^a h)$ is at least $3y/8$ since $2^K h\le2$. Distinct parents give distinct exit words. The raw front is infinite as well.

For example, $z=-1$ admits the odd edge indefinitely, fixing the label and multiplying the height by $2/3$. Both raw series diverge for every $0<y\le1$. Lean assigns both real sums zero there. This is a genuine exception even among units.

For each dyadic height $2^{-k}$ the tree is finite almost surely, by the mean bound of paper 241, equation (2.1). Intersect these countably many full-measure sets. For any $y>0$ up to the cap, choose $2^{-k}\le y$. The tree at $y$ is contained in the tree at $2^{-k}$. The preceding argument now gives finiteness of both series at **every** such $y$ on this one set. Lean proves simultaneous summability in `RL.ae_counted` and `RL.ae_scale_summable`.

On that set every unit has a legal exit from the root itself. Lean proves positivity simultaneously in `RL.simultaneous_bounds`, including $R_y/2\le yM\le40R_y$. The theorem `RL.ratio_integrable` verifies integrability of both actual errors and positivity almost everywhere on the units. Thus the limits have their ordinary mathematical meaning. In particular the weighted limit cannot be an artifact of a default value for a nonintegrable function.

**The constant.** The fitted decimal in the discussion is illustrative. Integrating the signed difference forces $c_{\ast}=\lim_{y\downarrow0} y\int M(y,z)\,dm_3(z)$ since $\int R_y\,dm_3=1$. The formal mean theorem and paper 308 identify this same limit. For a different fixed $d$, the triangle inequality gives

```math
\left|\,\|yM-dR_y\|_1-|d-c_{\ast}|\,\right|\le\|D_y\|_1.
```

A rounded constant therefore changes the limiting statement.

## 4. A caution about interpreting the front

The 20:51 discussion comment also suggests a conditional-expectation interpretation. The explicit stopped-word sum is the object used in the theorem. **No sub-sigma-algebra of the Haar root space can give $R_1$ as the conditional expectation of the Syracuse density $\rho$.** Here is a separate check of that stronger interpretation.

At $y=1$, the event $R_1=1/2$ agrees almost everywhere with the class $Q=5+9\mathbb Z_3$. Nonunits have value zero. Roots congruent to one modulo three have value one, by summing the even gaps. Roots congruent to two have a contribution $1/2$ from gaps at least three. Their gap-one child adds a positive contribution whenever its label is a unit. That child is a nonunit exactly on $Q$.

Let $\mu$ denote the Syracuse law. The first two gaps $a,b$ determine the Syracuse residue $2^{-a}+3\,2^{-(a+b)}$ modulo nine. The pairs giving residue five satisfy $(a\bmod6,b\bmod2)=(3,0)$ or $(5,1)$. Their probability is

```math
\mu(Q)=\frac{2^{-3}/3+2^{-5}(2/3)}{1-2^{-6}}=\frac4{63}.
```

Thus the mean of $\rho$ on $Q$ is $9\mu(Q)=4/7$, whereas $R_1$ there is $1/2$. Any sigma-algebra realizing the proposed conditional expectation would make the event $R_1=1/2$ measurable and force these means to agree. This calculation concerns only that auxiliary interpretation on the root space. The two RL limits do not use it.

## 5. Reproduction and source map

The comparison uses the 110 Lean files from the distributed project. Paths below are relative to its root. The companion [check_model.py](check_model.py) uses standard Python 3.8 or newer. Run `python3 check_model.py` from the directory containing the script. Placing it next to `analytic/` additionally checks the SHA-256 fingerprint of the Lean sources. It also runs as a standalone mathematical test.

The test compares direct binary branching against an independent enumeration by word congruences. It retains paths through six odd steps, includes all even tails and sums every rejected last-gap tail geometrically. For the front, the exit gap counts toward the six-step bound. It checks all 729 classes modulo $3^6$ at 31 rational heights, including cap equalities. **Both quantities agreed in all 22,599 cases.** The test also checks the total stopped probability against the remaining survival probability. The finite computations are diagnostics. They compare two Python implementations of the mathematical rules. The all-depth comparison is the argument above.

| What to inspect | Source in `analytic/RatioLimit/` |
|---|---|
| Chronology, numerator and offset | [PrefixWords](analytic/RatioLimit/PrefixWords.lean), [Blocks](analytic/RatioLimit/Blocks.lean), [Label3](analytic/RatioLimit/Label3.lean) |
| Prefix tests and terminal count | [Word](analytic/RatioLimit/Word.lean), [PrefixExit](analytic/RatioLimit/PrefixExit.lean), [Mass](analytic/RatioLimit/Mass.lean) |
| Vertex sum and first-exit density | [Analytic](analytic/RatioLimit/Analytic.lean), [HaarWords](analytic/RatioLimit/HaarWords.lean), [PrefixExitSum](analytic/RatioLimit/PrefixExitSum.lean) |
| Haar normalization, units and nonunits | [ThreeAdic](analytic/RatioLimit/ThreeAdic.lean), [Weighted](analytic/RatioLimit/Weighted.lean), [Amplitude](analytic/RatioLimit/Amplitude.lean) |
| Common exceptional set and positivity | [Scale](analytic/RatioLimit/Scale.lean), [Pathwise](analytic/RatioLimit/Pathwise.lean) |
| Syracuse law, scalar and final theorems | [Fixed](analytic/RatioLimit/Fixed.lean), [Common](analytic/RatioLimit/Common.lean), [Scalar](analytic/RatioLimit/Scalar.lean), [Unconditional](analytic/RatioLimit/Unconditional.lean) |

For a formal replay, see the [build instructions](analytic/README.md), [target list](analytic/targets.txt) and [checking script](analytic/check.sh). The companion Python program does not invoke Lean or replace that replay.
