# Boundedness and individual capped trees

Terra Mathematica, 29 December 2026. OpenAI’s ChatGPT 6.3 was used extensively to develop, test and write this proof.

## The equivalence

Open `UniformRecords.lean` and inspect `IntegerRoots.Gap.Uniform.bounded_iff`. For the shortcut map $T(x)=x/2$ at even inputs and $T(x)=(3x+1)/2$ at odd inputs, Lean proves

$$
\left(\forall x\ge1\ \exists B\ \forall t\ge0,\ T^t(x)\le B\right)
\quad\Longleftrightarrow\quad
\lim_{n\to\infty}\frac{M(1,n)}{n}=0 .
$$

The formal result is an equivalence. **Both sides remain open.** Boundedness permits additional cycles. It agrees with boundedness for the ordinary Collatz map because each skipped site is twice the following shortcut value. The theorem uses `RL.M` at the ordinary integer embedded in the 3-adics.

## Why a large tree has a bounded visitor

For every $\varepsilon>0$ there is an $H$ such that if $n\ge1$ and $M(1,n)\ge\varepsilon n$, then some $1\le x\le H$ reaches $n$ by an admitted path. The endpoint $n$ and the path length are unrestricted. Inspect `bounded_visitor` in `UniformRoot.lean`. The bound on $H$ is existential.

A return of positive length to the same label has gain less than one. At height one a return cannot fit. Consequently every represented source label occurs only once, and any signed sum at a fixed source $x$ with coefficients of absolute value at most one has magnitude at most $n/x$. This is the key improvement over the all-visits bound for a fixed target.

The proof of `octave_uniform` now gives a single constant $C$ for **all** roots and all sufficiently large octaves. The absolute grouped trit charges for labels in $[2^a,2^{a+1})$ sum to at most $nC/(a+1)^2$. They are grouped at equal total time and odd count before applying absolute values. The proof also covers any lower initial height with no repeated labels. Summation gives `high_uniform`. If every label were above the cutoff, the signed formulas would give

$$
\max\{|yM(y,n)|,|R_y(n)|\}\le42+102\,V ,
$$

where $V$ is the total grouped variation and $V/n$ can be made arbitrarily small. The root is itself a label, so the constant term also becomes negligible. This proves the visitor assertion. Boundedness of every orbit would then force $M(1,n)/n\to0$, since the finitely many visitors below any fixed cutoff can only reach bounded roots.

## Why an unbounded orbit gives large trees

The converse uses `UniformPacking.lean`, `UniformInsert.lean` and `UniformRecords.lean`, together with the separate positive integer trace in `IntegerTrace.lean`.

1. Choose an escaping positive odd start $x$ coprime to three. Every escaping orbit is injective, as a repetition would make its tail periodic.
2. Write $G_t(v)=3^{p_t(v)}2^{-t}$, with $p_t$ counting odd departures, and put $q=99/100$. For an orbit label $v\in[2^a,2^{a+1})$, the exact affine formula gives $T^a v<3\cdot2^a G_a(v)$. If $G_a(v)<q^{2a}$ the distinct outputs force at most $4\cdot2^a q^a$ such labels. The remaining labels each have $\sqrt{G_a(v)}\ge q^a$. Over the entire octave, the exact fair-bit moment of $\sqrt{G_a}$ sums to at most $2^a q^{2a}$. Thus at most $5\cdot2^a q^a$ labels of the orbit lie in that octave.
3. Summing reciprocal labels gives $\sum_{j<N}1/T^j x\le500$ for every $N$. The product $D_t(x)$ of discounts $3v/(3v+1)$ on odd departures is therefore at least $\exp(-500/3)$. Since $xG_t(x)=T^t(x)D_t(x)$, the gains have arbitrarily large records.
4. At any positive gain record, $n=T^t x$ admits the entire capped subtree rooted at $x$ with initial height $1/G_t(x)$. The proof uses concatenation of the released gap words. The positive integer trace implies $yM(y,x)$ is bounded below for sufficiently small $y$. Consequently $M(1,n)/n$ is bounded below by a fixed positive number along arbitrarily large record roots. See `frequent_positive`.

The packing constants are deliberately loose. No external packing inequality or hypothesis about first returns is needed.

## Verification

See [the main instructions](README.md) to check these statements and the final corollaries together, including the three proof replays.
