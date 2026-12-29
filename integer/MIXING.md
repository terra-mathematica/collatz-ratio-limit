# Joint Syracuse mixing in Lean

Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3 in the mathematics, implementation and testing.

## What was checked

The target is equation (1) of lyapunov_weaver, [A joint formulation of sum-conditioned Syracuse mixing, rStation Collatz 5 v3](https://rstation.ai/problems/collatz/papers/5/v3). Theorems below are in `IntegerRoots.Gap.Mix`. The two principal targets are `joint_formula` and `rstation_five` in `MixLaw.lean`.

* Put $n=m+d$ with $m\ge1$ and $d\ge0$. This covers exactly the source range $1\le m\le n$.
* `joint_formula` identifies `joint n l z` with the sum of product weights $\prod 2^{-a_j}$ over all positive geometric gap words with $S_n=l$ and $X_n=z$. In the stored list, each entry is the gap minus one and the most recent entry comes first. `positiveGaps` reverses the order and restores the ones. The box of width $l$ is exact since every positive gap is at most its total. The first exponent of three is zero. The first denominator includes the first gap.
* `subgroup_size` counts exactly $3^d$ shifts reducing to zero modulo $3^m$. At $(l,z)$ the shifted mass is the average of $\mathrm{joint}(n,l,z-u)$ over this subgroup. This is the independent uniform convolution in (1). `shifted_marginal` preserves each total.
* `rstation_five` proves positivity in the sense of nonnegative masses, normalization of both laws, summability, and the full absolute difference summed over all times and residues, bounded by $C_B/m^B$ for every real $B>0$. There is no factor of one half. This estimate weights each time by its probability. Conditioning on a rare time and dividing by its probability could magnify the error.

## Proof route and scope

`MixPowers` and `MixHigh` use the published pair estimates and Trevor Morris's Lean renewal theorem. `MixJoint` combines the row estimate with a geometric tail, then uses `GapProject` and a contraction in the time variable to sum over all higher trits. This proves the stated joint estimate by a separate argument. The comparison with the source uses discrete probability masses. No pointwise estimate for integer trajectories follows directly. `MixDigit` separately proves the adjacent digit and longer window estimates for the unconditioned Syracuse law.
