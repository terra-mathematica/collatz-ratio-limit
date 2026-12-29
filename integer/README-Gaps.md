# Fixed integer roots in the published capped model

Terra Mathematica, 29 December 2026. OpenAI’s ChatGPT 6.3 was used extensively to develop, test and write this proof.

## What to inspect first

In `GapConclusion.lean`, the theorem `IntegerRoots.Gap.limits_unconditional` proves that for each fixed positive integer $n$ there is a real number $B$ such that

$$
3^k \, \mathrm{syracuse}(k,n\bmod 3^k) \longrightarrow B,
\qquad R_y(n) \longrightarrow B,
\qquad yM(y,n) \longrightarrow c_{\ast}B .
$$

Here $k$ tends to infinity and $y$ approaches zero through **all positive real values**. The first limit uses the normalized finite-digit probabilities of the ternary Syracuse law. The other two use `RL.R`, `RL.M` and `RL.cStar` from the published formalization. The argument includes the full multiplicity of repeated visits and the entire tail of rejected gaps. It uses no premise about boundedness or escape, and no Haar exceptional set.

The theorem above makes no positivity claim. If $B>0$, division gives $yM(y,n)/R_y(n)\to c_{\ast}$. The unconditional positive result on units is [integer_ratio_limit](IntegerTrace.lean), using the lower bound in [FloorHaar.lean](FloorHaar.lean). The estimate below depends on $n$, so it does not resolve boundedness as the root grows.

## Route through the proof

1. **Exact signed formulas.** Read `exit_balance` and `signed_error` in `GapBalance.lean` and `GapResponse.lean`. Each accepted gap word of total time $t$ and odd count $k$ carries gain $3^k2^{-t}$. The root is included. Each nonempty word starts at an odd positive integer in forward time. The count also includes its admissible even run. The two centered trit weights are $(-1,1,0)$ and $(-1,0,1)$, ordered by residue modulo three.
2. **Trace and localization.** In `GapTrace.lean`, `digit_balance` gives the matching charge identity at each finite digit level. Fixed initial levels converge by dominated convergence. `GapTight.lean` groups charges at equal $(t,k)$ *before* taking absolute values. `GapOrbit.lean` and `GapLocalization.lean` dispose of all sufficiently late visits from each bounded set of labels. `GapOctaves.lean` reduces the remaining estimate to a summable bound over starting-label octaves.
3. **Joint mixing.** `MixPowers.lean` and `MixHigh.lean` give arbitrary polynomial decay of the highest-trit contrast in a fixed, unnormalized time row. `GapProject.lean` passes to several trits. `GapDelete.lean` inverts the geometric-gap recursion at a cost of at most three per deleted gap, with the same modulus throughout. `GapHistogram.lean` identifies the result with the original offsets and the actual shortcut dynamics.
4. **From residues to intervals.** `GapResidues.lean` and `GapPeriod.lean` prove the input parametrization and the complete-period estimate. The affine image can move by at most one output period. Summing that shift telescopes. `GapIntervals.lean` bounds all boundary losses by $5\cdot2^r3^d$. `GapProgression.lean` fixes a parity prefix and extends its centered mark by zero. The resulting unconditional estimates are `Mix.interval_power` and `Mix.prefix_power` in `GapPower.lean`.
5. **Applying the estimate to actual visits.** `GapRare.lean` bounds early hits and large intermediate gains. `GapCap.lean` proves that the original cap equals the forward test $yG_j(x)\le G_t(x)$ for every date $j\le t$, where $G_j(x)=3^{p_j(x)}2^{-j}$. `GapTransport.lean` shows that among the remaining starts, the signed sum over all visits is determined by the retained prefix, the erased block’s odd count and its endpoint. `GapTest.lean` extends this to a bounded test on the full octave.
6. **Summing the loss.** For $2^a\le x<2^{a+1}$, `GapChoice.lean` chooses $r=\lfloor a/2\rfloor$ and $s=64\lfloor\log_2 r\rfloor$. The required modulus satisfies $3^{s+1}\le r^{130}$ at large scales. `Mix.octave_square` in `GapConclusion.lean` bounds the sum of both absolute grouped charges by $C_n/(a+1)^2$, uniformly in $0<y\le1$ for every sufficiently large $a$. This suffices for all three limits.

The shortcut uses $T(x)=(3x+1)/2$ on odd inputs and $T(x)=x/2$ on even inputs. One useful check is the elementary bound for all visits. Give an odd input discount $d(x)=3x/(3x+1)$ and an even input discount one. Write $D_t(x)$ for the product of the preceding discounts. The potential $m_n(x)=3n+\mathbf{1}_{x\ge n}$ satisfies

$$
\mathbf{1}_{x=n}+d(x)m_n(Tx)\le m_n(x),
\qquad
\sum_{t\ge0}D_t(x)\mathbf{1}_{T^t x=n}\le 3n+1 .
$$

The names are `potential_step` and `visit_total`. At any admitted visit the gain equals $nD_t(x)/x$. This gives the bound $n(3n+1)/x$ for any signed sum at one positive label with coefficients bounded by one. It covers cycles without using a period or a first-return coefficient.

## Verification

See [the main instructions](README.md) to check these statements and the final corollaries together, including the three proof replays.
