# Audit of the integer-root and boundedness statements

Terra Mathematica • 29 December 2026

**Finding.** The fixed-integer limits use the observables of release v1.0.0. The boundedness criteria quantify over all positive starts for the ordinary Collatz map. The definitions and quantifiers were inspected separately from proof replay. This internal audit used OpenAI's ChatGPT 6.3 extensively. It does not constitute external peer review.

## Which objects occur in the limits?

- In [IntegerTrace.lean](IntegerTrace.lean), `integer_limits` uses the ordinary natural number cast into the 3-adics in `RL.M` and `RL.R`, as defined in [Analytic.lean](../analytic/RatioLimit/Analytic.lean). Neither observable has been redefined at integer arguments.
- The limit constant is [RL.cStar](../analytic/RatioLimit/Scalar.lean). Its definition uses a fixed interval integral. The theorem `RL.mean_limit` identifies it with the Haar mean limit of the actual scaled count, and `RL.cStar_bounds` places it between 3 and 6. No decimal approximation enters the integer theorem.
- In [GapTrace.lean](GapTrace.lean), `digit z k` is precisely $3^k$ times the probability in [Fixed.lean](../analytic/RatioLimit/Fixed.lean) at the residue of $z$ modulo $3^k$. Its value at depth zero is one. The independent random gaps have positive integer values with single-gap probability $2^{-a}$. The first exponent of three is zero and the first denominator includes the first gap.
- The definition `trace n` uses a filter limit. Its existence is provided separately by `Gap.limits_unconditional` in [GapConclusion.lean](GapConclusion.lean). The finite total variation of the digit sequence is the content of `integer_trace_variation`. No freedom to choose the value at an integer of an almost-everywhere density is needed.

## Boundary and convergence checks

[PositiveGapAudit.lean](PositiveGapAudit.lean) gives direct identities over lists of positive integers in chronological order. The three conclusions use `HasSum`, which asserts actual convergence to the stated value. This excludes artifacts of assigning a default value to a nonconvergent infinite sum.

| Statement | Meaning |
|---|---|
| `digit_hasSum` | All chronological words of the prescribed length are tested without stopping. The weight is the full product probability multiplied by the number of residues. |
| `count_hasSum` | At each nonempty prefix the model height must be at most $2/3$. The terminal even run begins at the accepted vertex. The empty word contributes the run at the root. |
| `exit_hasSum` | Only a nonempty legal word with the first failed test at its final gap contributes. Every earlier prefix, including equality, passes. The full exit weight includes the factor of three for the failed gap. |

The storage conversion reverses the order and subtracts one from every gap. The Lean equivalence `encode` proves that this is a bijection. The sum over paths therefore keeps repeated visits. For $n=1$ and $y=1/2$ the two-step inverse path $1,2,1$ is allowed with final height $2/3$. Its return is counted. An algorithm deduplicating labels gives an incorrect count here.

## Scope of the results

[IntegerRoots.comparison](IntegerRoots.lean) proves positivity of both scaled count and first-exit likelihood throughout $0<y\le1$ at every integer coprime to three. Zero denominators cannot determine the ratio result. Positive multiples of three instead have one pure even run and zero exit likelihood. No quotient statement is asserted there.

[FloorHaar.lean](FloorHaar.lean) proves one positive lower bound at every finite level on every 3-adic unit. For a Syracuse density satisfying the cylinder specification of [Common.lean](../analytic/RatioLimit/Common.lean), the conclusion holds almost everywhere on units. The quantifiers allow the exceptional set to depend on the representative. The separately defined integer trace has its own uniform positive lower bound on integer units.

[MixLaw.lean](MixLaw.lean) gives the chronological joint probability at fixed total length. The sum in `rstation_five` keeps each clock probability. It runs over all clock values and all residues, takes the full absolute difference, and uses a uniform independent shift within the fiber modulo the lower power of three. It supplies no estimate obtained by dividing through by the probability of an arbitrarily rare clock value.

Theorem A keeps each integer fixed throughout the limit over all positive real scales approaching zero. No simultaneous speed over growing roots follows. Theorem B changes to height one and sends the integer target to infinity. Its equivalence leaves the sublinear bound open. Neither result rules out nontrivial cycles.

## Independent finite checks

The script [check_positive_gaps.py](forest/check_positive_gaps.py) compares binary inversion with an affine congruence enumeration of chronological words. At each parent it sums the complete geometric tail of failed legal gaps and checks the signed mass identity. It checks 3,136 rational root-height pairs, including returns, equality, terminal multiples of three and the difference between physical and model ceilings. A separate exact computation folds geometric gaps over a period modulo a power of three. All normalized cylinders through depth four agreed with the single-gap recursion and projection to each lower depth. These computations validate conventions on the tested inputs. Only the formal proofs establish the limiting statements.

## Boundedness and the map being quantified over

[OrbitAudit.lean](OrbitAudit.lean) starts directly from the ordinary map $C$, with odd step $3x+1$ and even step $x/2$. The audited assertion is

```math
\forall x\in\mathbb N_{>0}\ \exists b\in\mathbb N\ \forall t\in\mathbb N,\quad C^t(x)\le b.
```

The bound depends on the start. The shortcut map $T$ skips exactly the first even step after each odd departure. Every shortcut visit is an ordinary visit. Every ordinary value is a shortcut value or twice a shortcut value. The formal theorem `same_boundedness` proves both directions. A bounded positive integer orbit is eventually periodic. The equivalence does not prescribe its cycle.

The theorem `ordinary_iff_mass` uses the real ratio $M(1,n)/n$ along natural $n$ tending to infinity. The value of division by zero at a single index $n=0$ is irrelevant. The same applies to `ordinary_iff_exit` for $R_1(n)/n$. The comparison `ceiling_error` in [UniformError.lean](UniformError.lean) is additive on the scale $n$. It does **not** give a relative approximation at every growing root. The trace limit at each fixed integer would by itself be insufficient for this conclusion.

## Counting records exactly

Let $p_x(t)$ count odd departures before step $t$ and put $g_x(t)=3^{p_x(t)}2^{-t}$. A visit at time $t$ counts if $g_x(t)\ge g_x(i)$ for every $0\le i\le t$. At distinct times equality is impossible by unique factorization. The initial visit qualifies. These are records of multiplicative gain, which differs from the actual value because the odd map has an additive term.

- `literal_count` in [OrbitAudit.lean](OrbitAudit.lean) identifies $M(1,n)$ with the number of positive starts $x\le n$ reaching $n$ at such a record. The test uses an explicit sum of parities and cross-multiplied natural powers. Its date is unrestricted. The auxiliary definition [starts](RecordCount.lean) can restrict to $t<n$ by [mem_starts_record](MaximalRecords.lean). This is a proved bound.
- The count by starts applies at height one. It would be wrong to replace path multiplicity by a count of distinct labels at arbitrary heights.
- The predicate `pair` in [UniformSieve.lean](UniformSieve.lean) refers to **two residue classes**, 17 and 26 modulo 27. The predicate `candidate3` in [Shallow.lean](Shallow.lean) imposes in addition a record path at depth exactly $3\lceil\log_2 n\rceil$. A longer path supplies the required suffix. Discarding shorter paths here concerns a criterion for the limit. It does not assert that all other trees are empty.

## Maximal roots and ordered pairs

Write $\mathcal B_n$ for the set of starts. In $(Y,2Y]$ remove $n$ if $n\in\mathcal B_m$ for some $n<m\le 2Y$. The retained roots are `maxRoots Y`. By [MaximalRecords.lean](MaximalRecords.lean), intersecting sets nest and the maximal sets are disjoint. They cover the same starts and exactly the same ordered pairs as the original family. Thus

```math
P_Y=\left|\bigcup_{Y<n\le2Y}(\mathcal B_n\times\mathcal B_n)\right|
=\sum_{n\in\mathrm{maxRoots}(Y)}|\mathcal B_n|^2.
```

This counts the diagonal. The two visit times may differ. There is no requirement that the common record be a first meeting of the original trajectories. Summing the squares over all roots would count some pairs repeatedly. The version `deepRoots` **first** takes maximal roots, **then** applies `candidate3`. For either full or restricted sum the normalized limit zero is equivalent to boundedness.

## The selected tree and the order of quantifiers

In [SingleTree.lean](SingleTree.lean), for each integer $Y\ge1$ the initial visit of $Y+1$ guarantees a nonempty selection. The least eligible positive start is chosen first, then its greatest record endpoint $n_Y$ in the interval. The result is a maximal root. There is no maximization of tree sizes or their ratios. Defaults at $Y=0$ do not enter the criteria.

If boundedness fails, `pick_stabilizes` identifies the selected start eventually with the least positive start having an unbounded orbit. It could be divisible by three. The proof of `all_record_mass` goes to a fixed later odd unit on its trajectory. The suffix to every sufficiently high record is still a record. In particular `escape_selected` gives **one** $c>0$ and **every** sufficiently large integer $Y$ with

```math
n_Y\ \text{a candidate},\qquad M(1,n_Y)>c\,n_Y.
```

In the bounded case the ratio converges to zero along all roots, hence also the selected ones. This dichotomy explains why a lower limit of zero already suffices. The exact integer formulation in `ordinary_iff_one_tree` is

```math
\forall k\ge1\ \forall B\in\mathbb N\ \exists Y\ge B,\qquad
k\,|\mathcal B_{n_Y}|< n_Y .
```

The same quantifiers with $kP_Y<Y^2$ occur in `ordinary_iff_pairs`. Neither assertion follows from a finite scan. The formal parameter ranges over all integer $Y$. Restricting to a fixed unbounded sequence such as powers of two is an immediate mathematical corollary of the dichotomy.

## Checks and boundaries of this audit

[Statements.lean](Statements.lean) prints definitions and theorem types, with [the resulting text](statements.txt) available without Lean. The [compilation record](verification.txt) and [proof replay](replay.txt) cover the extension. Three checkers replay the same export, which includes the dependencies of the [selected targets](targets.txt). This verifies formal derivability. The separate interpretation checks above address what the formulas say.

The [finite checks](forest/README.md) compare independent computations of the union, selected tree and positive-gap formulas. Neither their tables nor informal estimates about rates of decay are hypotheses in the formal proof. No claim is made here of external peer review, priority or a proof of boundedness.

### Recorded result

Lean 4.37.0 compiled 66 modules with warnings treated as errors and printed the declarations in `Statements.lean`. All 291 distinct targets were present, including intermediate and conditional lemmas. The export listed only `propext`, `Classical.choice` and `Quot.sound` as axioms. The Lean kernel accepted it. Both con-leche and con-ron reported 48,882 accepted declarations with `--verified`. These counts include dependencies. The separate v1.0.0 replay covered 65 targets and 47,516 declarations. The two exports overlap.

The extension run used a locally built copy of the unchanged analytic sources and cached dependencies. The base development also passed a fresh build of its project modules and a fresh three-checker replay. The workflow at the repository root repeats the checks with the pinned dependencies. These local runs do not report the outcome of any future GitHub Actions run.
