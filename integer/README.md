# Integer roots and a criterion for boundedness of Collatz orbits

Terra Mathematica • 29 December 2026 • v1.1.0

Start with [the proof guide](guide/Collatz-Integer-Trace.pdf). The 66 Lean modules extend the [public v1.0.0 release](https://github.com/terra-mathematica/collatz-ratio-limit/releases/tag/v1.0.0) without changing its definitions. See the [statement audit](AUDIT.md) and [Lean’s output](statements.txt). Terra Mathematica made extensive use of OpenAI's ChatGPT 6.3 in deriving the arguments, writing and debugging Lean, checking computations and preparing the exposition.

## Two different limits

For **each fixed positive integer** $n$ prime to three, $y M(y,n)/R_y(n)$ tends to $c_{\ast}$ through all positive real scales as $y$ decreases to zero. This includes $n=1$. The proof constructs a trace at the particular integer via finite cylinder densities. It does not evaluate an arbitrary representative of a Haar density on a null set. Positive multiples of three have zero exit density and are excluded from division.

For **growing roots at height one**, boundedness of every positive orbit is equivalent to $M(1,n)=o(n)$. This decay remains open. The proved comparison $M(1,n)-c_{\ast} R_1(n)=o(n)$ allows the same question to be posed for $R_1$. Boundedness permits additional cycles.

## Where to look

| File | Main statements or purpose |
|---|---|
| [IntegerTrace.lean](IntegerTrace.lean) | In `IntegerRoots`, read `integer_limits`, `integer_trace_variation`, `integer_trace_floor`, `integer_nonunit`, `integer_ratio_limit`, `integer_equivalent`, `integer_changing_scale` and `ratio_at_one`. |
| [GapConclusion.lean](GapConclusion.lean) | The unconditional estimate on charges grouped at each time and odd count. See [the proof route](README-Gaps.md). |
| [MixLaw.lean](MixLaw.lean) | The finite law and the joint smoothing bound. [Conventions and credit](MIXING.md) concern equation (1) of rStation 5 v3. |
| [FloorHaar.lean](FloorHaar.lean) | Uniform lower bound for all finite digit densities at units and the corresponding almost-everywhere bound. |
| [UniformRecords.lean](UniformRecords.lean), [UniformError.lean](UniformError.lean) | In `IntegerRoots.Gap.Uniform`, read `bounded_iff` and `ceiling_error`. See [the two implications](README-Uniform.md). |
| [RecordCount.lean](RecordCount.lean), [RestrictedBound.lean](RestrictedBound.lean) | Counting distinct integer starts and restricting to residues 17 and 26 modulo 27. |
| [UniformSparse.lean](UniformSparse.lean), [Shallow.lean](Shallow.lean) | Scarcity, finite weights, short records and the cutoff at three times the ceiling of the binary logarithm. |
| [OctaveLimit.lean](OctaveLimit.lean) | `escaped_interval` and `bounded_iff_integer_octaves`. The second is an integer-only test on arbitrarily large intervals. |
| [PositiveGapAudit.lean](PositiveGapAudit.lean) | Three convergent sums over chronological lists of positive integers for cylinder density, count and full first exit. |
| [MaximalRecords.lean](MaximalRecords.lean) | Maximal roots cover the forest disjointly. A pair of starts with a common record endpoint is counted once. |
| [SingleTree.lean](SingleTree.lean) | Choose the least eligible start, then its greatest record endpoint. Read `pick_spec`, `escape_selected`, `bounded_iff_pick` and `bounded_iff_pick_integer`. |
| [OrbitAudit.lean](OrbitAudit.lean) | `literal_count` and the equivalences `ordinary_iff_mass`, `ordinary_iff_exit`, `ordinary_iff_one_tree` and `ordinary_iff_pairs` for the unaccelerated map. |

## Reproduce the formal check on Linux

Run these commands from the **repository root**. Use Bash, Git, Python 3, coreutils and Lean 4.37.0 including its proof export and replay tools. The [analytic project](../analytic/README.md) specifies the Lean toolchain and pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Check the original files before regenerating any tables or PDFs.

~~~bash
(
  set -euo pipefail
  sha256sum --quiet -c SHA256SUMS
  (cd analytic && sha256sum --quiet -c SHA256SUMS)
  (cd integer && sha256sum --quiet -c SHA256SUMS)
  echo 'All three manifests match'
)
~~~

On a fresh checkout, download the prerequisites and run the original checks.

~~~bash
(
  set -euo pipefail
  cd analytic
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  lake update
  mapfile -t modules < mathlib-modules.txt
  lake exe cache get "${modules[@]}"
  lake build
  lake env bash check.sh
)
~~~

With the analytic project built, run the extension and the separate finite checks. The latter also use a C++17 compiler.

~~~bash
bash integer/check.sh
bash integer/forest/check.sh
~~~

[check.sh](check.sh) builds the original target as needed and runs the extension in a temporary directory with the project's Lake search paths. [verify-lean.sh](verify-lean.sh) compiles the [66 modules](modules.txt) with warnings treated as errors and prints definitions and statements from [Statements.lean](Statements.lean). [replay.sh](replay.sh) exports the selected proofs and their dependencies, [checks the export](validate.py), and runs three proof checkers. Allow disk space for dependencies, temporary files and the export. A successful replay ends with “All three proof checkers exited successfully.”

### Evidence included

Read the [compilation record](verification.txt), [statement output](statements.txt) and [proof replay](replay.txt). The [291 targets](targets.txt) include intermediate and conditional lemmas. They do not represent 291 independent discoveries. Only `propext`, `Classical.choice` and `Quot.sound` were used as axioms in the export. Lean's default kernel, con-leche and con-ron replayed the same proof objects. The two external checkers each reported 48,882 declarations including dependencies. The export hash is a record of this run. Serialization can vary across builds.

The recorded extension run used local cached dependencies with the v1.0.0 analytic sources. The [Actions workflow](../.github/workflows/ratio-limit.yml) fetches the pinned dependencies and runs the two checks in sequence. For interpretation see the [statement audit](AUDIT.md), [model audit](../MODEL-AUDIT.md) and [bibliography](guide/Collatz-Integer-Trace.bib). Prior notices are retained.

## Guide and computations

The [record forests](forest/README.md), [height-one census](census/README.md) and [longer depth tests](deeper/README.md) include source, exact tables, checks and reproduction instructions. These finite computations through the root $2^{30}$ are separate from the Lean proof. The guide already includes its figure. To regenerate the figure optionally run `python3 census/plot.py` with Matplotlib. Recompile the guide with a full TeX Live installation.

~~~bash
(
  set -e
  cd guide
  pdflatex -halt-on-error Collatz-Integer-Trace.tex
  bibtex Collatz-Integer-Trace
  pdflatex -halt-on-error Collatz-Integer-Trace.tex
  pdflatex -halt-on-error Collatz-Integer-Trace.tex
)
~~~

The integer manifest covers the tracked files in this directory except itself. Rebuilding PDFs or replacing result tables may change their bytes. Use fresh output filenames if you wish to keep the original checksums valid.
