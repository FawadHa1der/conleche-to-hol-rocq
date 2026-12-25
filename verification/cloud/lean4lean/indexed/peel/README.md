# Why the last call matters

Two definitions from [Twins](../live/Twins.v) pass public admission,
the same identity check and LeanPort's executable equality test.
Their old forwarding tables agree. Yet replacing the argument with
a raw program can make the first definition follow that program
and the second immediately return a lambda. The distinction was
hidden under metadata in the lambda body.

[Refine.twins](Refine.v) reads through that metadata. The old probe
returned no decision on either input. The new one reports Pass on
the projection and Pause on the eta expansion. Every earlier
conclusive answer is preserved. The probe can still return no
decision, for example on residual syntax outside its grammar.

## The operational result

[Strip](Strip.v) counts and removes only the initial sequence of
EMData nodes immediately inside the outer lambda of a monomorphic
definition. The new environment guides analysis. Evaluation still
uses the original environment. [Lookup](Lookup.v) recovers the
actual first matching declaration and transfers chronological order
from successful admission. No assumption of a second successful
admission after stripping is needed.

[Jump.admitted](Jump.v) equates a binary planner plus residual
execution with public LeanPort WHNF for **any argument**, fuel,
word of names, parameters and local context after successful batch
admission from empty. It includes the zero-fuel and unsupported-input
tests. The raw result works for both policies at arbitrary round
budgets. [Pending.raw](Pending.v) gives the underlying equation for
any finite stripped path, including an unfinished path.

* With fuel f+1, every nonfinal forwarding step of metadata depth h
  needs f at least h+2 to continue to the next named application.
  Each round restores the depth allowance. The planner accumulates
  the maximum of these requirements.
* For d>0 forwarders and no earlier interruption, require d strictly
  below the round allowance, f at least one and enough depth for the
  preceding steps. Resume with the last beta redex and its metadata
  still pending on the residual expression. For an exposed local
  program the core receives f minus the last metadata depth. With
  no forwarders the original expression runs unchanged.
* A native callback can trigger on a bare constant before the
  callback's own body is entered. Charge only the steps strictly
  before it. A trailing application can mask a callback. A stopped
  residual runs its own tests.

[Path](Path.v) and [Signals](Signals.v) tabulate lengths and the first
interruption in binary. Only an affordable path length is converted
back to a unary natural for resumption. This avoids building the
expanded forwarding trace. Residual evaluation still costs work.

[Tests.insufficient](Tests.v) checks two closed words at the same
table and payload. Each has two calls, an empty residual, a maximum
charge of five and total metadata depth four. Depths 1 then 3
succeed at fuel five. Depths 3 then 1 need six. Appending a neutral
named application makes both need six. Consequently no predicate of
those four summary fields decides success even on this checked class
at fuel five.

[PathCases](PathCases.v) checks a 70-row batch and two queries at
fuel 14. One path has 2^65+1 expansions and its first potential
callback is at zero-based index 2^65 with preceding charge six.
Neither public round limit reaches it. The short path reaches its
callback at fuel four even though the callback body has depth nine.
A duplicate-name example deliberately fails admission. In development
an indiscriminate proof split tried to reduce the enormous trace.
That attempt was stopped. The final witness transports the binary
plan's equalities without materializing the trace.

## What can be concluded about computation?

[Expose](Expose.v), [Residual](Residual.v) and [Outcomes](Outcomes.v)
give exact results for supported local programs and conclusive
observations. Existence of a successful public evaluation reflects
weak-head halting, always holds or always fails. For actual closed
programs with **any erasure-preserving arrow-tree labelling**,
[Diagonal.public](Diagonal.v) makes reflection equivalent to passing
the identity and failing on Ω. This statement requires a conclusive
probe. It does not give an algorithm for testing arbitrary programs.

The diagonal contract uses caller-supplied Scott codes. For every
closed program t and two closed branches, a candidate closed lambda
term must select the successful behavior of the first branch if
t applied to its own code succeeds, and of the second otherwise.
Everything is observed through the same site. At reflecting sites
Scott's diagonal argument rules out every candidate. At a constant
site every candidate trivially satisfies this weak contract because
the branches are observationally indistinguishable. The two checked
definitions lie on opposite sides of this theorem. The substitutions
are raw. No typing of Ω or of all substitutions is inferred.

[Stable.checked](Stable.v) proves exact public outcomes at every fuel
under a subsequently accepted batch when the original site was checked
and the probe was conclusive. The replacement may be any local program
of the indicated form. The method version uses conclusiveness at the
relevant policy budget.

## Typed identity probes and arity

[Hidden](Hidden.v) wraps each graph definition body in a single tag.
The old forwarding reader sees arity zero even when two installed
rows can expose an arbitrary positive number of expansions. This
invalidates a bound based solely on the old arity for the new paths.

[Admission](Admission.v) proves the executable batch and query
thresholds. The original declarative reader rejects every nonempty
tagged graph. [Cert](Cert.v) defines a reader through stripping,
preserves certificates for previously supported chunks and recovers
names, signatures, absence of shadowing and semantic soundness. The
definition equations are those of the stripped table. This is an
explicit translation, with no general claim of definitional equality
between arbitrary original and stripped declarations.

[Family](Family.v) pairs the actual checks with the translated
semantic identity trace and exact evaluator formula for every tree.
The graph, register and expansion trace are independent of the tree.
The execution fuel thresholds are 1, 3 and 4 for zero, one and at
least two expansions respectively, subject to the strict round cap.
Positive target counts share one graph exactly when they fit the
earlier bounded-arity circuit model. Arity now measures the largest
word after stripping. The visible arity can remain zero.

For 99,999, 100,000, 999,999 and 1,000,000 as singleton targets,
[Free](Free.v), [Width](Width.v), [Six](Six.v) and [Prices](Prices.v)
give the following sharp trade-offs.

| Constraint | Minimum |
|---|---:|
| Free arity | 5 rows |
| 5 rows | arity 99,998 |
| 6 rows | arity 329 |
| Arity 2 | 26 rows |

With five rows the unit and four targets use all registers. A sixth
row can build 330, then 303 copies of 330 plus eight units and the
gate increment give 99,999. At arity 328 the factor and remainder
constraints leave a gap around 99,998. A separate two-row result
gives minimum arity 99,999 for a typed singleton policy disagreement.
For a budget on the sum of references see [Slots](../slots/README.md)
and the [joint optimum](../forty/README.md).

## Independent experiment

Run `node peel/experiments.mjs` from the indexed directory. Node
v24.22.3 matched 3,084,480 comparisons across 765 three-row graphs,
21 queries, two payload shapes, 16 round counts and six depth values.
The explicit stack machine and the compositional predictor compare
outcomes up to release, including the remaining core depth. Separate
tests cover interruption, masking and a binary doubling example.
This finite model omits public typing and full core execution.
See [REPLAY](../REPLAY.md) for the separate Rocq evidence.
