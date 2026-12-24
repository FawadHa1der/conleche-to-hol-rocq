# Rank two needs one more question than total collapse

Take one recursor in the [declarative shared world](SHARED.md).
Fix the **public input** to the [penalty expression](SPARSE.md) on
2d + 1 parameters, with d ≥ 1. Each question supplies a valuation
and receives the hidden output level's numerical value there. Use
the same deterministic adaptive model as [before](HIDDEN.md).
In particular the input level is available for free, questions can
have any finite length and the output syntax is unavailable.

[SparseOptimum](SparseOptimum.v) proves the following exact bounds.
They hold together, including when every output has successor
depth exactly one.

| Decision | Minimum worst-case questions | Minimum coordinate ceiling | Output scope |
|---|---:|---:|---|
| Equality of the two selectors at rank two | 2^d + 2 | 2 | Arbitrary successor depth |
| Total collapse | 2^d + 1 | 3 | Successor depth at most one |

Spending more questions cannot lower either height, and increasing
height cannot save a question. Both upper bounds can use the same
fixed valuations regardless of the answers. The proof makes no
regularity assumption on the output. These are results for this
particular input and evaluation access to the output. Neither
decision procedure concerns admitting a collapsing history.

## A two-slot example

For d = 1 the parameters are the signal t and the two polarity
slots p, n. The common first test is the value at (1, 0, 0).
If zero, the selectors cannot even reach rank one. Otherwise the
two questions have different optimal tests.

* **Rank two** asks whether the output exceeds one at any of
  (1, 1, 1), (2, 1, 0), (2, 0, 1).
* **Total collapse** asks whether the output exceeds two at either
  (3, 1, 0) or (3, 0, 1).

The all-ones valuation can cross cut one even when the input bounds
the signal. For example the maximum of the baseline and
`imax(1 + p, n)` reaches two there. It can never outrun the input by
more than one. [SparseConflict.bounded](SparseConflict.v) shows
that this example does not collapse.

## Why these lists suffice

Write u for the penalty input, v for the output, and c for the
signal coordinate. The input dominates every slot. It also dominates
c as soon as two slots in a pair are positive. At input zero,
every slot vanishes. Clipping the signal at one preserves a positive
answer. This proves [the common first test](SparseCap.v).

For rank two, consider a valuation with u ≤ 1 and v > 1. If c ≤ 1,
the all-ones vector dominates it and still has input at most one.
Otherwise no opposite slots are simultaneously positive. Complete
the enabled slots to a full assignment, choosing one slot per pair.
Clipping at two preserves the crossing, and the completed assignment
with signal two dominates the clipped witness. Conversely each test
with reply above one witnesses the crossing. See
[SparseRank.second and upper_rank](SparseRank.v).

For total collapse, consider a witness with v > u + depth(v).
Some coordinate must exceed u. The only possibility is the signal.
Send that coordinate to three, positive slots to one and zero slots
to zero. [SharedLevel.pulsed](SharedLevel.v) ensures the reply
exceeds two. Complete the assignment as before. Conversely each
success at three gives unbounded escape, since u ≤ 1 and depth(v) ≤ 1.
It also crosses cut one. Raising the positive coordinates then
covers all higher numerical cuts. [SparseCap.exact_total](SparseCap.v)
proves the resulting equivalence.

## Why every question is needed

The [disjoint alternatives](SPARSE.md) force one question for each
of 2^d assignments on the baseline transcript. The alternative for w
returns a different value only when the valuation decodes uniquely
to w. Such a valuation has **positive input** because d ≥ 1 and
every singleton clause must be enabled.

A second negative variant drops the constant floor exactly on the
zero-input face. At positive input it agrees with the corresponding
positive alternative. At input zero its guarded signal also vanishes.
It therefore fails even rank one.

Counting separate worst cases would be insufficient. The
[last-question proof](SparseLastCost.v) follows the baseline up to
the last previously untested word. The corresponding positive
alternative follows that same path through the final new question.
It thus costs at least 2^d positive-input probes on one transcript.
The negative variant forces a further zero-input question on that
very transcript.

For rank two, include the conflicting assignment as one more
positive alternative. It can differ only when c ≤ u, while every
ordinary word requires c > u. Its negative counterpart again
suppresses the zero-input answer. [SparseConflictFamily](SparseConflictFamily.v)
and [SparseConflictCost](SparseConflictCost.v) prove the extra charge.

## Why heights differ

The original words are invisible at height one. For the stronger
obstruction compare outputs 1 + u and max(1 + u, imax(c, p₀)).
At heights at most two, a positive p₀ already makes 1 + u at least
two. The additional branch changes nothing. At height three it can
pass the signal and force collapse. [SparseUpper.required](SparseUpper.v)
formalizes the collision for arbitrary adaptive strategies.

## Independent finite search

`node indexed/sparse.mjs --check` enumerates every valuation through
height three for d = 1, 2, 3 on the adversary families. It classifies
the outputs by numerical cut and escape tests. It groups questions
by the partition of surviving alternatives and minimizes the worst
remaining cost over all choices. At height two the rank minima were
4, 6, 10 and the collapse task remained impossible. At height three
the collapse minima were 3, 5, 9. These finite games test the
adversaries. The all-output claims come from the Rocq proofs.

## Next question

Keep this public input and raise the output depth to two. The
signal-three escape witness now needs rechecking. Covering cut
one also no longer automatically covers cut two. Test whether the
extra numerical cut needs a new assignment sweep or whether one
high-signal answer per assignment suffices.
