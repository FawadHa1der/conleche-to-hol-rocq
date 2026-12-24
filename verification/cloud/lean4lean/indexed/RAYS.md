# One sample per positive coordinate

[RaySpectrum](RaySpectrum.v) computes the bounded selector spectrum and
total collapse of any valid finite [shared block](SHARED.md) from a
single table of intervals. The table works at **every** cut. The same
sampling scheme decides equivalence of arbitrary scoped LeanPort
level expressions. [RayMinimum.exact](RayMinimum.v) gives the
minimum number of fixed samples for equivalence at every arity and
successor depth. The bound concerns equivalence. Optimality of the
cut table is a separate question.

## The sample set

Let U be the number of universe parameters and d an upper bound on
successor depth. The syntax includes zero, parameters, successor,
max and imax. For each of the 2^U bit vectors p, take each point
obtained by changing **one** of its ones to H = d+2. Call these the
raised points. For the cut table and for equivalence from depth two
onward, include all bit vectors themselves. The following counts
use depth two.

| U | Number of points | Full grid from 0 through 4 at depth two |
|---:|---:|---:|
| 1 | 3 | 5 |
| 2 | 8 | 25 |
| 4 | 48 | 625 |
| 8 | 1,280 | 390,625 |

For two parameters at this depth the points are 00, 01, 10, 11, 0H, H0, H1 and
1H. An all-positive sample alone can miss the case where an imax
guard switches off.

[RayEquivalence.correct](RayEquivalence.v) proves that equality on this
list is equivalent to equality on all valuations.
[RayOptimal.optimal](RayOptimal.v) proves a matching lower bound
for d ≥ 2. Write M = U × 2^(U−1), taking M = 0 at U = 0.
The [minimal decision procedure](RayMinimum.v) works for every d.

| Depth bound | Points for equivalence | Exact minimum | U = 4 |
|---|---|---:|---:|
| 0 | Raised points | M | 32 |
| 1 | Raised points and the all-zero vector | M + 1 | 33 |
| ≥ 2 | Raised points and all bit vectors | M + 2^U | 48 |

Any list fixed in advance that works for **all** pairs at the given
bounds must have at least this many entries. Competing lists may use
arbitrary natural numbers. This count for uniform testing imposes no
time bound on an algorithm that inspects syntax or chooses inputs
adaptively.

## Why every label needs its own test

[RaySeparate](RaySeparate.v) constructs one pair of depth at most two
for each label. A label consists of a bit vector and an optional marked
positive coordinate. With no mark, take the signal to be 2. With mark
i, take the signal to be parameter i.

Start the left expression at 1. For each unmarked coordinate j, take
its maximum with parameter j if the required bit is one. If the bit is
zero, take its maximum with imax(signal, j). Start another expression
at the signal and gate it through imax with each required unmarked
positive parameter. The right expression is the maximum of the left
and this gated signal.

The expressions differ exactly when the zero pattern is correct, the
signal exceeds one, and it strictly exceeds every unmarked coordinate.
Thus a base label forces the exact bit vector. A marked label forces
the unique largest coordinate and its value exceeds one. Every label
has a witness, and no valuation serves two labels. Deleting one such
witness at a time proves the lower bound. [RayLabels](RayLabels.v)
counts the labels and proves sufficiency for every d.

## Why depth one costs just one more test than depth zero

[RaySmall](RaySmall.v) separates two possibilities when the larger
value comes from a constant. At depth zero that value would have to
be zero, which cannot win strictly. At depth one the only possible
strict win is 1 against 0. The zero pattern alone preserves this
disagreement. There is already a raised sample for every nonempty
support. Only the all-zero vector can be missing. The coordinate case
works at the same raised points as before.

For the lower bound, [RayHalf](RayHalf.v) changes the initial left
value to 0, keeps parameter i as the marked signal and changes the
unmarked signal to 1. Each marked pair then has **no successors**.
The only unmarked pair needed has the all-zero pattern. It uses one
successor. Doubling every entry of a valuation turns the new test
into the old depth-two test with exactly the same disagreement. The
old left side becomes the maximum of 1 and twice the new left side,
and the old gated value becomes twice the new gated value. Strict
inequality between natural numbers survives this adjustment.

[RayMinimum.pad](RayMinimum.v) doubles a competing test list and
appends just the omitted bit vectors. This must cover all depth-two
labels. Subtracting the number appended gives the two smaller lower
bounds, including arity zero.

The height bound is independently sharp for two parameters. At any d
compare y+d with max(imax(x,y), y+d). They agree whenever x ≤ d+1.
Taking x = d+2 and y = 1 separates them.
[TwinDecision.sharp](TwinDecision.v) checks this for arbitrary d.
The earlier [grid proof](TwinSpectrumGrid.v) also works. Its first
attempt used a depth estimate that was too weak when the lowering
amount was zero. In that case the proof now uses the identity map.

## One table for every cut

For a row u → v, take d to be the larger successor depth. For each
pattern p let a and b be the two values at p, and let A and B denote
the values at a point with one raised coordinate.

* Record the interval from a inclusive to b exclusive.
* Extend that interval to infinity if any raised point has B ≥ H
  and A < B. Even an initially empty interval can become a suffix.
* Record escape if any raised point has A < H ≤ B.

The union gives every crossed cut. The last flag is equivalent to
some valuation satisfying u + depth(v) < v. This test can witness
escape even when the raised point itself does not satisfy that gap.

[LevelPeak.winner](LevelPeak.v) shows that every evaluation is attained
by a constant bounded by the depth or by one positive coordinate plus
an offset bounded by the depth. The corresponding lower bound holds
throughout that zero pattern. [LevelAxis.along](LevelAxis.v) therefore
bounds a raised value by the base or exhibits that coordinate's offset.
In [LevelRays.cross](LevelRays.v), when k ≥ a, k ≥ b and the
raised sample has B ≥ H and A < B, set the chosen coordinate to k+1
minus its output offset. This reaches the cut without
making the input too large. For escape an input below H on the raised
point stays bounded along that direction.

[LevelTable](LevelTable.v) stores two numbers and two flags per
pattern. [RaySpectrum.cuts and symbolic](RaySpectrum.v) prove agreement
with the original search on every cut and on escape. Its last two
theorems decide total collapse and the selector test at an arbitrary
scoped level. All numerical cuts must be crossed and some row must
escape for total collapse. The previous [affine search](AffineSearch.v)
can use fewer patterns when given a particular input and cut.
The new construction reuses one table without a cut parameter.

## Independent controls

Run `node indexed/rays.mjs --check`. Its two finite algorithms agreed on
584,779 ordered rows, 51,087,139 grid point evaluations and 17,097,414
per-pattern cut tests. Lowering H by one changed the set of crossed
cuts for 4,525 rows, the escape result for 12,578 and the equivalence
result for 4,952. The two-parameter witness worked at all 65 tested
depths.

Run `node indexed/shallow.mjs --check` for a separate search at depths
zero and one and arities zero through two. It closes finite evaluation
vectors under max and both orders of imax at each depth. It tests
all 66,076 subsets across the six grids. All 2,654 subsets smaller
than the predicted minima failed. At arity two the measured minima
were four and five. The finite experiments and the Rocq proofs have
separate evidence. Neither establishes executable admission of a
collapsing history.

[Replay instructions](REPLAY.md). Both project acceptance flags remain false.
