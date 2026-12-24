# An optimal fixed test for a hidden universe level

Fix h ≥ 1 marker coordinates, k ≥ 0 outside coordinates, and one
signal t. Put U = h+k+1 and b = U+1. Keep the public output v and
reference input r of [the marker construction](MARKER.md). The
queried input u may be an arbitrary U-scoped LeanPort level. Each
query gives its value at a list of naturals. Count queries, including
adaptive ones, with no charge for evaluating v.

[GuardCover.exact_cut](GuardCover.v) determines the exact worst-case
number of queries for the question

    Is there an x with u(x) ≤ b < v(x)?

Write A = 2^h−1 and B = 2^k−1. The answer costs exactly

    1 + AB + h(A−1)B + k(B+1)A + h(2^(h−1)−1).

A fixed list attains this bound. The same cost is **necessary and
sufficient for total collapse** and for selector equality at
numerical rank U+2 under the single additional promise u ≤ r
pointwise. This removes
the earlier finite edit promise. [GuardCover.optimum](GuardCover.v)
uses [MarkerWorld.critical](MarkerWorld.v) to transfer the test.
That lemma supplies the other crossings and unbounded escape.
Without domination the critical crossing alone need not decide them.
A constant input b has a crossing
at b but cannot cross zero.

[GuardBound.hidden and both](GuardBound.v) transfer the improved
lower bound to unrestricted inputs, and to the game with both sides
hidden for total collapse. The extra unit is independent of the split.
[MarkerSplit](MarkerSplit.v) therefore gives the same maximizing h.
For U = 17, h = 9, k = 7 the new bound is **1,107,979**.

## The missing query

For any block of coordinates let its price be zero on empty support
and otherwise the peak plus the number of positive entries plus one.
Let R be the price of all U, L the price of the markers, o the outside
maximum and G the successive imax gates on the markers. Then

    r = max(imax(R,o), G(b+1), L)
    v = max(b, r, G(t)).

[GuardDrop](GuardDrop.v) removes just G(b+1) from r, keeping v fixed.
A missing marker bounds that gate by the marker peak, already covered
by L. At all markers one and every other coordinate zero, the new
price is h+2 ≤ b. The unchanged output is at least b+1. This repair
can only be seen when every marker is positive. Every earlier edit
can only be seen with a marker missing. On the reference transcript
of a successful decision procedure, remove one query that sees the
new repair. All previous edits must still be covered. This gives the
extra unit even for adaptive machines.

## Why these queries suffice

[GuardCover.cover](GuardCover.v) proves that every x with v(x)>b
dominates at least one point y in the following list with v(y)>b.
All levels are monotone in the coordinates, so u(x)≤b implies u(y)≤b.

* With every marker positive, take the single point above. It works
  for all such crossings by [GuardLimit.saturation](GuardLimit.v).
* With a marker missing and o positive, R must exceed b. Retain the
  support of all U coordinates, of size j. Set a maximum coordinate
  to b−j and every other live one to one. The price becomes b+1.
* With a marker missing and o zero, L must exceed b. Do the same
  operation on the marker support alone and set the signal to zero.

[GuardFocus.reduce](GuardFocus.v) allows any tied maximum.
The latter two lists are exactly the earlier outer and inner tickets.
[GuardMachine](GuardMachine.v) proves the fixed transcript and the
decision procedure, including padding to a larger budget.

## Why another signal edit cannot help on the quiet face

[GuardSignal.locality](GuardSignal.v) gives a separate obstruction.
If a coordinate in a valuation z exceeds the observed u(z), then
its value can be varied freely on sub-supports of z, holding the
coordinates at or below u(z) fixed. The proof follows the level
syntax, including the zero second argument of imax.
In particular, a single observation u(1,…,1,0,…,0,t) < t
makes the signal irrelevant throughout the face o = 0. Every
scoped input below r satisfies this condition for large t.
[GuardSignal.drop](GuardSignal.v) allows truncation to the marker
coordinates there, even away from the all-ones ray.

## Checks and limits

Run `node indexed/guard.mjs --check`. The finite search covered
28 splits, 204,179 sampled points above the cut, 40,361 ties with a
missing marker and 7,392 batch points. It also checked 22,140 level
expressions on two three-variable splits. The general results come
from the [paired proofs](REPLAY.md). They concern the declarative
row and numerical oracle. Real admission of a particular recursor
and the unrestricted optimum for collapse remain separate problems.

[The origin test](GUARD-RANK.md) accounts for the lower cuts on
arbitrary inputs, proves an extra query necessary, and gives the
exact rank cost without the pointwise bound. It also weakens the
collapse promise to a single observation on the escape ray.
