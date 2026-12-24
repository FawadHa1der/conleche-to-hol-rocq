# Deciding the selector spectrum without scanning numerical cuts

The [zero-face question](ZERO-FACE.md) suggested checking every cut
on the coordinate axes for rows with imax-free outputs. Two results
sharpen that proposal.

* [AxisPrefixNormal.eliminate](AxisPrefixNormal.v) decides exactly
  whether an arbitrary scoped LeanPort universe level is equivalent
  on all valuations to some scoped expression without imax. It also
  constructs such an expression when possible.
* [AxisPrefixSpectrum.spectrum](AxisPrefixSpectrum.v) decides selector
  equality for every scoped query in any valid finite shared block whose
  **outputs** pass this test. The input levels are unrestricted.
  The algorithm takes at most one origin step per row and uses just
  two positive heights per coordinate for the numerical test.

The scope is the [declarative shared block](SHARED.md). Whether an
executable admits a particular declaration is a separate question.

## When can imax be eliminated?

Write c = v(0) for the output at the all-zero valuation and let U be
the number of parameters. An expression built from zero, parameters,
successor and max is equivalent to a maximum of c and some shifted
coordinates xs[i] + tᵢ, with 0 ≤ tᵢ ≤ c. Conversely, such a maximum
gives an expression in this grammar. [AxisPrefix.peak](AxisPrefix.v)
states the key property locally. Every rise above c has a winning
shifted coordinate, and that shifted coordinate is a lower bound on v
at **every** valuation. The sufficient syntactic test `plain` also
allows imax nodes whose guards are positive at the origin.

The semantic test [recognize](AxisPrefixDetect.v) finds the best
possible lower bounds and checks whether together they suffice.
Use H = depth(v) + 2 and let eᵢ(h) mean that only coordinate i is
assigned h. For each [live](ZeroFaceLive.v) coordinate i compute

    tᵢ = min(c, v(eᵢ(H)) − H).

A coordinate is live when its value is a global lower bound on v.
A shift t can be globally valid only if it passes the origin and
high-axis tests, so it cannot exceed tᵢ. To prove the converse use
[project](AxisPrefix.v). At positive heights h,k the value at h
either stays below the unit-axis value or satisfies
v(eᵢ(h)) − h ≤ v(eᵢ(k)) − k, using integer differences here.
This follows by induction because every imax guard takes the same
branch on a given positive axis. At h = H, liveness gives a value
at least H, strictly exceeding the unit-axis bound 1 + depth(v).
Thus the shifted lower bound holds at all positive heights, then on
all valuations by monotonicity and the origin bound.

Let w be the maximum of c and all these lower bounds. To check v ≤ w,
form two valuations, called boards, at thresholds b = c and b = c+1.
A live coordinate is set to b − tᵢ. A nonlive coordinate is set to
b+1. Accept when v on each board is at most its threshold.

1. The board at b maximizes coordinates subject to w ≤ b and each
   coordinate ≤ b+1. Clipping higher coordinates to b+1 preserves
   whether v exceeds b.
2. From c+1 onward every board coordinate is positive. Increasing
   the threshold by d adds d to each coordinate. Every imax branch
   stays fixed, so the output increases by at most d. The two tests
   therefore give the inequality at every threshold b ≥ c.
3. Any counterexample v(xs) > w(xs) would violate the board condition
   at b = v(xs) − 1 after clipping. This proves equality, and
   `rebuild` explicitly constructs w.

Both tests matter. The level imax(2,x) passes at zero and fails at
one. The level max(1,imax(2,x)) fails at one and passes at two.
The expression imax(1,x) passes both despite containing a guard
that vanishes at the origin. These controls are checked in
[AxisPrefixNormal.tests](AxisPrefixNormal.v).

## From a row to a whole block

Consider a row u → v whose output passes recognition. A cut b is
crossed when some valuation satisfies u ≤ b < v. Use
H = max(depth(u), depth(v)) + 2 for this row.
[AxisPrefixRow.interval](AxisPrefixRow.v) gives the exact set of
crossed cuts as the union of the following intervals.

* The origin contributes all b with u(0) ≤ b < v(0).
* For each coordinate i, test whether v(eᵢ(H)) ≥ H and
  v(eᵢ(H)) > u(eᵢ(H)). If both hold, include **all**
  b ≥ u(eᵢ(1)).

To see why a crossing beyond the origin interval induces an axis,
follow a winning shifted coordinate of v. Zeroing the other coordinates
preserves that output and cannot raise u. The positive-axis inequality
above transfers the comparison to H. Conversely, given a successful
high-axis sample and b ≥ v(0), take the output shift t that wins at H.
At height b+1−t the output exceeds b and the input stays at most b,
by the same axis inequality and the unit-height condition.

[AxisPrefixOrigin.walk](AxisPrefixOrigin.v) starts at zero. Find any
row whose origin interval crosses the current rank and move to its
origin output. Each successful step permanently removes at least one
row from consideration. After at most the number of rows we obtain
a rank F called `frontier`. Every smaller cut is crossed and no
origin interval crosses F.

A growing axis starting at or below F now gives all numerical ranks.
If none exists, F is the exact greatest numerical rank. Total collapse
requires all numerical ranks **and** a row with a coordinate live in
the output but absent from the input's live set. That last test is
`ZeroFaceTotal.possible`. The two witnesses may come from different
rows. For a scoped level of finite ceiling k, `decide` checks k ≤ F
or numerical universality. At an unbounded level it checks full collapse.

For a valid block, [recognized_exact](AxisPrefixNormal.v) converts
the Boolean test `recognized` to the hypothesis `regular` used by
`spectrum`. The unit and high axis points plus the origin suffice
for the numerical part of a row once this hypothesis is available.
Recognition has its own probes. These counts do not bound the cost
of evaluating syntax or performing arithmetic.

## Controls, experiment and next question

[AxisPrefixExamples.clean_fails](AxisPrefixExamples.v) shows why
the earlier `clean` test alone is insufficient. Let u = max(x,y)
and v = max(1,imax(1+x,y)). Both parameters are live in u. The
origin reaches one. For each b ≥ 1 the valuation (b,1) crosses b,
while both axes miss it. This single row gives numerical universality
without total collapse. The axis algorithm outside its hypothesis
would stop at one. The example `jump_cost` instead uses the accepted
output 1+x with input imax(4,x). The high sample grows but its unit
input costs four. The initial rank one cannot reach rank two.

Run `node indexed/axis-prefix.mjs --check` from the lean4lean directory.
Independent finite saturation of the unrestricted and imax-free
grammars found 63 of 480 columns in the second grammar over five
arity and depth settings. The two-board test agreed throughout.
The experiment also checked 11,923 ordered rows and 1,676 ordered
two-row signature pairs. The universal claims above come from Rocq.

An open direction is the recognition cost when the syntax is hidden.
Can one use fewer than U high-axis evaluations plus the origin and
two boards to decide imax eliminability for all levels at fixed
arity and depth? The two examples about boards separate these
particular tests. They do not prove a general sampling lower bound.
