# How many questions decide total collapse of one hidden row?

A single recursor row u → v has U ≥ 1 parameters. Its input and
output are hidden. We may give a valuation to **one** of the two
oracles and receive its numerical rank. Each answer can influence
the next choice of side and valuation. Both levels are well scoped.
The output is promised to have an imax-free equivalent. Input
syntax and successor depths are unrestricted.

[BothTotalExact.cost](BothTotalExact.v) proves that the minimum
worst-case budget is **U + 2 calls**. If c is the true value of
v at the origin, the minimum coordinate ceiling on transcripts
with that c is **c + 1**. Both minima are attainable together.

The decision concerns `collapsed` in the one-row declarative
[shared world](SHARED.md). It does not certify the output promise
or establish executable admission. See [hidden rows](BLIND-ROW.md)
for checking regularity and for the case where only the input
is hidden.

## One output sample after learning c

[BothTotal.witness](BothTotal.v) identifies total collapse with
existence of a coordinate i such that u at its unit axis is zero
and v is live there. Liveness means v dominates that coordinate
on every valuation.

1. Ask u at each of the U unit axes. Mark the zero answers.
2. Ask v at the origin to learn c.
3. Ask v once more, setting every marked coordinate to c + 1
   and every other coordinate to zero. Return true exactly when
   the reply exceeds c.

A marked live coordinate forces a rise. Conversely, regularity
means every rise above c is attained by a shifted coordinate
whose offset is at most c and whose shift is a global lower bound.
An unmarked coordinate cannot win, since it contributes at most c.
Thus some marked coordinate is live. There is no need to identify
which one.

## Why the two costs add

Separate worst cases for the two oracles would not establish an
additive lower bound. [BothTotalLower.late](BothTotalLower.v)
forces the input cost on a **positive** transcript.

Fix v = 1 + M, where M is the maximum of the parameters. The input
M prevents collapse. For each i, let Oᵢ be the maximum of the
remaining parameters, with empty maximum zero. The alternative
input imax(xᵢ,Oᵢ) permits collapse. Its answers can differ from
M only when i is the sole positive coordinate. The transcript on
M must ask every singleton support on the input side. Consider the
last such support first visited. Its alternative follows exactly
the same path until that question, so a positive instance incurs
at least U input charges.

That same transcript needs two output queries. Any one response r
is consistent with the constant output r. A constant has no live
coordinate and always prevents collapse. With no other output
query, the strategy would return the same answer on that negative
instance. The proof permits output queries before, between or
after the singleton tests.

The height lower bound uses input zero and compares output c with
max(c,x₀). At heights at most c both respond identically. Only
the latter permits collapse. No fixed finite coordinate ceiling
works over arbitrary c.

## Spending one extra call to reduce height

Suppose only an upper bound D on the output origin is supplied,
so 0 ≤ c ≤ D. [BothTotalTrade.spectrum](BothTotalTrade.v) gives
the complete tradeoff. Let H(c) bound all coordinates on every
actual transcript with origin c, including when the strategy never
queries the origin. A budget n and allowance H work exactly when
at least one row of this table applies.

| Budget | Required height allowance for every c ≤ D |
|---|---|
| n ≥ U + 1 | H(c) ≥ D + 1 |
| n ≥ U + 2 | H(c) ≥ c + 1 |

The [short strategy](BothTotalCap.v) omits the origin question,
sets marked coordinates to D + 1 and checks for a reply greater
than D. The longer strategy still learns c. This explains the
upper bounds. The short budget cannot work with a smaller height
even on inputs with very small c.

To see why, replace the fixed public adversary above by output
max(D,M). Every coordinate is live. On some positive transcript
U input queries are again compulsory. With only U + 1 calls
available, its only output query must distinguish max(D,M) from
constant D. That query requires height at least D + 1. Up to and
including the choice of that first output query, the strategy
has received no information from the output. The same high query
therefore occurs if the output is replaced by **any** constant
c ≤ D. This proves the pointwise requirement on H.

## Boundary checks

[BothTotalControls](BothTotalControls.v) verifies three controls.

* With two parameters and D = 3, three calls work at height four.
  Three calls fail with H(c) = c + 1. Four calls then suffice.
* The row y → 1 + imax(x,y) collapses, but both strategies miss
  it. Marking x leaves the guard y at zero. This output fails the
  regularity promise even though its origin is only one.
* For every D the row 0 → D + 1 does not collapse. Giving the
  short strategy the invalid bound D produces a false positive.
  The strategy that measures c returns the correct verdict.

[Joint recognition and collapse](JOINT-TOTAL.md) gives the exact
cost for the conjunction when there is no output promise. The
[penalty family](SPARSE-OPTIMUM.md) illustrates the different cost
of deciding collapse alone with an unrestricted depth-one output.
