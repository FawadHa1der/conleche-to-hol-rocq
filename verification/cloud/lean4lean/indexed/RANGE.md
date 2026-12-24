# One coordinate reverses the query costs

Fix the width and tell the machine that successor depth is at most
that width. In the [public marker family](PEAK.md), moving just the
last marker to the outside group can reverse which decision costs
more, by arbitrarily large factors in **both directions**.

| Markers | Outside | Width and depth | All numerical ranks | Total collapse |
|---:|---:|---:|---:|---:|
| 9 | 0 | 10 | 2,306 | 10 |
| 8 | 1 | 10 | 1 | 11 |
| 16 | 0 | 17 | 524,290 | 17 |
| 15 | 1 | 17 | 1 | 18 |

The two rows at a given width have different **public outputs**.
The unknown level, depth promise and access model stay the same.
Total collapse implies numerical collapse in each row. A test for
the stronger property can reject an input without deciding the weaker
one, so implication alone does not order these worst-case costs.

## The model and exact answers

Use h ≥ 1 markers, k ≥ 0 outside coordinates and a signal. Write
U = h+k+1, b = U+1, c = U+2. One adaptive query chooses a list of
natural numbers x and obtains the exact price u(x) of a hidden
U-scoped LeanPort universe level. Local computation and the sizes
of the questions and answers are free. The other level v is the fixed
[MarkerWorld.out](MarkerWorld.v). A hit at j means u(x) ≤ j < v(x)
somewhere. Rank r concerns the selectors at numeral r. Numerical
collapse concerns all ranks together. Total collapse additionally
requires escape. See [the two cuts](PEAK.md) for the environment,
level and equality definitions.

Let D be the supplied bound on the maximum successor nesting in u.
All optima here also hold for **exact** depth D. Padding with the
maximum of u and imax(D, 0) attains the depth without changing any
answer. The machine may depend on D and the requested rank.
Use the [winner counts](TRIPLES.md)

    a = 2^h − 1                 z = 2^k − 1
    A = az + h(a−1)z + k(z+1)a + h(2^(h−1)−1)
    P = U·2^(U−1) − (h+2)·2^(h−1)
    H = U if k = 0, otherwise U+1

[RangeRank.optimal and exact](RangeRank.v) characterize existence
of a correct adaptive machine at every budget. Read the first
applicable row.

| Rank and depth | Minimum queries |
|---|---:|
| r = 0 or D = 0 | 0 |
| 1 ≤ r < c | 1 |
| r = c and D ≤ U | 1 |
| r = c and D ≥ b | A+2 |
| r > c and D < H | 1 |
| r > c and D ≥ H | P+2 |

For **all numerical ranks at once**, take r = c+1. This follows
from [PeakSpectrum](PeakSpectrum.v) and the two `numbers` theorems
in [RangeRank](RangeRank.v). Rank c tests the low hit. Rank c+1
also tests the high hit. For D = 0, the origin costs zero for every
input, and every numerical rank holds.

[RangeTotal.optimal and exact](RangeTotal.v) give the other decision.

| Depth | Minimum queries for total collapse |
|---|---:|
| D ≤ U, h > 1 and k > 0 | U+1 |
| D ≤ U, other positive h | U |
| D ≥ b | A+2 |

For example at h=9, k=7 the total cost jumps from 18 to 1,107,980
between D=17 and D=18. The numerical cost jumps from 1 to 1,111,298.
[FlatZero](FlatZero.v) extends the **total** result to h=0 at cost U,
even without depth information. [The shallow proof](FLAT.md) also
gives the exact fixed-list optima for D ≤ U. With no supplied bound,
the [earlier total theorem](TRIPLES.md) gives A+3 for h positive and
U ≥ 3, and two at U = 2. The bound may be loose but it must be
known before selecting the bounded strategy.

## The missing low hit at depth b

The [previous large-depth lower bound](DEPTH.md) used a floor
gated by all markers at constant c. It costs c successors. Lowering
the constant to b allows a false low hit. Instead start the gate at
**x₀ + b**, using the first marker. This needs only b successors.
If any marker is absent, the two gates agree. If every marker is
present, x₀ ≥ 1 and hence the new floor dominates the old one.
On the signal ray with every marker one, the old and new floors
agree for every signal value. See [RidgeGate](RidgeGate.v).

The new level can exceed the old reference. A global upper bound by
the old reference would therefore invalidate the argument.
[RidgeWorld](RidgeWorld.v) proves the price identities for the new
level and its one-winner edits directly. The
[boundary witness](RidgeWitness.v) has a zero origin, an escape and a
high hit but **no low hit**. Every listed edit restores the low hit on
a missing-marker mask. Removing the gate restores it on a full mask.
The unchanged ray supplies the other observations.

On the rejecting path, detecting the edits takes A disjoint probes.
The removed gate requires another on a full marker mask. Comparing
each repair with its maximum with one reserves one more query in
the adaptive transcript. [RidgeLower](RidgeLower.v) proves this last
count with the shortened probe list of [GuardBudget](GuardBudget.v).
Together with the [bounded upper strategy](DepthTotal.v) this gives
A+2 for both total collapse and rank c starting at b.

## Why the high cut moves first

When k > 0, evaluate the public price on an all-twos row. The
whole-row price is at least U+3, and the hidden price at most D+2.
For k = 0 the outside test is disabled. Use an all-threes row and
the h-marker price, at least h+4. The hidden price is at most D+3.
In each case the high hit is automatic strictly below H.
[RidgeEasy](RidgeEasy.v) and [RidgeRank](RidgeRank.v) then reduce
every positive rank there to a single origin test.

Conversely, [RidgeHigh](RidgeHigh.v) constructs representatives of
the earlier hard inputs at depth ≤ H. A maximum of two represented
prices stays represented. With no outside coordinates, imax against
the outside maximum vanishes identically, so its whole-row branch
can be dropped. Equality of prices on **all** queries preserves the
full adaptive run. This transfers the P+2 lower bound already at H.
[PeakExact](PeakExact.v) gives the matching strategy.

For the reversal, put U = D = j+2. At (j+1, 0) the numerical cost is
(j+1)·2^j+2 versus j+2 for total collapse. At (j, 1) with j > 1 they
are 1 and j+3. [RangeFlip.reversal](RangeFlip.v) proves both strict
factor-m inequalities simultaneously whenever j > 1 and 2m ≤ j.
The [unbounded-depth ratio](TripleRatio.v) concerns a different
information regime.

## Independent checks and limits

`node ridge.mjs --check` visited 26,794 valuations in 15 splits
through U=6. It used full cubes through U=4 and selected rows and
rays above that. It tested 740 low and 1,089 high edits. There were
3,078 visits above the old reference and 268 simultaneous false
low hits for three tempting substitute floors. These are finite
controls. [flat.mjs](flat.mjs) covers the shallow strategies
separately. The proofs and [replay records](REPLAY.md) carry the
general claims.

For h positive and D ≥ b, how many **fixed**
queries suffice for total collapse? The [height result](SIGNAL-HEIGHT.md)
gives a fixed list with length independent of D and maximum coordinate
D+2. The adaptive lower bounds above may miss
mutually exclusive branches. Start by combining the mask obligations
in [RidgeLower](RidgeLower.v) with the distinct axis and signal
obligations in [FlatPrice](FlatPrice.v), checking overlaps before
adding costs. This is a one-hidden-level query problem. No result
here admits a selector family in a production checker or measures
full-port verification time.
