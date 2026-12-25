# Which fixed-width splits need the most queries?

At width 12 the largest deep fixed-list count is **28,288**. Two
splits attain it. One uses four markers and seven outside coordinates.
The other uses five markers and six outside coordinates. Both include
one signal coordinate. Ties recur at widths 45, 110, 239 and beyond.

This optimization concerns the **number** of fixed probes.
The [largest ratio to the adaptive count](ATLAS.md) occurs at a
different width. The earlier [marker split proof](MarkerSplit.v)
optimizes the ordinary winner count alone.

## Two comparisons decide the maximum

Set U=h+k+1 and take the same successor depth budget D≥U+2 for every
split. Write R(h) = (h+12)·2^(h−1) for h positive.
For U≥4, [AtlasSummit.optimum](AtlasSummit.v) proves that a split
maximizes the fixed count over **all** splits at width U precisely
when these conditions hold together.

* h≥1 and k≥2.
* Either h=1 or R(h−1)≤2^(k+1).
* 2^k≤R(h).

The first condition excludes degenerate endpoints.
[MenuEnds](MenuEnds.v) handles the actual exceptional costs at zero
and one outside coordinate. In particular a substitution of k=1
into the interior formula loses one query. For widths below four
the short rows of [the table](ATLAS.md) apply directly.

## The difference calculation

Put s=h+k. In the interior the optimal fixed count F satisfies

    F(h,k) + (h+10)·2^(h−1) + 2·2^k + 2s = (s+3)·2^s + 6.

Thus the change from (h,k) to (h+1,k−1), for h≥1 and k≥3, is

    2^k − (h+12)·2^(h−1).

[MenuSlope](MenuSlope.v) uses equalities of natural numbers to
avoid truncated differences. As h grows and k shrinks, the change
strictly decreases. [MenuSummit](MenuSummit.v) proves necessity by
testing neighbors and sufficiency by induction toward the proposed
maximizer from either side. A local maximum is always global.

## Every tie

[AtlasSummit.equal_maxima](AtlasSummit.v) characterizes all pairs of
distinct maxima at width U≥4. The two marker counts must be adjacent.
Writing h for the smaller one and k for its outside count, equality
requires R(h)=2^k. Canceling 2^(h−1) gives the exact parametrization

    j ≥ 4
    h = 2^j − 12
    k = h − 1 + j
    U = 2h + j.

Conversely [infinitely_many](AtlasSummit.v) gives both maxima for
every such j, at every allowed depth. A third distinct maximum is
impossible because the first and last would be nonadjacent.

The finite search in [split-costs.mjs](split-costs.mjs) recomputes
all counts and maximizers for widths 4 to 257. Run it with Node.
The quantified proof and its recursive checks are described in
[REPLAY](REPLAY.md).
