# Exact fixed and adaptive costs for the marker family

One marker and four outside coordinates give the largest possible
ratio of fixed to adaptive query counts. At successor depth eight
or more a fixed list needs **209** probes. An adaptive tree needs
**81**. Both can keep every coordinate at most D+2. At the same
split the counts are 82 and 81 at depth seven.

## The complete table

Use the [marker construction](PEAK.md). Write h for the number of
markers, k for the outside coordinates, and U = h+k+1 for the width
including the signal. A hidden U-scoped LeanPort level returns its
natural value at a queried valuation. Missing coordinates are zero.
The problem is deciding `PeakMachine.total` in this family. A fixed
observer must choose every query before seeing any reply. An
adaptive observer may choose the next query from previous replies.

[AtlasExact.spectrum](AtlasExact.v) gives both minima. A budget
of n queries and coordinate height H is feasible exactly when both
bounds are met, under **any** promise containing all inputs of
successor depth exactly D and excluding all inputs deeper than D.
The input must still be well scoped. Height constrains queries,
with no corresponding limit on the replies. The tree bound holds
on all branches, even those reached by impossible replies.

| Split | Depth | Fixed | Adaptive |
|---|---|---:|---:|
| h = 0 | any | U | U |
| h > 0 | D ≤ U | U+k+[D>0] | U+[h>1 and k>0] |
| h = 1, k = 0 | D > U | 3 | 2 |
| h ≥ 2, k = 0 | D > U | A+2 | A+2 |
| h,k > 0 | D = U+1 | A+3 | A+2 |
| h > 0, k = 1 | D ≥ U+2 | A+h+4 | A+2 |
| h > 0, k ≥ 2 | D ≥ U+2 | F | A+2 |

A bracket contributes one when true and zero otherwise. Height is
one when h=0, min(D+2,4) for h=1 and k=0, and D+2 otherwise.
For positive h the two abbreviations are

    a = 2^h − 1                  b = 2^k − 1
    A = ab + h(a−1)b + k(b+1)a + h(2^(h−1)−1)
    F = A + h + 3 + (2^k−2)(2^(h+1)+2h+k−1).

The last row resolves the general case left by
[the width-four proof](TWO-OUTSIDE.md). [AtlasBounds](AtlasBounds.v)
combines it with [the shallow case](JointFlatList.v),
[zero](DeepInside.v) and [one](OneExact.v) outside coordinate,
and [depth U+1](DeepEdge.v). The adaptive result uses
[JointBoth](JointBoth.v). Depth padding preserves the answers to
every query. [AtlasExact.exchange](AtlasExact.v) gives the exact
number of extra queries needed to replace a tree by a fixed list
at the same height.

## Why every support has a price

For h positive, k at least two and D at least U+2, group the actual
queries by their positive coordinates among the first U. The weight
of a support counts all its positive coordinates, including the
signal. A winner is a coordinate whose removal strictly lowers
the maximum. At most one coordinate can win on any given query.

* With no outside coordinate active, [FaceMarker](FaceMarker.v)
  forces a winner for each active marker on each marker support,
  plus the origin, the full-marker price and a delayed signal test.
  This gives h·2^(h−1)+3 queries. The full-marker winners require
  separate tests with signal zero and maximum above one.
* With all outside coordinates active and a missing marker, the
  [ordinary edits](DeepLower.v) force one query per winner.
* A nonempty proper outside subset leaves a spare coordinate.
  [OutsidePack](OutsidePack.v) forces a high winner for every
  active coordinate, even when all markers are active. If a marker
  is missing too, another query must have maximum plus weight at
  most U+1. The high probes have maximum plus weight at least U+2.
* The argument charges nothing when all markers and all outside
  coordinates are active.

[MenuLive](MenuLive.v) and [MenuLower](MenuLower.v) sum these
requirements without double counting. Repeated queries are allowed.
The exterior masks with at least one missing marker contribute
the ordinary exterior mass. Those with every marker active add
(1+2h+k)(2^k−2). There are 2(2^h−1)(2^k−2) surcharges. Summing gives
[MenuCount.closed](MenuCount.v). This lower bound permits
arbitrarily large query coordinates.

## How the list reuses each probe

[AtlasRows.probes](AtlasRows.v) realizes the counts support by
support. In a block paying the surcharge, take the binary support
and one raised query per possible winner. The signal winner reaches
D+2. [AtlasPay](AtlasPay.v) uses the [shift identity](TwinProbe.v)
to recover both cut tests from the same binary and raised replies.
It works even under nested imax because the positive coordinates
stay the same. The raised signal on a singleton outside face also
tests constancy along that line. Such a support has a spare outside
coordinate precisely because k ≥ 2.

[CensusEscape](CensusEscape.v) shows which high tests remain
necessary when a line is free. [AtlasRead](AtlasRead.v) recovers
the low tests and zero axes. [AtlasUpper.decode](AtlasUpper.v)
combines these into an actual decision procedure with a fixed list
and a Boolean reader. The simultaneous height bound comes from
[the row shapes](AtlasRows.v) and [the earlier lower bound](SignalExact.v).

## How much adaptivity can save

[AtlasRatio.maximum](AtlasRatio.v) proves 81 times the optimal fixed
count is at most 209 times the adaptive count over **all** h,k,D.
Equality holds exactly at h=1, k=4 and D≥8. The ratio exceeds two
exactly at h=1, k≥2 and D≥U+2. It is strictly below two everywhere
else. [MenuGap.uniform](MenuGap.v) bounds it in the last row by

    1 + 1/(2^h−1) < F/(A+2) ≤ 1 + 1/(2^h−1) + 5/k.

For fixed positive h as k grows, choose D at least U+2 each time.
The ratio approaches the left endpoint even though the absolute
saving more than doubles per additional outside coordinate.

For the distinct question of which split maximizes the fixed count at
a prescribed width, see [the split criterion](HARDEST-SPLIT.md).

## Experimental controls

Run `node outside.mjs` and `node split-costs.mjs` from this directory.
The former compares a concrete list with direct support calculations.
Across 12 configurations it checked 9,776 inputs, including 1,288
pairs differing in exactly the targeted reply. The new integer scan
checks 33,147 deep splits at widths 4 through 257, with direct
support enumeration for 91 small cases. Extending the proper-subset
formula to h=k=1 would give seven. [OneExact](OneExact.v) requires
eight. These finite controls are separate from [the Rocq replay](REPLAY.md).

The result classifies a deterministic query model for this family.
It does not establish general production admission of the selector
construction or complete the full port.
