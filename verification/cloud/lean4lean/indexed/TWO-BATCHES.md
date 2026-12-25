# Can two rounds match the adaptive minimum?

**Open conjecture.** At positive h, one outside coordinate and
D≥U+2, two rounds suffice at the adaptive optimum A+2 and height
D+2. A round is a fixed list chosen before any of its replies arrive.
The second list and its reader can use the entire first response.
The [fully adaptive lower bound](ATLAS.md) would apply by serializing
and padding each run. The upper construction below is experimental.

## Proposed observer

Let Y be the outside coordinate and M the set of marker coordinates.
Set q=D+2, b=U+1 and c=b+1. Start with Y at one and signal q, then
all markers at one and signal q. Unspecified coordinates are zero.
Call the two replies y and m. Select **one** second list using the
first applicable rule.

1. If y and m both reach q, ask the h+1 ordinary axes. Accept if
   some reply is zero. Neither delayed line is free.
2. If either reply is at most b, ask just the origin and require
   zero. The cheap line should suffice for both cuts.
3. If m is below q, ask the origin and [the compressed low
   rows](DepthTest.v). Require zero origin and some row at most b.
   The marker line is free but its price exceeds b. There are
   A−1 rows after [the replacement](DepthRows.v). In particular
   keep the singleton Y winner. On the support consisting of Y
   and the signal, ask only the signal winner when y≤q+2, and
   only the Y winner otherwise.
4. The remaining case has b<y<q and m≥q. Ask the origin, the
   all-marker binary point, and one low winner per active marker
   on each marker-only support. Require zero origin and either
   a winner costing at most b, or a point costing at most b and
   y≤c. This uses h·2^(h−1)+2 second-round probes.

For a low winner on support S, start with ones there and raise the
chosen coordinate to b−|S|. The test at the marker point is a
separate probe. An implementation can pad a shorter second list
with ignored empty queries.

## Evidence and failure controls

Run `node two-batches.mjs`. At h from 1 through 5 and D equal to
U+2 or U+7, all **15,000** trials agreed with the independent
per-support maximization used in [outside.mjs](outside.mjs).
There were 8,770 positive trials. Counts by branch were 4,036,
3,446, 1,565 and 5,953. The inputs mix seeded random terms with
constructed families and include repetitions. All lists stayed
within the conjectured count and height.

Fix h=1, D=5. With marker x, outside Y and signal t consider

    max(imax(x+4,x), imax(max(Y+a,t+s),Y)).

With (a,s)=(2,3) only the Y winner works on the two-coordinate
support. With (3,2) only the signal winner works. The first-round
outside replies are 10 and 9 respectively. The script checks both
positive answers and verifies that reversing the chosen probe
makes the reader reject. These controls refute the two constant
choices for this decoder. They give no lower bound against
different observers.

## Next proof

First package the second list and reader as a function of two
naturals with a length and height bound for every pair of replies.
Use [DepthRay](DepthRay.v) for line constancy, [DepthFinish](DepthFinish.v)
and [DepthTest.low_ok](DepthTest.v) for the third branch. For the
last branch show that the expensive free outside line forces all
supports containing Y above b by monotonicity. For the low hit,
retain the full-marker point and the proper marker winners.
Then specialize [OneUpperCore.escape](OneUpperCore.v) to that
branch and use its interpolation argument for the high hit.
A zero marker axis should already give a cheap singleton winner.
This last equivalence needs proof for all h. Generalizing to two
outside coordinates must account for surviving exterior supports.
