# Exactly when a third round saves a query

[ManySpectrum.spectrum](ManySpectrum.v) gives all four count and
height tests for total collapse in the [marker family](ATLAS.md).
A query sends a list of natural numbers to a LeanPort level and
receives its value. Queries in a round are chosen before any reply
in that round. The budget covers every branch. We count repeated
queries and allow empty rounds.

Write h for the number of markers, k for the number of outside
coordinates, U = h+k+1 for the width including the signal, and D
for successor depth. The promise may include any shallower inputs,
provided it contains all inputs of depth D and none above D.
The scopes and depth measure are those of [PhaseExact](PhaseExact.v).

**Two rounds need exactly one more query than unrestricted
adaptation if and only if h=1, k≥2 and D≥U+2.** In every other
case their minimum counts coincide. Three rounds always attain the
adaptive optimum. The same minimum coordinate height works for
all four strategies, including fixed lists. Increasing the height
cannot buy a smaller count. The exact obstruction at a specified
count and height is [ManySpectrum.separation](ManySpectrum.v).

In the exceptional region the minimum height is D+2. Put
Q = (k+1)·2^k+1. The adaptive and three-round counts are Q, the
two-round count is Q+1, and the fixed count is Q+2+(2^k−2)(k+5).

| Outside coordinates | First exceptional depth | Fixed | Two rounds | Three rounds | Adaptive |
|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 29 | 14 | 13 | 13 |
| 3 | 7 | 83 | 34 | 33 | 33 |
| 4 | 8 | 209 | 82 | 81 | 81 |

The earlier [width-four proof](SideCost.v) used a finite grid and
a reduction to bounded rows. The argument below covers every k≥2
directly. It also applies to that earlier case.

## The two reply classes

Assume h=1. Put b=U+1, c=U+2 and A=Q−2. Name the marker M, the
signal T and two distinct outside coordinates Y and Z. Use both
orders of Y and Z. Each order supplies a reference and Q+1 pairs.
In each pair the left level gives total collapse and the right
one does not. Both levels have depth at most c. Padding preserves
the values and decision when the promise demands depth exactly D.

[ManyWorld](ManyWorld.v) uses the [existing winner prices](PeakEdit.v).
For any input level u, keep the maximum of two guarded values

    imax(u, maximum of all coordinates except T and Y)
    imax(Y+c, Y)

Here imax(a,0)=0 and imax(a,b)=max(a,b) for positive b. This keeps
the line Y=1, all other nonsignal coordinates zero, free of T.
Add three floors by taking a maximum with

    imax(m,M), imax(z,Z), imax(imax(p,T),Z).

The default prices (m,z,p) are (b,c,c). Use the original reference
inside these guards. Each ordinary pair changes one winner on
the left and keeps the reference on the right. Retain the singleton
marker winner and every exterior winner whose exact support omits
Y. [PairForceCount.narrow](PairForceCount.v) counts A−2 winners.
A positive Y therefore hides every retained edit. There is no need
for the tall mixed guards proposed in [the original conjecture](SIDE-CONJECTURE.md).

Add five pairs. The discount on a support lowers the specified
winner charge by one. A change requires that exact active support
and a strict maximum at the winner.

| Pair | Common discount | Left to right |
|---|---|---|
| Origin | M on Z,M | Raise the answer to at least one |
| Marker | M on Z,M | Raise m from b to c |
| Low Z | Z alone | Set m=c and raise z from b to c |
| Low T,Z | Z on T,Z | Set m=c, z=0 and raise p from b to c |
| Release | None | Restore the standalone marker guard on T |

[ManyClass](ManyClass.v) transfers the high crossings from the
previous cover. [ManyTags](ManyTags.v) gets low crossings from
the old outer repair theorem. [ManySpecial.all](ManySpecial.v)
proves the opposite decisions using [FilterHit.classify](FilterHit.v).
For example a cheap crossing at b on the right of a low pair would
require M and Y absent. A changed exterior winner then forces Z or
joint T,Z active, where the corresponding floor already charges c.
The conclusion concerns the total-collapse predicate. It does not
classify every missed cut for every negative level.

## Separation and removal are different counts

**Separation** counts a pair only when its two answers differ.
[ManyTail.single](ManyTail.v) uses uniqueness of the active support
and winner. Dropping the standalone wire and changing a winner
cannot both be visible. A price distinction requires the cheaper
answer below c. The unit bound in [ManyRaw.gap](ManyRaw.v) then
forces the ordinary edits under the reference floors. The four
special regions are disjoint by marker, Z and signal activity.
Thus [ManySep.one](ManySep.v) bounds the number of separations
by one per query in either orientation, with no height restriction.

**Removal** counts a pair whenever either member leaves its
reference reply. Suppose the protocol has budget at most Q.
[ManyAllowed.first](ManyAllowed.v) derives a necessary condition
on every first query from [PhasePrice.forced](PhasePrice.v).
Either M=0 or all outside coordinates are zero and T>c.

* Positive Y protects the entire orientation. The raw reference
  exceeds c, all retained edits are hidden and changing the floors
  has no effect.
* With Z=0 at most one pair leaves. For M positive the signal
  already dominates the floor prices. With M zero the origin can
  differ only when the ordinary edits are hidden.
* Positive Z requires M=0. Only the two low pairs and at most
  one ordinary distinction need counting. If the raw reference is
  at most c, the Z floor hides the ordinary distinction. Otherwise
  only one of the two discounted supports can be active.

Swapping Y and Z now gives [ManyLoss.joint](ManyLoss.v). Each
permitted first query removes at most two pairs across both lists.
After s first queries at least 2(Q+1)−2s pairs remain in total.
One class therefore needs at least Q+1−s queries in round two.
The classes may even have the same first transcript.
[ManyCost.lower](ManyCost.v) turns this into the contradiction.
[PhaseDeep](PhaseDeep.v) supplies the matching upper bound and
[PhaseFrontier](PhaseFrontier.v) covers the other regions.

## Experimental checks and failures

Run `node many-guards.mjs`. This independent semantic model checks
the smaller syntax above. The prior `many-sides.mjs` and
`hard-sides.mjs` retain the earlier experimental designs.

| k | Distinctions | Rows | Permitted first rows | Largest joint removal |
|---:|---:|---:|---:|---:|
| 2 | 14 | 6,561 | 745 | 2 |
| 3 | 34 | 100,000 | 10,018 | 2 |
| 4 | 82 | 1,771,561 | 161,071 | 2 |
| 5 | 194 | 8,386 | 2,477 | 2 |
| 8 | 2,306 | 10,498 | 3,480 | 2 |

The first three rows exhaust the boxes of heights 8, 9 and 10.
The last two use targeted witnesses plus 8,192 deterministic samples
each. The first-row test is weaker than the older experimental
test, which also compared T to M+2. The exact missing-cut patterns
in these runs are experimental observations.

At k=2, deleting the outer guard changes the Y-line answer from
7 to 10 as T goes from 0 to 7. Doubling the low singleton discount
lets [0,0,5,0] distinguish both the low pair (5,6) and the high
pair (6,7). Without the first-query restriction [1,0,0,0] removes
six pairs, three per orientation. These failed variants explain
the separate guard, unit and first-list lemmas.

This spectrum is specific to the marker environments, the given
observation interface and the depth promises above. Public admission
of hostile environments and the full port remain separate obligations.
