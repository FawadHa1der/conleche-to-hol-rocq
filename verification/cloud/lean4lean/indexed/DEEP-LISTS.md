# When a fixed list costs one extra query

Take one marker, one outside coordinate and one signal. With successor
depth at most 4, **six queries of height 6** decide total collapse
with a fixed list. Five suffice adaptively. With three markers and no
outside coordinates at depth 5, both models need **11 queries of
height 7**. Both examples use the public marker family.

## Exact results

Use the [same problem and notation](SIMULTANEOUS.md) as for adaptive
strategies. The hidden LeanPort level u is scoped at width U = h+k+1.
A probe x returns the exact natural number u(x). Height limits the
coordinates supplied. A fixed list cannot depend on previous replies.
The decoder decides `PeakMachine.total`, agreement of definitional
equality and legality at all universe arities in the specified family.
A is the ordinary winner count `MarkerSplit.charge h k`.

| Markers h | Outside k | Depth D | Minimum fixed count | Minimum height |
|---|---|---|---:|---:|
| h ≥ 2 | 0 | D > U | A+2 | D+2 |
| h ≥ 1 | k ≥ 1 | D = U+1 | A+3 | D+2 |

Both minima in each row are attained by the same list. The full
feasible region consists of all count and height budgets above or
at the two minima. Both the ceiling and the promise of exact depth
give the same answer. See [DeepInside.optimal and exact](DeepInside.v)
and [DeepEdge.optimal and exact](DeepEdge.v). In the second row the
**count lower bound holds for every D > U** by
[DeepLower.lower and exact](DeepLower.v). The upper bound still
needs work for D ≥ U+2.

## Why the rows differ

Write b = U+1 and c = U+2 for the two cuts and q = D+2 for the
height. The all-marker point p has ones on the markers and zero
elsewhere. A free line has constant price as the signal varies.
A price below q at signal q detects precisely that case.

**No outside coordinates.** The list asks the origin, the marker
line at q, and the A ordinary low probes. Every marker has a
singleton witness among the ordinary probes, since the point p
with at least two live coordinates cannot lie under a singleton.
The replies therefore detect a free axis, which already suffices.
Otherwise a free line is necessary, and the marker line is the
only candidate. Its reply then gives the point price too. If that
price is at most b, the line supplies both cuts. If it exceeds b,
[PeakSpectrum.partial](PeakSpectrum.v) lifts a low hit to the high
cut once the origin is zero. The adaptive lower bound applies to
fixed lists by running their probes in order.

**Outside coordinates present.** [DeepPoint](DeepPoint.v) supplies
two levels of depth b. One has a low hit at p and an expensive
free outside line supplying the high cut. Adding a gated increase
to its price destroys every low hit. To see a difference the query
must light every marker, keep all outside coordinates off and have
signal strictly below b plus the first marker coordinate. A distinct
[height-pair](HeightPair.v) demand requires the signal strictly above
D plus that coordinate. Neither query can see the ordinary repairs,
which require a missing marker. A probe with every ordinary coordinate zero is separate
again. [DeepLower](DeepLower.v) removes the three probes and packs
the A ordinary demands into the remaining list.

## How the upper bound saves k probes

At D = b a free axis or line gives the high cut automatically.
[DepthSmall.boundary](DepthSmall.v) leaves the origin, a low hit
and a free axis or line to test. Keep p and the ordinary rows except
for two mixed winners per outside coordinate j. Keep each outside
singleton. [DeepRoster](DeepRoster.v) shows that the retained rows
still detect a free axis. A removed row with zero price has a live
outside coordinate, so its outside singleton also has zero price.

For each j the mixed rows use only its outside coordinate y and
the signal t. Replace them by (y,t) = (q,1) and (1,q). The second
also tests the outside line. If the two replies are Y and T,
[DeepSide](DeepSide.v) proves the exact tests

    low y-winner costs at most b   iff   Y ≤ q+2 and T ≤ q+b−1
    low t-winner costs at most b   iff   T ≤ q+2 and Y ≤ q+b−1

The induction tracks which parameters are positive so that `imax`
takes the same branch on all three inputs of each test. The depth
bound keeps constant contributions within the low cut. The decoder
combines these tests with the known output prices. Add just the
origin and the marker line to p and the modified A rows.
[DeepEdge.correct](DeepEdge.v) uses a fixed list and a deterministic
reader of its returned numbers.

## A checked failure one step later

At h=k=1, b=4 and depth 5, compare `max(y,t)` with
`max(max(y,t), imax(5,t))`. Both vanish at the origin. At (6,1)
and (1,6) the replies agree, yet **both** low decisions change.
[DeepSide.next_depth](DeepSide.v) checks the counterexample.
Raising the two heights alone leaves this constant masked whenever
the high coordinate is at least five. The example concerns the
two-row replacement. It does not prove a new lower bound for the
whole problem.

A next test is to embed that mask into a pair that also changes
`total` while the other required regions are fixed. Try the
single-outside case first. Compare the low witness where only
that outside coordinate and the signal are live with a delayed
line test where the signal exceeds the outside coordinate by D.
A lower bound must exclude sharing with all A demands. For more
outside coordinates a separate free line may also supply the high cut.

These are results about observing a hidden well-scoped level. They
do not prove that an ordinary declaration checker admits the
selector collapse. Both status flags remain false.
