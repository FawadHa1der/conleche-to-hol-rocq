# One tree attains both total-collapse minima

With nine markers, seven outside coordinates and successor depth at
most 17, **18 adaptive queries of height 19 suffice**. A fixed list
needs 25 queries and can use the same height. At depth 18 the adaptive
minimum jumps to 1,107,980 queries, still attainable at height 20.

The [count](RANGE.md) and [height](SIGNAL-HEIGHT.md) results separately
left open a tradeoff above width two. For instance, identifying the
whole level at height 19 in the first example takes 1,245,184 entries
in the general support table. [JointBoth.simultaneous](JointBoth.v)
proves that the two minima always coincide **on one strategy**.

## Feasible budgets

Use the [public marker family](PEAK.md) with h markers, k outside
coordinates and a signal, of width U = h+k+1. A deterministic machine
queries a hidden U-scoped LeanPort level u at lists of naturals,
receiving the exact value u(x). Missing coordinates are zero. Height H
bounds every coordinate supplied, with no bound on replies or local
computation. The decision is `PeakMachine.total`, the equivalence of
definitional equality and legality at every universe arity in this family.

For successor depth at most D, a machine with n queries and height H
exists **if and only if** n and H each meet the corresponding minimum.
The rows below are disjoint.

| Split | Depth | Minimum n | Minimum H |
|---|---|---|---|
| h = 0 | Any | U | 1 |
| h = 1, k = 0 | Any | 2 | min(D+2, 4) |
| h > 0, U ≥ 3 | D ≤ U | U+1 if h > 1 and k > 0, else U | D+2 |
| h > 0, U ≥ 3 | D > U | A+2 | D+2 |

Here A is the [ordinary winner count](TRIPLES.md). For h positive,

    a = 2^h − 1                 z = 2^k − 1
    A = az + h(a−1)z + k(z+1)a + h(2^(h−1)−1)

[JointBoth.rectangle](JointBoth.v) gives the same region under any
promise containing all inputs of exact depth D and contained in the
depth ceiling. For necessity, [RangeTotal.exact](RangeTotal.v) and
[SignalExact.lower](SignalExact.v) need only correct runs and bounded
transcripts on exact-depth inputs. For sufficiency the tree works on
the entire ceiling. [JointDeepBounds.legal](JointDeepBounds.v) bounds
every branch, even after impossible replies. Ignored empty queries
supply any extra budget. This proves equivalence of the two height
requirements for **existence**, without claiming every bounded run
certifies its tree.

## How to stay within the cap

For positive h and D ≤ U, [JointFlat.tree](JointFlat.v) lowers the
earlier adaptive line tests from U+2 to q = D+2. Fix all markers or
one outside coordinate at one, all remaining ordinary coordinates at
zero, and vary the signal. The price at signal zero is at most D+1.
Thus a price below q at signal q detects a constant line. With outside
coordinates, the signal unit vector determines whether to check just
ordinary axes or to check lines and, when h > 1, marker axes. Without
outside coordinates, the marker line determines whether to check the
origin or marker axes. Zero markers need only the U unit vectors at
any depth. For h = 1 and k = 0, [JointBoth.two](JointBoth.v) verifies
the all-branches cap for the [two-query tree](SignalTwo.v).

For D > U, positive h and U ≥ 3, [JointDeep.structural](JointDeep.v)
uses the [bounded strategy](DepthTotal.v). Probe the k outside lines
at q = D+2. If one is constant, ask for the marker line's price at
zero. Otherwise probe that line at q. With no constant line, check
the ordinary axes. With a constant line, check the origin and use the
marker price to select the remaining cut test at U+1 or U+2.
[JointDeepRows](JointDeepRows.v) bounds every ordinary test row for
dimension d by d+2, where d is U−1 or U. The extra high-cut probe
reaches U+3, which fits since D ≥ U+1. A stored outside reply only
selects a row by comparison. Even arbitrarily large replies therefore
leave all coordinates bounded.

## Fixed lists and the next question

For D ≤ U, [JointFlatList.optimal and exact](JointFlatList.v) give
the same rectangular criterion for a fixed list with the height above
and count U for zero markers, otherwise U+k plus one if D is positive.
For positive h, concatenate the h+k ordinary axes and k+1 lines at
D+2. Only positive depth needs a separate origin probe. Padding the
level preserves every reply and transfers the lower bounds to exact
depth.

The deep fixed-list count at positive h and U ≥ 3 remains open. Test
which [ridge](RANGE.md) winner probes can double as distinguishing
queries for the [height pair](SIGNAL-HEIGHT.md). Count disjoint
demands before adding lower bounds, and check whether a shortest
list can still stay at height D+2.

The six new Rocq modules add 47 assumption queries. Both recursive
kernel replays covered 429 project modules, 593 modules in total and
2,758 assumption queries each. This settles a decision problem for one
public family. `full_port_complete=false` and `proof_acceptance=false`.
