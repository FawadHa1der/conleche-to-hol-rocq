# Recognizing imax elimination without knowing the depth

A hidden LeanPort universe level has U parameters. One query
returns its numerical rank at a valuation. Can some scoped level
without imax agree with it everywhere? [UnaryAll.cost](UnaryAll.v)
answers the question **without any promised bound on successor
depth**.

Let c be the answer at the all-zero valuation. Charge each strategy
for the number of calls n and for the largest coordinate used on
each actual transcript. A permissible height function H may depend
on c. A deterministic strategy exists exactly when n and every H(c)
meet these simultaneous minima.

| Parameters U | Minimum calls | Minimum H(c) |
|---|---:|---:|
| 0 | 0 | 0 |
| 1 | 3 | 1 if c = 0, otherwise 2 |
| ≥ 2 | U + 3 | c + 2 |

The machine knows U and learns c by asking for it. The theorem
quantifies over all finite level expressions and all natural c.
A height bound charges each transcript according to its input's
actual c, including for a competing machine that never probes zero.
The machine model allows arbitrary finite lists with missing
coordinates defaulting to zero. A solver can pad with empty queries.

## Why bounded probes can certify unknown depth

For U ≥ 2, [UnaryBlind.blind](UnaryBlind.v) first asks the origin,
then every singleton axis at height c + 2. Construct the
[two boards](HIDDEN.md) from those replies. An axis with reply r
below c + 2 is inactive. Otherwise assign it the provisional offset
min(c, r − (c + 2)). At threshold b, the board puts b + 1 on
inactive axes and b minus the offset on active axes. Accept exactly
when the boards at c and c + 1 both give replies at most their
threshold.

**The provisional offsets can be wrong.** For max(1, imax(5,x)),
c is 1. At x = 3 the reply is 5, giving provisional offset 1. At
large x the correct offset is 0. The second board asks x = 1 and
gets 5, which is too high.

The same safeguard works generally. The second candidate board
dominates every unit axis. If that board passes, every unit reply
is at most c + 1. The same bound holds if imax can be eliminated,
by the peak criterion. In either case, on each active axis both
the probe at c + 2 and the original depth-based probe dominate
the unit reply strictly. Applying [project](AxisPrefix.v) in both
directions identifies their offsets. On inactive axes stationarity
gives the answer c. Thus the two candidate boards equal the actual
boards whenever either procedure accepts. This avoids assuming
the short probes always recover the hidden level's slopes.

The depth-two call lower bound from [HiddenSolve](HiddenSolve.v)
already gives U + 3. For each c, compare c + y with
max(c + y, imax(x,y)) on two distinct coordinates. Agreement
persists until y is positive and x > c + y. The former expression
admits elimination and the latter fails. This forces height at
least c + 2 on the former transcript.
[UnaryAll.outside](UnaryAll.v) also rules out any fixed finite
collection of allowable valuations, even with adaptive choice
within the collection. A uniform bound on call count coexists
with this need for unbounded coordinates.

## One parameter

Write a = v(1) and b = v(2). At arbitrary depth,
[UnaryTest.exact](UnaryTest.v) proves elimination equivalent to

```text
a ≤ c  or  (a = c + 1 and b > a).
```

A recognized function increasing at one has a global shifted
coordinate witnessing that increase. It must increase again at
two. Conversely, a value above a at any positive coordinate
projects back to every positive coordinate with at least the
same offset. The inequality a ≤ c + 1 extends that bound to zero.
For a value equal to a but above c, the rise at two supplies the
necessary projection. If c = 0 and a = 1, the variable is live,
so b is automatically at least two. The adaptive unary machine
then spends its last query on the empty list.

For the lower bound, compare max(1, imax(2,x)) with three
expressions that admit elimination. The following are the only
regions of disagreement.

| Alternative | Region |
|---|---|
| max(2,x) | x = 0 |
| max(1,x) | x = 1 |
| 1 + x | x ≥ 2 |

Every correct strategy must distinguish all three on the single
rejected input's transcript. Adding a common number of successors
moves this height obstruction to any positive origin
([UnaryOrigin.force](UnaryOrigin.v)). At origin zero, imax(1+x,x)
is rejected and agrees with x at zero. It agrees with 1+x on
every positive input. That pair of alternatives forces two queries
and height one even with a promise of depth at most one.

## Known successor depth

With a supplied depth bound d,
[UnarySpectrum.cost](UnarySpectrum.v) completes the
[earlier table](HIDDEN.md). The height here bounds every branch,
including unreachable continuations.

| U | d | Minimum calls | Minimum height |
|---|---|---:|---:|
| 0 | any | 0 | 0 |
| 1 | 0 | 0 | 0 |
| 1 | 1 | 2 | 1 |
| 1 | ≥ 2 | 3 | 2 |
| ≥ 2 | any | U + min(d + 1, 3) | d + 2 |

At depth one a rise above one at the unit input must persist
under a further unit increase by the successor-depth bound.
The unary test reduces to a ≤ c + 1 in that case. The
[lower-bound witnesses](UnaryLower.v) have depth one or two.

## Independent finite checks and scope

Run `node indexed/unary.mjs --check` from the parent directory.
The [experiment](unary.mjs) compares the proposed answer with
an envelope evaluated on each support at its smallest positive
coordinates and on large single-coordinate extensions. It uses
a generator-dependent height only for the reference calculation.
The 10,263 cases include 8,150 unary inputs, a direct counterexample
to unconditional recovery of offsets, 32 pairs that require large
coordinates and seeded expressions of arities 0, 2, 3 and 4.
There were 34 instances of an overestimated axis offset. Every one
failed the second board. These are finite experimental results.

The Rocq theorems concern recognition of **one** level by numerical
queries. The [hidden-row procedure](BLIND-ROW.md) reuses these
origin-based axis probes across recognition and the row cutoff
calculation. For a single row the [combined problem](JOINT-TOTAL.md)
now has a matching lower bound. The optimal cost on multiple rows
and admission of a collapsing history remain open.
