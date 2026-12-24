# How high must a total-collapse query go?

In the [one-hidden-level model](RANGE.md), unlimited extra queries
cannot substitute for a sufficiently large signal value. Let U = h+k+1
be the width, with h markers, k outside coordinates and one signal.
Give the machine a bound D on the successor depth of the hidden
LeanPort level u. A query supplies a list of natural numbers x and
gets the exact answer u(x). Missing coordinates default to zero.

[SignalExact.optimum](SignalExact.v) gives the **least possible
maximum query coordinate**. In each case the same height suffices
for a fixed list and is necessary even for adaptive machines that
are required to work only at exact depth D.

| Public marker split | Minimum height |
|---|---:|
| No markers | 1 |
| One marker, no outside coordinate | min(D+2, 4) |
| Positive marker count, U ≥ 3 | D+2 |

For example, for nine markers, seven outside coordinates and depth
17, one must reach a signal of at least 19. The [query minimum](RANGE.md)
is 18. These two separate minima need not be attained by the same
machine on the strength of this result alone. At width two
[SignalTwo.simultaneous](SignalTwo.v) proves simultaneous optimality.

## A pair that hides the signal

Write t for the signal, p for the largest ordinary coordinate,
o for the largest outside coordinate and G for successive imax
gates against the marker coordinates. An empty maximum is zero.
With a first marker x₀, use the levels

    free    = max(p, imax(t, o), G(x₀ + D))
    charged = max(free, G(t))

Both have successor depth exactly D. [HeightPair.region](HeightPair.v)
proves that the prices differ exactly when **all** four conditions hold.

1. Every marker is positive.
2. All outside coordinates vanish.
3. The signal exceeds p.
4. The signal exceeds D+x₀.

Thus t must reach D+2 even if other coordinates are unrestricted.
On the line with each marker one and all outside coordinates zero,
the two prices are D+1 and max(D+1, t). The first difference occurs
exactly at D+2. Using the first marker in the gate gains one over
a constant floor of depth D.

For U ≥ 3, the first ordinary coordinate after x₀ supplies numerical
hits of every rank for **both** levels. The free input escapes along
the all-marker line. The charged input pays for the signal everywhere
that it can enable escape, so total collapse fails there.
[HeightForce.strong](HeightForce.v) extracts a separating row common
to both actual transcripts. This is stronger than ruling out fixed
lists on a grid. The machine can adapt after each answer and even
receive a promise of numerical collapse in advance.

## Why width two saturates

At U = 2 with one marker, the extra ordinary coordinate is missing.
For D ≥ 3 the free input above can lose the low hit at three. The
naive pair ceases to prove the bound. [SignalEdge.short](SignalEdge.v)
uses the pair at depth min(D,2) instead. Padding to D by taking a
maximum with imax(D,0) leaves every price unchanged, including the
answers to queries selected by an adaptive machine.

Set q = min(D+2,4). Ask for u(1,q). If it is below q, ask for
u(0,0). Otherwise ask for u(1,0). Accept iff the second answer is
zero. For D < 2 the base price on this line is at most D+1.
The [ray test](SignalRoute.v) therefore works equally at q and
at four. At greater depths the [low cut](PeakStaticTwo.v) requires
the marker base price to be at most three. A test that simply raises
the threshold with D can falsely accept.

Without markers, the [unit-vector test](FlatZero.v) works at every
depth. The zero level and the maximum of all parameters coincide at
height zero and have opposite decisions.

## A uniform bound on fixed-list length

[SignalTable](SignalTable.v) turns **any** finite adaptive Boolean
machine on a depth-bounded hidden level into a fixed list. For each
binary support take the support itself and each single positive
coordinate raised to D+2. The resulting length

    2^U + U·2^(U−1)

does not depend on D. The list entries do. [SignalCap.table](SignalCap.v)
applies this simulation to total collapse. The list need not have
minimum length for that task.

The [earlier identification algorithm](IDENTIFY.md) chooses its
raised height from the actual all-ones answer. Here D+1 is an upper
bound on that answer. Use the bound to choose the heights and to
decode the slopes, **retaining the actual prices at the binary
supports**. [WinnerHeightBatch.records](WinnerHeightBatch.v)
recovers the exact reports. A recursive simulator uses the resulting
price function for every query on the requested run. For h positive
and width at least three, the lower bound above explains why no
single finite list works uniformly as D increases.

## Experimental checks

Run `node signalheight.mjs --check`. Over 36 pairs, 229,714 lower
grid rows and 18,000 extra rows with potentially large ordinary
coordinates agreed. Each pair separated at D+2. Direct searches
for cuts and escape found the three width-two exceptions at D=3, 7
and 14. On 8,016 width-two inputs, including the padded witnesses,
the two-question strategy matched the finite oracle. The uncapped
version produced 20 false positives.

The same script sampled 2,304 depth-bounded inputs through width six
and depth 1,024. From 171,648 table probes it predicted 59,904 further
prices, including queries with extra or missing coordinates. All
predictions matched. Treating D+1 as the actual all-ones price gave
1,232 wrong answers at that support.

`node flat.mjs --check` additionally tries the shallow adaptive
strategy at D+2 in place of U+2, or height one when h=0. It also
recomputes finite decision-tree and fixed-list optima on the
restricted grids. All 40 split/ceiling cases matched the separate
count optima. These are experiments. Proving simultaneous optima
in larger widths remains a separate problem. Start with the heights
of the actual transcripts in [FlatUpper](FlatUpper.v) and
[DepthGather](DepthGather.v), including padded branches.
