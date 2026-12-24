# More independent witnesses for total collapse

At arity 17, **at least 1,107,978 numerical queries** are necessary in
the worst case to decide total collapse of a single row with hidden
input. The output can be public. [The earlier split](SPLIT.md) gave
1,105,683. The gain comes from queries on which every outside
coordinate vanishes.

## Two kinds of edit

Use U = h+k+1 inputs, with h ≥ 1 markers, k ≥ 0 outside coordinates
and one signal t. Let o be the outside maximum, or zero if k = 0.
For a list of coordinates J, r(J) is zero when they all vanish.
Otherwise it is the peak plus the number of active coordinates plus
one. Write R for r on all U coordinates and L for r on the markers.

As in [the window construction](WINDOW.md), apply imax successively
with the markers as the second arguments to form G. Take b = U+1.
[MarkerWorld](MarkerWorld.v) uses this reference and public output.

    W(y) = max(imax(y,o), G(b+1))
    u    = max(W(R), L)
    v    = max(b, u, G(t))

Keep v fixed throughout. Choose either of these edits to u.

* **Outer.** Replace R by a [winner edit](WinnerErase.v) at a
  support with a missing marker and at least one live outside
  coordinate. The winner can be any enabled coordinate.
* **Inner.** Replace L by a winner edit on just the markers at a
  proper subset of their positions. Any enabled marker can win.

A winner edit lowers its reference by at most one. To change the
value it needs exactly its designated support and its unique winner.
[MarkerRepair](MarkerRepair.v) separates the two cases. When o is
positive, R ≥ L+1 since an additional coordinate is live. Even the
edited R covers L. When o is zero the outer edit has no effect.
Thus any one valuation can distinguish at most one edit from u.

## Why every edit changes the answer

A crossing at b means input ≤ b < output. The unedited pair has no
such crossing. When a marker is absent G(t) is already covered by u.
When every marker is present G(b+1) forces u above b.

At the origin u is zero and v is at least b. On the ray with markers
one, outside slots zero and arbitrary t, u is at most b+1 and v is
at least t. Together these give all other crossings and an unbounded
gap. [The critical-cut equivalence](MarkerWorld.v) therefore holds
for every scoped input pointwise below u. The single crossing decides
both total collapse and equality at numerical rank U+2.

For an outer edit the old witness still works because R exceeds L.
For an inner edit of support weight j give the designated marker
value b−j, every other active marker one, and omit the remaining
coordinates. L = b+1. The edit lowers it to b. W(R) is at most the
marker peak, since a marker is missing. The public v still returns
at least b+1. [Both repairs](MarkerRepair.v) are proved for all
eligible indices, including the cases with no outside slots.

A failed alternative was to add imax(G(b+1),t) to the input. This
would charge the entire signal on the very ray used for escape.

## Exact promised cost and optimal split

The hidden level is promised to be u or one of the edits. Each query
returns its value on a list of naturals. Follow a deterministic
strategy on u. Every edit must be distinguished somewhere on this
path. Conversely a fixed batch containing one repair witness per
edit suffices. For A = 2^h−1 and B = 2^k−1, [counting](MarkerCount.v)
and [the decision theorem](MarkerLower.v) give the exact cost

    C*(h,k) = AB + h(A−1)B + k(B+1)A + h(2^(h−1)−1).

The new last term counts the choice of one winning marker and a
subset of the other h−1 markers, excluding the full subset.
[MarkerSplit.transfer](MarkerSplit.v) computes the change from
(h,k+1) to (h+1,k).

    Δ = (2h+k+1) · 2^k + 1 − (h+4) · 2^(h−1)

The unique maximizing h is floor(U/2), increased by one for odd
U ≥ 5 or even U ≥ 18. Set k = U−1−h. The unit term matters at the
two transitions.

| U | h | k | New bound |
|---:|---:|---:|---:|
| 5 | 3 | 1 | 48 |
| 13 | 7 | 5 | 52,040 |
| 17 | 9 | 7 | 1,107,978 |
| 18 | 10 | 7 | 2,349,579 |

[MarkerLower.hidden and both](MarkerLower.v) extend the lower bound
to arbitrary scoped inputs for this output, and to two-sided collapse
by fixing the output and simulating its answers. The matching upper
bound uses the edit promise. The unrestricted finite optimum is
open. These are declarative results about numerical queries. Public
admission of the row is a separate question.

## Independent experiment

Run `node indexed/marker.mjs --check`. [The script](marker.mjs)
evaluates nested imax expressions through U = 8, covering all 28
splits. It visits the entire box from zero to U+2 for U ≤ 5, then
all supports and single raised coordinates at larger sizes. It adds
the focused witnesses and signal rays. Among 159,820 visits with
repetitions it found 28,917 outer and 16,864 inner differences, no
double exposure, and checked all 7,364 designated repairs. A separate
integer search verified the maximizing split across 131,328 splits
through U = 513. See [replay](REPLAY.md) for the Rocq evidence.
