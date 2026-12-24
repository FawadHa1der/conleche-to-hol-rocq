# The leading cost of deciding collapse with a hidden input

**Update.** [Exact count and optimal split](SPLIT.md) proves the
formula at the end of this note, attains it on the single-edit
promise and improves the finite lower bounds. The original bounds
and experiments are preserved below.

---

For one [declarative row](SHARED.md) of arity U, a question returns the
value of a hidden level on an arbitrary list of naturals. The algorithm
is deterministic and adaptive. It may switch sides at every question
when both levels are hidden. Neither depth nor query height is bounded.

**The minimum worst-case cost of deciding total collapse is asymptotic
to U · 2^(U−1)** when the input is hidden. This holds both with a public
output and with both sides hidden. With a public input, the separate
[output-only result](SUPPORT.md) costs Θ(2^U).

## Finite inequalities

Write U = h + k + 1 with h ≥ 1. Theorems `hidden` and `both` in
[WindowLower](WindowLower.v) force any correct strategy of cost n to satisfy

    U · 2^(U−1) ≤ n + U · (2^(k+1) + 2^(h+1)).

The first theorem exhibits **one public output** for each split. It
also applies to equality at the single numerical rank U + 2.
The second specializes any two-sided collapse strategy to that output.
For the optimal cost the [two-sided upper bound](WinnerGame.v) gives

    n ≤ U · 2^(U−1) + 3 · 2^U.

With a public output one may simply [learn the input](IDENTIFY.md)
and spend only 2^U above the leading term. Choose h and k as close as
possible. After dividing by U · 2^(U−1), the lower error is at most
2^(1−h) + 2^(1−k) and the larger upper error is 6/U. Both vanish.
This limit is an elementary consequence of the checked finite bounds.
The exact finite decision cost remains open.

For example U = 17 permits h = k = 8. The leading term is 1,114,112.
At least 1,096,704 evaluations are necessary. The upper bounds are
1,245,184 with a public output and 1,507,328 with two hidden levels.
For small U use the stronger of the displayed lower bound and the
[earlier construction](WINNER.md).

## Reusing the signal

The earlier lower bound reserved a coordinate for an unbounded signal
t. That lost about half the possible supports. Include t among the
ordinary coordinates and designate the other coordinates as h markers
and k outside slots. Write o for the outside maximum, zero on an empty
group. Let G(z) successively replace z by imax(z,x) for each marker x.
If all markers are positive then G(z) ≥ z. Otherwise G(z) is independent
of z and at most the maximum marker.

Start with the [winner reference](WinnerErase.v) r on **all U slots**.
It returns zero at the origin and otherwise the maximum coordinate
plus the number of positive coordinates plus one. Put b = U + 1 and
form the following levels, keeping v fixed for every input.

    W(z) = max(imax(z,o), G(b+1))
    u    = W(r)
    v    = max(b, u, G(t))

[WindowWorld](WindowWorld.v) isolates one missing cut.

* At the origin u = 0 and v ≥ b. Every lower cut is crossed.
* At b, positive markers force u ≥ b+1 if all are enabled. A missing
  marker makes G(t) = G(b+1) ≤ u. Either way u ≤ b < v is impossible.
* Set every marker to one and all outside slots to zero. The input
  is b+1 independently of t. The output is at least t, giving every
  higher crossing and unbounded escape.

In fact, `critical` proves for **every** scoped input below u pointwise
that crossing b is equivalent both to total collapse and to equality
at rank b+1. The same two witnesses for all the other cuts still work.

## Counting independent repairs

Retain supports missing a marker and containing a positive outside
slot. For each such support w and each enabled i, wrap the old edit
for (w,i) with W. On the [focus valuation](WinnerFocus.v) the chosen
coordinate equals b − |w| ≥ 2, where |w| counts enabled slots. The
other enabled coordinates are one. The outside slot opens the first imax. The missing marker ensures
the other term of W is at most the peak, which the edited price already
covers. The edit therefore crosses b.

Conversely, any change in a wrapped answer requires a change in the
underlying answer. It discloses the support and a **unique** winning
coordinate. A deterministic algorithm must distinguish every edited
input on the reference transcript. At most one edit is exposed per
question. [WindowGuard](WindowGuard.v) relates the two groups to the
support bits. [WindowCount](WindowCount.v) bounds the lost pairs by
counting all masks with every marker enabled and all masks with no
outside slot enabled, charging U for each and allowing overlap.

## Finite tests and failed variants

`node indexed/window.mjs --check` evaluated the level operations
independently for ten splits, covering arities 3 through 9. The
smaller runs enumerate the coordinate box 0 through U+3. Larger runs
use seeded samples and all Boolean supports. Additional rows cover
every designated repair and the escape witness.

Across 119,246 visits including repetitions, 47,683 isolated one
edit and none isolated two. All 4,372 edits crossed the missing cut.
Removing the unique-winner guard made 4,648 tied visits reveal
multiple labels. Omitting the outside guard lets the original input
price grow with t at the proposed escape point. Omitting G(b+1) lets
the same point cross b even on the reference.

With A = 2^h − 1 and B = 2^k − 1, the test expects
AB + h(A−1)B + k(B+1)A edits by counting signal, marker and outside
winners separately. This more precise enumeration is outside the
Rocq bound. The finite checks concern numerical levels. No public
admission of a collapsing recursor is assumed or derived.
