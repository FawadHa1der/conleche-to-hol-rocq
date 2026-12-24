# What is it worth to know a depth ceiling?

For the [same public marker output](TRIPLES.md), revealing a
sufficiently large upper bound on successor depth saves **exactly one
adaptive query** at width U ≥ 3. This remains true for an arbitrarily
loose finite bound. The machine must know the bound before choosing
its questions. At shallow depths the saving can be much larger.

The hidden level u has h ≥ 1 markers, k ≥ 0 outside coordinates and
one signal, U = h+k+1. A query chooses a valuation x and receives
u(x). Successor depth counts the largest number of successors on a
path. Max and imax take the larger child depth. Let D be the supplied
ceiling and A the [lower winner count](TRIPLES.md).

| Information supplied to the machine | Worst-case total-collapse query count |
|---|---|
| None | A+3 exactly at U ≥ 3, otherwise 2 |
| D ≥ U+2 | A+2 exactly |
| D = U+1 | At most A+2 |
| D ≤ U | At most min(U+1, A+2) |

At h=9 and k=7 the first two optima are 1,107,981 and 1,107,980.
At D ≤ 17 the new upper bound is **18**. These are evaluation counts.
A single query may contain a large natural number.

## Why one question disappears

Set b = U+1 and c = U+2. A signal line holds one outside coordinate
at one, or all h markers at one, with the remaining nonsignal
coordinates zero. Its base price is at most D+1. Choose

    q = 1 + max(U, D+1).

At signal height q, an answer strictly below q means that the line
is constant, and that answer is its base price. [DepthRay](DepthRay.v)
proves this and reduces the remaining decision to one cut when any
line is free. [DepthGather](DepthGather.v) first asks all k outside
lines at q.

1. If some outside line is free, remember its index and ask for the
   price m at the marker point.
2. Otherwise use the same question for the all-marker line at q.
   If free, it returns m. If every line fails, test the h+k
   nonsignal axes. A zero on any axis decides positively, and
   there is no other way to escape. This branch fits by
   [DepthTotal.room](DepthTotal.v).
3. When a line is free, test the origin and reject a positive
   value. There are A−k further questions available. If m > b,
   test the lower hit. If m ≤ b, test the higher hit.

The key to step 3 is that the k line prices already determine which
of the two ordinary winners to ask on each side. In the
[unrestricted procedure](TRIPLES.md) the line height depended on
the anchor. Since q exceeds both possible winner signal heights,
the propagation argument for choosing the winner still works.
[DepthRows.exchange](DepthRows.v) leaves two questions per triple
after the common batch. The lower list therefore fits A−k.

On the higher branch the all-marker line, if selected, pays at
most b. A selected outside line paying at most c also supplies the
higher hit. Otherwise every row using this outside coordinate
costs too much. Remove them, leaving at most A−1 questions
including the pulse. Reuse the ray prices on the remaining k−1
triples, again leaving at most A−k. See [DepthTest](DepthTest.v)
and [DepthFinish](DepthFinish.v).

## Lower bound and quantifier order

[DepthFloor](DepthFloor.v) computes the successor depths of the
reference and each one-winner repair. All equal c. Dropping the
floor and blocking the origin also stay within the ceiling c.
The [earlier transcript argument](GuardRaised.v) then forces A+2
queries using only bounded inputs.

An exact depth promise gives the same problem at *every* ceiling.
For depth(u) ≤ D, replace u by max(u, imax(D, 0)), where D is the
successor numeral. Evaluation at every valuation is unchanged, as
are scoping, machine answers and the collapse predicate. The
syntactic depth is now D. [DepthFloor.padding](DepthFloor.v) proves
the equivalence for each fixed machine.

[DepthTotal.optimal and exact](DepthTotal.v) give the resulting
if-and-only-if theorems for D ≥ c. The upper bound holds for every
D. [DepthTotal.uniformity](DepthTotal.v) distinguishes two claims
for U ≥ 3.

* For every finite ceiling D, some machine of cost A+2 handles
  every input of depth at most D.
* No one machine of cost A+2 does that for all D ≥ c.

In the second case a single such machine would solve the
unrestricted problem by taking D large enough for each input.
[LastTotal.necessary](LastTotal.v) rules this out.

## Shallow inputs and the unresolved boundary

[DepthSmall.pay](DepthSmall.v) shows that a free axis or line
supplies any hit strictly above the input depth. Through depth U,
zero origin and escape suffice. The machine tests the signal unit
vector. A positive price leaves only the nonsignal axes. A zero
price guarantees zero origin and leaves h marker axes and k+1
lines. This gives the U+1 upper bound without a promise at zero.

At depth b the higher hit still follows from escape with a zero
origin, but the lower hit remains in [DepthSmall.boundary](DepthSmall.v).
The exact cost there is open.

### Experimental controls

`node triples.mjs --check` tested the ceiling algorithm against a
direct valuation comparator on 43,739 levels at 15 splits with
h,k positive. Using the actual successor depth or adding 1,009 to
it gave the same decision and unpadded question count in every
case. There were 2,149 unpadded runs at A+2. Underestimating depth
by one hid the sole free line in 30 controls.

The 37,455 shallow cases had both hits. At depth b a separate
family escaped with zero origin and hit c but missed b at all
15 splits. In the reference level replace the full-marker floor
by the first marker plus b, gated by all markers. This is a
candidate for closing the boundary. Prove the modified reference
misses b for every split, then rebuild the disjoint one-winner
repairs at that depth and verify the dropped-floor control.
The finite examples alone establish no lower bound.

See [the replay guide](REPLAY.md) for the eight modules and 45
new named assumption checks. The scope is the single hidden level
and a fixed public output. `full_port_complete=false` and
`proof_acceptance=false`.
