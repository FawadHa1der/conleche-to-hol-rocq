# One extra query separates a crossing from a selector decision

Fix the [marker output](GUARD.md) at arity U = h+k+1 with h ≥ 1.
The output level v is public. A query gives the hidden input level
u at a list of natural numbers. Programs choosing the next query
may use all previous numerical answers. Let D be the exact cost of
finding a crossing at b = U+1 from [GuardCover](GuardCover.v).
For A = 2^h−1 and B = 2^k−1,

    D = 1 + AB + h(A−1)B + k(B+1)A + h(2^(h−1)−1).

**D+1 queries are necessary and sufficient to decide selector
equality at rank U+2 for every U-scoped input level.** This result
[requires no domination or finite edit promise](GuardRank.v).
The output and arity remain fixed. A nonadaptive batch suffices.

| Problem with this output | Input restriction | Exact worst case |
|---|---|---:|
| Crossing at b | Any scoped input | D |
| Rank U+2 or total collapse | Input ≤ reference pointwise | D |
| Rank U+2 | Any scoped input | D+1 |
| Total collapse | Single valuation condition below | D+1 |

For unrestricted total collapse D+1 is a **lower bound**. It also
applies when the strategy can ask about either level. At arity 17
the best split of this family is h = 9, k = 7. The critical cut is
18, the rank is 19, D is 1,107,979 and D+1 is 1,107,980.

## How the last query is forced

The rank statement is [numerical selector equality](../dependent/spectrum/Spectrum.v).
For these rows it needs all cuts below U+2. The output is everywhere
at least b. If u vanishes at the origin, that one valuation witnesses
every cut below b. If u is positive there, monotonicity blocks even
the zero cut. Thus the rank decision consists of an origin test and
the critical crossing decision. [GuardOrigin.fixed](GuardOrigin.v)
proves that the complete list of queries is independent of the
answers, even for inputs that fail the first test.

Why must an adaptive procedure pay for both? On the unedited
reference r it must reject. On each of the D individual repairs e
it must accept. Now include max(1,e) for every e. These lifted
levels must be rejected because no zero crossing survives.
[GuardRaise](GuardRaise.v) establishes two useful facts.

* At any point where r is zero every e is zero, since e ≤ r.
* At any point where r is positive every e is positive. Hence e and
  its lift give exactly the same answer there.

[GuardBudget.saving](GuardBudget.v) follows the path on r. Omit
the first query with a zero answer, or the last query if no answer
is zero. The remaining queries still have to distinguish r from
each e. A zero cannot distinguish them. In the other case, if e
survives until the last question, the machine asks e and its lift
the very same last question and receives the same answer. There is
no next question on which they could disagree.

The remaining path has length at least D by disjointness of the
repairs. This argument goes through for both decisions.
[GuardRaised.both](GuardRaised.v) freezes the public output to give
the corresponding lower bound for two unknown levels.

## When does the rank imply total collapse?

Put c = U+2. Let z(t) assign one to each marker, zero to each outside
coordinate and t to the signal. The following condition suffices.

    u(0) = 0 implies u(z(c+1)) ≤ c.

This is a promise on one further value conditional on the origin.
The optimal test assumes the promise and does not query that value.
The previous pointwise bound implies it. An input with positive
origin needs no other restriction.

[GuardSignal.silent](GuardSignal.v) shows that, after a reading
strictly below the signal, changing just the signal on this ray
cannot affect the input. Hence u(z(t)) ≤ c for every t when the
origin is zero. Since v(z(t)) ≥ t, the ray supplies all higher
crossings and unbounded escape. [GuardRay.equivalent](GuardRay.v)
relates the rank decision to [total collapse](../dependent/collapse/Unbounded.v),
which identifies definitional equality with legality at every
well-formed context. [GuardRay.optimum](GuardRay.v) gives the
matching cost. The lower bound survives because the reference,
every repair and every lift satisfy the condition.

## A sharp failure without the promise

Take the repair that deletes the floor from r. Using the prices R,
L and outside maximum o of [the construction](GUARD.md), add the
signal itself to get

    w = max(imax(R,o), L, t).

This has zero origin. At all markers one with every other value
zero it still crosses b. But v ≤ max(c,w) pointwise. There can be
no crossing at c, or above it. [GuardBlock.spectrum](GuardBlock.v)
gives exactly the ranks n ≤ U+2, and [GuardBlock.finite](GuardBlock.v)
rules out total collapse. In particular this family has the rank-one
selector equation used in the [universal computation argument](../arrows/README.md)
without total collapse. This is a declarative family. The results
do not claim public admission of such an environment.

The next question is how much information beyond the optimal rank
test is needed for unrestricted total collapse. Distinguish escape
along other rays from coverage of the next cut. The blocked input w
is a control for any test that proposes using only the last successful
rank and a zero check.

## Independent controls

`node indexed/liftguard.mjs --check` sampled 143,162 valuations over
15 splits. It computed adaptive minimax on the observed partitions
for all six splits through arity four. Each of 46 single lifted-edit
deletions saved one query in those games. The finite game uses only
its sampled partitions. [Recursive replay](REPLAY.md) covers the
separate general proofs.
