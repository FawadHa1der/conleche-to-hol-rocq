# Exact collapse cost on the single-edit promise

**Update.** [Marker-only witnesses](MARKER.md) enlarge the edit
family and improve the finite lower bound. The original promise
and split below retain their own exact cost.

---


For the [window construction](WINDOW.md) the number of possible
repairs is the exact worst-case number of queries. **The strongest
lower bound in this family ceases to use equal groups at arity 13.**

## Which game?

Fix U = 1+h+k, h ≥ 1 and k ≥ 0. A signal, h markers and k outside
coordinates feed the single declarative row. The output is public.
The hidden input is promised to be the reference or one of its
wrapped single-winner edits, with a missing marker and a live outside
coordinate. A query returns the numerical input value on any list of
naturals. Count calls, allowing arbitrary adaptation and unbounded
numbers. The decision is either total collapse or equality at rank
U+2. Both fail on the reference and hold on every listed edit.

Write A = 2^h−1, B = 2^k−1. [WindowExactCount](WindowExactCount.v)
counts the support and enabled winner pairs without duplication.

| Winner | Count | Reason |
|---|---:|---|
| Signal | AB | The signal must be on |
| Marker | h(A−1)B | Pick one, then require a different marker off. The signal is free |
| Outside | k(B+1)A | The winner itself opens the outside guard. The signal is free |

For k = 0 the promise contains only the reference. For all splits,
[WindowExactLower.optimum](WindowExactLower.v) proves the equivalence

    there is a correct deterministic strategy using m calls
        iff   m ≥ C(h,k) = AB + h(A−1)B + k(B+1)A.

On the reference path each query can detect at most one edit. The
matching fixed batch tests a focus valuation for every label and
reports whether any answer differs from the reference. The
[repair lemma](WindowExact.v) shows that each designated valuation
really crosses the critical cut.

## Optimizing the lower bound

[WindowExactSplit](WindowExactSplit.v) moves one outside coordinate
into the marker group. The gain from (h,k+1) to (h+1,k) is

    (2h+k+1) · 2^k + 2 − (h+3) · 2^h.

This is positive for h ≤ k and negative for h ≥ k+2. At odd arity
2d+1 the step from (d,d) to (d+1,d−1) gains
(d−6) · 2^(d−1) + 2. Hence the unique maximizing split is

| Arity | (h,k) |
|---|---|
| 2d+2 | (d+1,d) |
| 2d+1, 1 ≤ d ≤ 5 | (d,d) |
| 2d+1, d ≥ 6 | (d+1,d−1) |

The `+2` matters. At U = 13 the improvement is from 51,597 to
51,599. At U = 17 it is from 1,105,425 to 1,105,683, above the
earlier coarse lower bound of 1,096,704.

`hidden` carries the lower bound to arbitrary scoped inputs for
the specified public output. `both` carries it to unrestricted
two-sided collapse by fixing the output and simulating its replies.
The matching upper bound depends on the input promise. The exact
unrestricted finite cost remains open. The previous asymptotic
estimate still holds. This is a result about numerical queries
and declarative rows, with no claim about public recursor admission.

## Independent finite check

`node indexed/split.mjs --check` counted winners directly over
3,932,164 support masks with repetitions through U = 17. It then
checked the closed formula's unique maximizer and gain at every
arity 2 through 128, covering 8,128 splits. The script tests counts.
The reduction to the decision problem and the all-arity optimum
are Rocq proofs.
