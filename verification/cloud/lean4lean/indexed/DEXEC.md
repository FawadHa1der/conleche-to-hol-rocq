# Dependent leaves and what a timeout reveals

A sequence of trial declarations can recover a path length in a
hidden header. When the count takes K possible values, right combs
need **⌈log₂ K⌉ adaptive calls or K−1 fixed calls**. The gap uses the
actual distinction between `Decline OutOfFuel` and `Reject TypeMismatch`.
The lower bound persists when every possible trial in a hard family
fails to gain admission.

## Which declarations?

Work in the certified LeanPort history [BodyChecks.ds](BodyChecks.v)
and replace the leaves of the [earlier tree motive](SHAPE.md) by

    C(i) = Π (x : B(i)), Π (P : B(i) → Prop), P x.

The result of the second product depends on **both** bound variables.
The [executable syntax](DLeafBase.v) refers to the same index at two
different binder depths. [DLeafSub](DLeafSub.v) checks substitution.
For a tree t, interpret its forks as arrows and put C(i) at all leaves.
The motive returns the arrow from this interpretation to itself.
Each minor is the identity at its own index.

Write `gate t k c j b` for the call with a computed index giving c
after k delays and a major choosing b after j delays. The requested
statement is the arrow from a second tree u to itself at bit d. Checking
uses empty parameter and term contexts. [Weak-head evaluation](DExecRun.v)
works in any ambient context and returns the identity at b from fuel
3+j. Its reading is the unique active weak-head normal form.

## Exact inference and conversion costs

Let H, L, R be maximum, leftmost and rightmost edge depths of t. Set
E(t) to zero for a tree with at most eight forks. For a larger tree
with children a and z put E(t) = 1 + max(E(a), E(z)). Define

    T = max(9, 5+k)
    I = max(T, 7+R, 3+E(t))
    D = T + 3 + H.

[Inference](DExecInfer.v) accepts from I precisely when c = b,
returning the unreduced application of the motive to the index and
major. A disagreement rejects at I. Three effects determine these
numbers.

* [Inside the new leaf](DExecFrontSort.v), lifting the type of P
  by one and the type of x by two brings both copies of the fibre
  to the same index. The argument check succeeds by alpha comparison.
* [Universe normalization](DExecLevel.v) sees two more right edges
  than before. It needs 3+R fuel at the statement. At zero offset
  its result is empty. At positive offset it returns 2^(R+2) copies
  of the same atom, four times the earlier count.
* [Bounded alpha comparison](DExecAlphaBase.v) now visits 25 nodes
  per closed leaf and one per fork. A tree with N forks has 26N+25
  nodes. Nine forks already exceed 256. [The first tree where
  dropping E changes I](DExecAlphaSharp.v) has **15 forks**.
  The maximal error at any N is max(0,N−14), attained on a left comb.

[DExecAlphaRange](DExecAlphaRange.v) proves spreads at most 12 at
fixed H and 5 at fixed H and R, holding k fixed. Both bounds are
sharp. [DExecSpectrum](DExecSpectrum.v) realizes every integer in
[H−5,H] with H+5 forks, L = H, R = 1 and k = 0, for every H ≥ 14.
A five-unit spread at fixed H, R and k requires at least H+5 forks
in the more expensive tree.

For an arbitrary header u, [the comparison traversal](DExecCross.v)
has the following cost F, holding k, c and d fixed. Write M = T−1.

    F(leaf, leaf)    = M + (3 if c=d else 1)
    F(leaf, x → y)   = 4
    F(a → z, leaf)   = 5 + R(a)
    F(a → z, x → y)  = 1 + max(F(a,x), F(z,y))    if a=x and c=d
                       1 + F(a,x)                  otherwise

The first row tests B(i) again under the predicate binder on
agreement. The third row uses the right depth of the **left** child.
The checker compares that child to the first binder of the cell
and [inspects its sort](DExecCrossMiss.v) before it can reject.
See [DExecCell](DExecCell.v) for the leaf cases. Set

    Q = max(1+F(t,u), 5+R(t))
    P = max(I,Q) if c=b, otherwise I.

| Operation | First decisive fuel | Outcome |
|---|---:|---|
| [Raw comparison of target and statement](DExecTarget.v) | Q | Boolean t=u and c=d |
| [Raw comparison of call and identity](DExecRaw.v) | 1+Q | Same Boolean |
| [Check at statement](DExecMixed.v) | P | Success iff t=u and c=b=d |
| [Checked equality](DExecMixed.v) | 1+D on success, P on failure | Same condition |
| [Safe opaque entry or safe definition](DExecMixAdmit.v) | P | Same condition |
| [Theorem](DExecMixAdmit.v) | max(P, 3+R(u)) | Same condition |

All lower fuels decline with `OutOfFuel`. Raw false is accepted as
a Boolean. Other failures above threshold reject with `TypeMismatch`.
When checking succeeds, P = D. [DExecBridge](DExecBridge.v) and
[DExecMixed](DExecMixed.v) relate these outcomes to declarative
typing and definitional equality. [Admission](DExecMixAdmit.v)
at the designated fresh name accepts precisely with sufficient
fuel and a realizable extended history. The returned environment
is the specified extension. As before, raw equality alone can
mislead on ill-typed calls.

## Left combs observe an exact three-part invariant

Fix the hidden header u,d. Submit safe opaque entries from `ds` on
each call. The body tree is a left comb of n forks with any delays
and c=b. Let l = L(u). [DExecLeft](DExecLeft.v) simplifies P to

    T + n + (3 if c=d else 1)                     if n=l
    max(T, n−5, min(n+5, 7+l))                    otherwise.

In the second case, the threshold depends only on l, n and k.
For k=n, a trial with fuel T times out exactly when n=l. At fuel
T+n+1 it times out exactly when n=l and c=d. At T+n+3 it is accepted
exactly when u is that comb and c=d. These tests work despite all
the other structure the header may contain.

[DExecProbe.quotient](DExecProbe.v) proves that **all** such trials
agree in every detail for two headers iff these three data agree.

* Left depth
* Header bit
* Whether the header tree is the left comb at that depth

For example, at depth four a comb and a comb with an extra right
fork at its root both time out at T for n=k=4. Only the first
admits the corresponding body at T+7. All non-combs of that same
left depth with the same bit are indistinguishable by this protocol.

## Right combs separate fixed and adaptive trials

Hide only the tree u. In each trial choose the shared bit c=b=d,
both delays, fuel and the number of forks n of a **right** comb.
Ask for the same fresh opaque declaration in `ds`. The reply is the
entire `admit` result, including its environment on success. There
is no access to u by reading the proposed declaration directly.

Let p be the number of consecutive right turns from the root of u
whose left siblings are leaves. Stop at the first non-leaf sibling
or at the end of the path. [DExecRight.threshold](DExecRight.v)
proves that for m < n and k ≥ n+2 the reply at fuel T+3+m is

    Decline OutOfFuel       when p > m
    Reject TypeMismatch     when p ≤ m.

In particular one can take n=m+1, k=m+3. Now assume 0 ≤ p < K,
where K ≥ 1 is known. Binary search needs at most ⌈log₂ K⌉ queries.
A fixed batch can instead test every boundary 0 through K−2 and
count timeouts.

Both bounds are exact. For the lower bounds put p right forks
above a fixed left comb of two forks, with a leaf on the left
at each added fork. None of these trees is a right comb.
Every trial therefore has only two possible replies on this
family. At any fixed choice of parameters the decisive fuel is
nondecreasing in p, even for delays smaller than the ones used by
binary search. Consequently

* [An adaptive tree of m calls](DExecSearch.v) has at most 2^m
  reachable outputs on the family.
* [Each fixed question](DExecFixed.v) separates at most one
  adjacent pair. There are K−1 adjacent pairs to cover.

The gap concerns deterministic identification of a path statistic
of the hidden **header**. The [earlier padded game](SHAPE-AUDIT.md)
hides the body and allows arbitrary tree headers. Neither result
implies that LeanPort admits a collapsing declarative environment.

## Direct finite controls

[DExecControls.v.in](DExecControls.v.in) defines the syntax separately
and uses public LeanPort calls. The first five cases measure six
operations through fuel 39. Results encode ten times the first
decisive fuel plus 1 for success, 2 for a type mismatch or 6 for
raw false. In particular, for a leaf and the opposite identity the
raw result is false first at 11, one later than type rejection.
The initial hand prediction of 10 for raw false missed this unit.
Further controls test eight inference thresholds and 45 individual
opaque trial answers. All four finite comparisons passed on both
installations. They are outside the [recursive archive](REPLAY.md)
counts.

From `verification/cloud/lean4lean`, use a fresh directory and a
checked padding tree.

```sh
cp indexed/DExecControls.v.in "$SCRATCH/DExecControls.v"
rocq compile -q -Q "$WORK/padding/LeanPort" LeanPort \
  -Q "$WORK/padding/Joint" Joint "$SCRATCH/DExecControls.v"
```
