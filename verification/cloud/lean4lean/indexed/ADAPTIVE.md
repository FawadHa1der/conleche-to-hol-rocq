# Adaptive rank tests for selectors

A query chooses one valuation and returns **three numbers**, the
values of the recursor level v, the written selector level j and
the constructor level w. For a matching selector the numerical task
is to decide whether all three functions agree. For a crossed
selector they must all be identically zero. The oracle sees the
numbers. It gets no syntax or typing oracle.

The query budget changes when the next valuation can depend on the
answers. At successor depth zero we obtain the following worst-case
costs for matching selectors.

| Parameters | Fixed list minimum | Two batches, upper bound | Adaptive minimum |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 1 |
| 2 | 4 | 3 | 3 |
| 3 | 12 | 7 | 5 |
| 4 | 32 | 16 | open here |

The first two rows follow immediately from a constant level at arity
zero and the distinguishable zero and parameter at arity one.
[AdaptiveExact.optimum](AdaptiveExact.v) proves existence of a
deterministic decision tree at arity three exactly for budgets ≥ 5.
A tree can pad an early return with ignored queries. No bound is
placed on the natural numbers in its queries.

## Fixed lists and the typing statement

Let d bound the three successor depths and put M = U × 2^(U−1).
The exact number for matching selectors is M at d = 0, M+1 at d = 1
and M+2^U at d ≥ 2. The crossed case costs one query, or zero if
U = d = 0. These are [proved minima](TwinRay.v) for shared lists.
[TwinRayZero.coverage](TwinRayZero.v) characterizes the crossed lists
exactly. Each in-scope parameter must be positive somewhere and at
positive depth the list must be nonempty. Thus 10 and 01 together work
for two parameters. One all-positive valuation already suffices.

[TwinRayOracle.minimum](TwinRayOracle.v) allows **arbitrary Boolean
postprocessing** of the fixed samples, even with all three syntax depths
exactly d. Padding by a semantically zero imax preserves observations.
For matching selectors a passing list gives the observations of the
diagonal (v,v,v). In the crossed case it gives those of (0,0,0).
A decision procedure correct on the diagonal cannot distinguish a
spurious pass from that yes-instance. This recovers the pointwise
lower bound for any fixed-list algorithm.

[TwinRay.agreement](TwinRay.v) proves the new fixed procedure agrees
with [TwinDecision.accepts](TwinDecision.v) even on malformed inputs.
`call` gives the exact declarative typing criterion under certified
chunks, the specified dual lookup and a valid context. The criterion
still includes the motive and both minor obligations. The adaptive
theorems below solve the matching numerical subproblem on already
scoped inputs at depth zero. No executable admission rule is changed.

## Two batches for every arity at depth zero

Query each axis once, with value 2 there and zero elsewhere. If all
three entries agree, the three levels now share a set of active
coordinates, those with a positive axis value. [AdaptiveSupport](AdaptiveSupport.v)
proves that a valuation gives zero exactly when it misses this set.
At any active coordinate i the result is at least the value at i.
On a raised point with i marked at 2, the result is then exactly 2.

It remains to test raised points whose marked coordinate is inactive
and whose support contains some active coordinate. The second batch
is determined by the first component of the stored first-batch
answers. [MaskCount.count](MaskCount.v) counts these points for
each inactive mark. For t inactive coordinates the total is

```
U + t × (2^(U−1) − 2^(t−1))
```

Subtraction on natural numbers saturates at zero.
[AdaptiveTests.correct and saving](AdaptiveTests.v) prove correctness
and a strict saving over the fixed minimum for every U ≥ 2, whatever
the first answers. This measure counts rank triples. The implementation
still enumerates Boolean supports, so the theorem makes no comparable
claim about running time.

## Exact adaptive costs

For U = 2, [TwinAdaptive](TwinAdaptive.v) uses 20, 02 and either 21
or 12. If v(20) is zero, v(12) is already v(02). Otherwise v(21) is
2. This explains why one mixed query can be skipped.
[TwinAdaptiveLower](TwinAdaptiveLower.v) considers x, y, max(x,y),
imax(x,y) and imax(y,x). These five inequivalent functions each
return one of the two parameter values. In two queries there are
at most four diagonal transcripts. A collision between u and v
makes the mixed triple (u,v,u) indistinguishable from (u,u,u).

For U = 3, [AdaptiveThree](AdaptiveThree.v) represents functions by
their values at the twelve fixed probes and three extra permutations
of 1, 2, 3. A list of 35 columns contains zero and the parameters and
is closed under max and imax. Structural induction covers unbounded
syntax. The [explicit tree](AdaptiveThreeTree.v) separates these
columns using at most five queries. Small finite computations inside
the proof are checked by Rocq.

For the lower bound [AdaptiveOrder](AdaptiveOrder.v) refines any
valuation to one of sixteen orders. Break positive ties, keep zeroes,
then recover the old values by a monotone map preserving zero and
positivity. Such maps commute with max and imax. Hence a collision
in the refined query remains one in the original query.
[AdaptiveLower](AdaptiveLower.v) starts with 35 concrete expressions.
For each query the adversary retains a single equal-answer class
that still forces a collision after the remaining queries. The finite
check runs to depth four. Induction transfers it to every adaptive
machine with that budget. [AdaptiveExact](AdaptiveExact.v) compiles
the upper strategy into the same machine model.

## Experiments and scope

* [twin-ray.mjs](twin-ray.mjs) independently tested 52,038,945 triples
  on nine grids. At U = d = 2 the matching and crossed minima are
  eight and one.
* [adaptive.mjs](adaptive.mjs) independently saturated columns, searched
  decision trees and replayed 86,200 triples. With all coordinates
  capped at two, it found a minimum of **six** at arity three. With
  unrestricted heights the search found five. [HEIGHT.md](HEIGHT.md)
  gives the checked tradeoff at all heights. Use `--trees` for the witnesses.

The [shared-block cut table](RAYS.md) answers a different question.
Its bounded selector spectrum and total-collapse criterion remain in
force. The adaptive optima here concern the equality of three level
functions. They do not prove optimality of a cut table, or acceptance
of any proposed collapsing history.
