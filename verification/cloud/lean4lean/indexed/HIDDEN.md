# How many evaluations reveal whether imax can be eliminated?

Suppose we know the number U of parameters and an upper bound d on
successor depth. The syntax is hidden. A query supplies a valuation and
returns **one natural number**, the rank of the unknown expression.
The next query can depend on every earlier answer. We want to decide
whether some scoped expression built from zero, parameters, successor
and max agrees on **all** valuations.

For **U ≥ 2**, [HiddenSolve.spectrum](HiddenSolve.v) gives the exact
worst-case tradeoff for deterministic adaptive strategies.

| Depth bound | Minimum queries | Minimum coordinate ceiling |
|---|---:|---:|
| 0 | U + 1 | 2 |
| 1 | U + 2 | 3 |
| d ≥ 2 | U + 3 | d + 2 |

The two minima hold simultaneously. More height cannot save a query.
More queries cannot reduce the required height. The cost counts
evaluations, without charging for arithmetic or building a valuation.
A machine with spare budget can ask extra dummy questions.

[HiddenModel](HiddenModel.v) and [HiddenCount](HiddenCount.v) allow
arbitrary finite lists as queries. Missing coordinates default to zero.
The machine returns a Boolean. Its reference answer is `recognize`,
which [AxisPrefixNormal.eliminate](AxisPrefixNormal.v) proves equivalent
to existence of an imax-free expression. The earlier [adaptive comparison
problem](HEIGHT.md) instead asks about equality and supplies three ranks
per query. Its minima are different.

## Upper bounds

At depth zero call a parameter live if the output always dominates
it. Each unit axis reveals exactly one live bit. Ask the final query
with 1 on every live coordinate and 2 elsewhere. A reply at most 1
means the live coordinates suffice. [HiddenUpper](HiddenUpper.v)
proves the omitted zero-threshold test passes automatically. No
parameter or one parameter at depth zero requires no questions at all.

At positive depth ask the origin and the U singleton axes at height
d + 2. The replies recover the largest globally valid shifted-coordinate
lower bounds from [the semantic recognition proof](AXIS-PREFIX.md).
With origin reply c, ask the boards at c and c + 1 to test whether
the envelope of those lower bounds is exact. A board maximizes each
coordinate subject to the envelope staying under its threshold,
clipping unbounded coordinates one above that threshold.

[HiddenBoard](HiddenBoard.v) shows that at depth one the second board
suffices. At c = 0 the first test follows from the zero condition.
At c = 1 a counterexample to that test already exceeds the depth
bound and can be raised to violate the second one. The implementation
clamps an impossible origin reply to d to keep every branch within
the height budget.

## Why adaptivity cannot improve the count

At depth zero compare the maximum of all parameters with U alternatives.
For index i, let Oᵢ be the maximum excluding that parameter. Then
imax(xᵢ, Oᵢ) agrees with the full maximum except when exactly i is
positive. It fails recognition, while the full maximum and Oᵢ both
pass. Along the full maximum's transcript, a correct strategy must
ask every singleton. With exactly U calls, choose i tested last.
The mask follows the full transcript up to that question and agrees
with Oᵢ on every singleton. The strategy must misclassify one of
them. [HiddenLower.tight](HiddenLower.v) gives the induction behind
this argument. [HiddenWitness](HiddenWitness.v) supplies the levels
and [HiddenExact](HiddenExact.v) combines the bounds.

At positive depth a different full maximum F is useful. It is the
maximum of 1 + x₀ and all U unshifted parameters. Construct rejected
levels that can disagree with F only in disjoint regions.

| Alternative | Necessary condition for disagreement |
|---|---|
| Mask i for i > 0, keeping 1 + x₀ | Only i positive, F > 1 |
| max(1, imax(1 + x₀, O₀)) | Only 0 positive, F > 1 |
| Replace 1 + x₀ in F by imax(1 + x₀, x₀) | All parameters zero |
| max(F, imax(1 + x₁, x₀)) | Both 0 and 1 positive |
| max(F, imax(2, x₁)), available at d ≥ 2 | F = 1 and x₁ positive |

Every alternative must be distinguished at some query on **F's own
transcript**. A first difference cannot occur after the strategy has
already returned its answer. [HiddenShift](HiddenShift.v) proves the
singleton cases. [HiddenExtra](HiddenExtra.v) proves the others and
disjointness. [HiddenCount](HiddenCount.v) counts the questions.

The last-singleton argument alone did not give the positive-depth
lower bound. An adaptive machine could reserve its last query for
the origin, then change strategy after an unexpected earlier answer.
The mixed-coordinate competitor avoids that assumption about order.

## Height and finite checks

For any distinct i and j, compare d + xⱼ with its maximum with
imax(xᵢ,xⱼ). They agree until a query has xⱼ positive and
xᵢ > d + xⱼ. [HiddenCap.needed](HiddenCap.v) forces height at least
d + 2 on each coordinate on some legal input. This holds even with
arbitrary query budget. [HiddenHeight](HiddenHeight.v) also gives
the Boolean obstruction directly at depth zero.

`node indexed/hidden.mjs --check` independently saturates the two
grammars on finite grids and searches adaptive decision trees over
their columns. Eight games covering 516 columns agree with the
theorems where the ranges overlap. The unary games at positive
depth give minima 2, 3, 3 for d = 1, 2, 3 on those grids. These unary
values are experimental. The proof of the positive-depth minimum
above requires at least two parameters. A next test is to classify
all unary levels by their value at zero and their eventual affine
part on positive inputs.
