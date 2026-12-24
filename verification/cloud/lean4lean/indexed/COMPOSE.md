# How nine checked definitions exhaust normal unfolding

One identity passes both public declaration checking and term checking
at depth fuel **2**. Normal weak-head evaluation declines for every
fuel. Eager evaluation returns the same identity exactly from fuel
**3**. [ComposeWitness](ComposeWitness.v) proves this for the
nine-row example at the first separating size. The proof includes
all smaller tables and all backward choices of references.

## The fragment and its measure

Choose one finite arrow tree A over the bottom proposition from
[One value, many types](../arrows/README.md). Each definition is an
ordinary exposed numeric constant of type A → A with body

    λ x : A, f_i (f_j (... x))

The body can use any word of earlier constants, including repetitions
and the empty word. The query applies one more such word to a local
expression. Indices start at zero at the oldest entry. In
[ComposeData](ComposeData.v) the graph is newest first, scores are
oldest first, and words list the outermost call first. Public inputs
are oldest first. Size counts one per declaration and one per call,
including calls under lambdas and in the query. It excludes the
local argument, annotations and encoding of names. This is a
bound for this grammar. Arbitrary LeanPort terms have other costs.

An example in public order uses the following multiplicities of
the immediate predecessor. The first row is the identity.

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Query |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Calls | 0 | 2 | 3 | 3 | 4 | 4 | 4 | 4 | 4 | 4 |
| Cost | 1 | 3 | 10 | 31 | 125 | 501 | 2,005 | 8,021 | 32,085 | 128,340 |

The size is 9 + 28 + 4 = 41. [ComposePeriodUnique](ComposePeriodUnique.v)
proves uniqueness of this **maximizer** up to size 41 in the specified
numeric representation. Uniqueness of a policy separator would be
stronger and does not follow.

## What the public checker establishes

* [ComposeCert](ComposeCert.v) characterizes certification and
  realizability exactly by backward references. It checks each
  body in its own prefix. Query visibility is a separate condition.
* [ComposeAdmit](ComposeAdmit.v) proves an exact public one-step
  result, including `Reject UnknownConstant` on an invalid reference
  at fuel ≥ 2 and an earlier decline below 2. A batch succeeds
  precisely for a valid graph at or above the maximum row price,
  returning the constructed table.
* [ComposeLocal.correspondence](ComposeLocal.v) gives an equivalence
  for `check_declarations` followed by `check` on a query with
  arbitrary local tree context and labelled argument. The right
  side is the computed price bound plus existence of a certified
  environment with the corresponding `VHasType` judgment. A
  nonempty word adds just the constraint `1 + bill(A,A) ≤ fuel`
  to local checking and visibility. The bill can depend on the
  tree. [ComposePublic.fixed](ComposePublic.v) gives the uniform
  price 2 for A = B → B and the local identity at B.
* Define a row's score as one plus the sum of the referenced scores.
  The query cost d is the sum for its word. For every typed argument,
  [ComposeEquation.path](ComposeEquation.v) constructs a declarative
  trace of exactly d pairs of delta and beta equations, each with
  the actual lookup. Transitivity gives `VIsDefEq` to the argument.
  This counts a canonical derivation. It gives no shortest-proof claim.
* [ComposeLocal.run](ComposeLocal.v) and [ComposeTyped](ComposeTyped.v)
  derive typed behavior from the two successful public checks.
  Returned residuals are scoped and definitionally equal to the query.
  The local argument reaches the residual in declarative weak-head
  reduction for every pattern. Public residual checking and conversion
  against the original call have exact fuel thresholds.

## What running a program establishes

[ComposeRun.simulate](ComposeRun.v) covers every round budget, both
modes and even an arbitrary final expression. A pending beta can share
a round with the next unfolding. For an unvalued scoped local program
[ComposeImage](ComposeImage.v) specializes the simulation. At outer
fuel `S f` success needs d strictly below the round limit and
`min(d,2) ≤ f`. The remaining local computation runs at `S f` for
d = 0 and at f otherwise. Eventual success with a particular result
is exactly room plus the local weak-head image. The final observation
itself needs a round.

For an arbitrary assignment of arrow trees to binders that preserves
erasure, [ComposeScott](ComposeScott.v) reflects weak-head halting of
closed untyped programs while there is room. A closed internal Scott
classifier for the stated branch tests works exactly when the budget
is exhausted, because every observation then fails. The nine-row
query realizes that vacuity in normal mode and the diagonal
obstruction in eager mode. [ComposeSwitch.criterion](ComposeSwitch.v)
also requires the local computation to halt to observe a switch.

This operational result does not type every program. The unconditional
typed result covers successful public checks. Universal typing from
the selector hypothesis in the [article](../arrows/README.md) remains
conditional. No proof here admits a bad selector family or identifies
the LeanPort implementation with upstream Lean4Lean.

## Optimal cost

For the largest d obtainable at size at most n, [ComposeOpt](ComposeOpt.v)
and [ComposeMax](ComposeMax.v) prove

    P(0) = 0
    P(n+1) = max over k+j=n of j × (1+P(k)).

A word of j calls cannot beat j copies of its most expensive name.
The prefix through that name leaves a smaller graph and its defining
word. The reverse construction makes a fresh name from an optimizer
and uses it j times. The upper bound even tolerates malformed words
with missing entries scored at zero. Attainment always uses valid ones.

[ComposePeriod](ComposePeriod.v) proves `P(n+5)=4(P(n)+1)` for n ≥ 15,
with failure at 14. A split of six or more uses loses to inserting a
doubler. The strict comparison for fewer uses propagates from sizes
20 through 25. [ComposePeriodShape](ComposePeriodShape.v) forces
every optimum at size ≥ 20 to end with four uses of the newest name
over a smaller optimum. [ComposePeriodFast](ComposePeriodFast.v)
computes the value in binary for `n=15+5q+r` with `0≤r<5` as
`(4^q × c[r] − 4)/3` with coefficients 283, 376, 496, 640 and 850.

| Policy | Limit | Last size below | Maximum there | First size reaching | Maximum there |
|---|---:|---:|---:|---:|---:|
| Normal | 100,000 | 40 | 96,596 | 41 | 128,340 |
| Eager | 1,000,000 | 48 | 873,812 | 49 | 1,160,532 |

[ComposeThreshold](ComposeThreshold.v) proves equal method results
at every fuel through size 40 and the sharp existence threshold for
a checked switch. [ComposeCollapse](ComposeCollapse.v) proves both
least sizes for suppressing **all** local observations at every fuel,
even requiring an accepted identity query. This resource limit is
distinct from selector collapse. The last two numerical maxima follow
from the binary formula. The endpoint inequalities are checked directly.

## Independent tests and limits

[compose.mjs](compose.mjs) enumerated 6,032 small graphs, 183,754
graph/query pairs and 2,756,310 finite budget comparisons. Equal
edge count and longest path need not give equal work. A variable
with a stored value defeats the simple local formula. One example
goes from two rounds and fuel 2 to five rounds and fuel 4. The
[132 generated examples](compose_examples.txt) import only LeanPort
and passed two recursive checks. They are supplementary and separate
from the general Rocq results. See [the replay guide](REPLAY.md).

`full_port_complete=false` and `proof_acceptance=false`.
