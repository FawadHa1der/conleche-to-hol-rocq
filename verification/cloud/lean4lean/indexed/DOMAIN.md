# Which parts of a dependent domain tree determine admission?

A crossed selector can stop conversion before it visits the body of
a product. The declaration checker can still decline for lack of fuel
because the **last leaf** of that unused body affects its universe
test. In this family just one number from that leaf matters after
the crossing. It is the leaf's depth plus its number of intervening
binders.

## The checked family

Fix the nine-action environment of
[BodyConvertedChecks](BodyConvertedChecks.v). A trial `a` chooses
the outer delay count `m+1`, alias route, binder count `k`, inner
delay count `j` and selector from the [delayed family](RESUME.md).
Write `C(a)` for [ResumeCost.cost](ResumeCost.v) and call `k` the
width. Each trial has a source type inferred from its witness and a
proposed type with the delays and alias.

Under a single outer binder `∀ P : Prop`, form any finite binary
tree as follows.

* A leaf is `P → A`, with A given by a trial.
* A fork is `L → R`, with arbitrary subtrees L and R.
* The witness abstracts P and then the left domain at every fork
  on its rightward path. At the leaf it abstracts an argument of
  type P and supplies the original trial witness.

The domain in each abstraction uses the source spelling. The proposed
theorem type uses the proposed spelling at every leaf. The variable P
remains open in both branches. Its index shifts when entering a right
subtree. [DomainTreeGrade](DomainTreeGrade.v) proves scoping, support,
the inferred source type and the universe of the header. The abstracted
left arguments are unused. The dependence in this result comes from
the shared P. The family does not allow arbitrary motives depending on
the immediately preceding proof argument.

## Two requirements on public fuel

Give the root depth zero and add one for either branch of a fork.
Read leaves from left to right. For **every** public fuel f,
[DomainTreePaths.declaration](DomainTreePaths.v) gives this test.

1. Require `f ≥ 3 + depth + width` at the last leaf.
2. For each leaf a visited in order, require
   `f ≥ 2 + depth + C(a)`. If a is crossed, stop with
   `Reject TypeMismatch`.
3. If all leaves match, accept the exact new environment.

Failing either fuel requirement gives `Decline OutOfFuel`. The demands
combine by maximum. Each sibling comparison starts with the same
predecessor fuel. The first requirement follows the right spine of
the nested universe `imax` nodes. The second includes the first
crossed trial. A successful run automatically covers the first
requirement.

[DomainTree](DomainTree.v) proves the recursive comparison and the
exact positive criterion for `ResumeCompare.route` in any context.
[DomainTreeAdmit](DomainTreeAdmit.v) adds the public header and
proposition checks. [DomainTreePaths.suffix](DomainTreePaths.v)
proves that replacing the suffix after a crossed leaf preserves
the entire public response at every fuel if the prefix through that
leaf, including depths, and the last depth plus width are unchanged.
That equality is a sufficient condition. A larger demand earlier in
the prefix may also hide a change to the last sum.

## Where simpler tests fail

The smallest fork has shape `∀ P : Prop, (P → A) → P → B`.
[DomainPair](DomainPair.v), [DomainAdmit](DomainAdmit.v) and
[DomainPrepare](DomainPrepare.v) isolate its comparison, admission
and certified extension. [DomainControls](DomainControls.v) gives
two parametric controls on the ViaP route with no inner delays.

* Take A matching at width and m both zero. For B set width zero
  and m to `4+h`. The left domain passes. At fuel `9+h` a crossed
  B declines. At `10+h` that B rejects while a matching B accepts.
* Cross A instead. With B matching at width zero and m equal to
  `4+h`, admission rejects already at fuel ten, regardless of h.
  Change B to width `6+h` and m zero. Comparison still returns
  false at ten. Admission declines at `9+h` and rejects at `10+h`.
  At h equal to eight this gives a gap from ten to eighteen.

Thus charging the entire unvisited subtree can overestimate the
threshold by an unbounded amount. Dropping its contribution to the
header guard can underestimate it by an unbounded amount too.

## Preparation and scope

[DomainTreePrepare.semantic](DomainTreePrepare.v) classifies the
sweep comparison on these pairs. Zero sweeps always fail. Any
positive number succeeds exactly when all selectors match. For
every positive sweep budget and public fuel `n+2`, `exact` proves
that resumed preparation succeeds with an output iff public
admission accepts that output. The algorithm is unchanged, so
[ResumeBatch.improves](ResumeBatch.v) still retains previous
positive predictions at identical budgets. The `extension` theorem
gives public batch success, chunks, a certified history of length
ten, rebuild, correspondence and soundness. These are results for
the specified declarations in the LeanPort model. They leave general
admission and the full port open.

## Independent finite check

Run `node indexed/domain.mjs --check` from the Lean4Lean directory.
The [experiment](domain.mjs) takes the delayed trial costs as inputs
to a small fuel model. It compares recursive budget consumption and
an explicit universe spine with a flat prefix calculation. It does
not run the checker or verify the underlying leaf costs. Over all
ordered binary trees with one through five leaves labelled from six
trials, 2,300,079 tree and fuel combinations covered 115,818 trees.
The guard raised 3,173 thresholds. All 82,436 repeat observations
with the same crossed prefix and final sum agreed. For 57 distinct
crossed prefixes the threshold varied when the final sum could
change. These counts are experimental evidence only.

## Next test

Make a later domain use an earlier argument. Start with
`∀ (P : Prop) (Q : P → Prop) (x : P), Q x → A` and place a beta
wrapper around one spelling of `Q x`. Check the open application in
the context extended by the source domain and compare its actual
fuel threshold with the leaf formula above. Include a crossed final
trial and an exhausted guard. The first missing step is an exact
comparison for the neutral head applied to a bound variable.
