# How much fuel does it take to compose equality checks?

LeanPort can accept t against u and u against v at the same fuel,
yet exhaust that fuel comparing t directly with v. In the
[ordinary arrow fragment](ATOM.md) of public `check_defeq`,
**two extra fuel units always suffice**, even for an arbitrarily
long path. At unchanged fuel, two calls through a suitable
intermediate program suffice to realize every path.

## A closed example at fuel three

Let A be the proposition labelling a single atom and T = A → A → A.
Take the selectors t = λx:A. λy:A. y and v = λx:A. λy:A. x.
Put u = (λw:T. w) t. In [the seven-action environment](BodyChecks.v)
the evaluator returns t from u at fuel two.

| Checked comparison | Fuel 3 | Fuel 4 | Fuel 5 |
|---|---|---|---|
| t with u | accepts | accepts | accepts |
| u with v | accepts | accepts | accepts |
| t with v | times out | times out | accepts |

The two selectors force the checker to descend through two lambdas
and then compare different slots. Putting an application on one
side lets proof irrelevance finish the comparison at the outer
type. [FlipClosed](FlipClosed.v) extends the example to every
f ≥ 3. Adding f−3 inner binders gives two successes at f and
a direct call that times out at f and f+1 and accepts at f+2.
[FlipSharp](FlipSharp.v) gives an open version with a third slot.

## Exactly which calls compose?

Fix the atom labelling and assumption context throughout. Write
`t ~ u` at fuel f when public checked equality accepts. By
[FlipCost](FlipCost.v) and [FlipPublic](FlipPublic.v) this is symmetric.
If it holds at any fuel, reversing the arguments preserves the entire
answer at every fuel. Rejections can still be asymmetric outside
that domain. For [two slots typed by an atom and a right comb of
depth 12](ATOM.md), reversal changes the mismatch threshold from 3 to 14.

At f ≤ 2, success forces literally identical emitted expressions,
so transitivity holds in every context. [FlipBoundary](FlipBoundary.v)
proves this is the exact range even in the empty context.

A path contains **at least one call**. Its cost is the largest fuel
used on an edge. [FlipTariff.target](FlipTariff.v) computes the least
possible cost K(t,u) without searching over intermediate programs.
It returns `None` exactly when source inference fails for either
endpoint or their labelled types differ.

For a common type A, take I(t) and I(u) from [source inference](ATOM.md).
Let C(A) be the cost of comparing A with itself as a type, R(A) its
rightmost edge depth and F(A) = 1 + max(2, R(A), C(A)). Compute
the following quantity D(t,u,A) on the common lambda prefix.

* If the 256-node alpha test succeeds, return 1.
* For lambdas with bodies s and r and A = X → Y, return
  min(F(A), 1 + max(C(X), D(s,r,Y))).
* Otherwise return F(A).

Then K(t,u) = max(I(t), I(u), C(A), D(t,u,A)).
[FlipOptimal](FlipOptimal.v) proves symmetry and the strong
triangle inequality K(t,v) ≤ max(K(t,u), K(u,v)) whenever both
right-hand costs exist. K(t,t) can be positive.

## Realizing the minimum

[FlipRoute](FlipRoute.v) allows the proof-irrelevance cost F(A)
at any common lambda prefix. [FlipBridge](FlipBridge.v) realizes
this option by inserting the identity application at that depth
in the first program. [FlipClosure](FlipClosure.v) proves that
one intermediate suffices. If direct comparison fails at the
chosen fuel, that intermediate contracts to the first endpoint
in one source beta step, possibly under lambdas.

Using [FlipCap](FlipCap.v) and [FlipChain](FlipChain.v), the closure
proof places the direct threshold between K and K+2. Both extra
units can be necessary even for t compared with itself. For every
f ≥ 3, [FlipDiagonal](FlipDiagonal.v) uses 22 nested identity
applications under f−1 lambdas. The body exceeds the alpha budget.
A round trip succeeds at f, but direct reflexivity first succeeds
at f+2. [FlipBind](FlipBind.v) and
[FlipDepth](FlipDepth.v) give a different obstruction. At fuel n+3
there are closed endpoints for which **every** successful first
call needs a partner with at least n leading lambdas. A partner
with exactly n exists.

## Changing environments along the path

[HorizonPath](HorizonPath.v) allows each edge its own environment e
and fuel k ≤ f, provided `find_decl LimitDecl.nameB e = Some LimitGate.indB`.
The least cost stays K. The direct call succeeds at f+2 in every
such environment. The same intermediate works at f for any two
such environments. This uses [executable transport](HorizonPublic.v).
The declarative equality theorem additionally assumes a certified,
chunked history containing `LimitGate.small`. Universal typing and
admission of such histories remain separate questions.

## Finite controls

`node indexed/flip.mjs --check` inspected 372,724 ordered pairs in
2,936 finite graphs. Of 206,234 constructed two-call witnesses,
184 joined endpoints disconnected in the sampled graphs.
Direct comparison needed one extra unit in 7,506 cases and two
in 6,050. The `--emit` option generates 183 checked equality calls
and six weak-head calls in [the direct controls](flip.mjs).
These experiments are separate from the [proof replays](REPLAY.md).
