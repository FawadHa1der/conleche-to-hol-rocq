# Dependent observers and Lean4Lean injectivity

This branch studies the four fields of [DefEqInjectivity](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/PatternConfluence.v#L650-L673)
in the pinned Rocq port. The initial target is `venv_empty`. Arbitrary well-formed
environments can add equations contradicting head separation, as shown in
[InjectivityPreservation](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/InjectivityPreservation.v#L42-L68).
This work is separate from the paused con-leche and con-agua release audits.

## First reductions

* [StrengthReduction](StrengthReduction.v) characterizes the entire fourth field by
  conservativity of adding a single oldest variable of type `Π X : Sort u, X`
  for scoped endpoints. The proof simulates an arbitrary insertion by applying
  that variable to the inserted type. Removing this last assumption remains open.
* [StratChain](StratChain.v) maps equality of types at any sort to equality
  of `Π _ : T, ⊥` at literal Prop. This lets two conversions at different
  universe levels compose before cancellation. The uniqueness theorem here
  **requires** cancellation and sort injectivity.
* [Nest](Nest.v) gives actual typing and congruence proofs for nested products
  with de Bruijn variables. Variables used as types must have a sort in the
  original context. Their observation uses independent proposition probes.

## Replaying the research branch

The [manifest](pins.json) extends the [previous comparison](../README.md).
Run from this repository's root, with a checkout of the LeanPort repository at
the pinned revision, the pinned Linux toolchain and an unused build path.

```sh
python3 -B verification/cloud/lean4lean/dependent/check.py /path/to/lean4lean-to-rocq-hol /path/to/new-build
```

The driver checks source hashes, runs supervised compiles and assumption
queries and recursively checks all modules. A closed proof of an implication
does not supply the antecedent. No imported kernel file is modified.

## Sort fields and product depth

[EquationsFields](EquationsFields.v) proves fields one and three in the empty
environment given a ConLeche `SetTheory` instance. No restriction to consistent
contexts is necessary. [Pointed codes](EquationsCodes.v) store a chosen element
of every carrier, letting [soundness](EquationsEval.v) test judgments under
arbitrary well-formed contexts. The model intentionally supports an inhabitant
of bottom. It is useful for distinguishing syntax and cannot establish consistency.
[StratReduction](StratReduction.v) shows how plain cancellation at sorts plus
sort injectivity recovers the full depth-sensitive second field. Cancellation
is a hypothesis of this result.

[NestModel](NestModel.v) and [NestProbes](NestProbes.v) give an exact observation
criterion on the variable and product fragment, with an optimal nonempty family
of binary probes that identifies the free indices. This count is per universe
valuation. It excludes the bound-variable valuations inside product observations.

## Two closed tests

[TwoTests](TwoTests.v) combines [StratClosed](StratClosed.v) and
[StrengthClosed](StrengthClosed.v). Given a `SetTheory` instance,
`DefEqInjectivity venv_empty` is **equivalent** to the conjunction below.
The same conjunction characterizes injectivity for every `VEnvPureWF`
environment, by LeanPort's preservation theorem.

1. For equality at literal Prop of two closed types
   `Π Γ, Π _ : (Π x : A, B), ⊥` and `Π Γ, Π _ : (Π x : A', B'), ⊥`,
   recover typed domain and body equalities in the open contexts.
2. For closed terms `x,y` with equal constant lambdas over
   `Π X : Sort u, X`, recover an equality of `x,y` in the empty context.
   No prior typing of the bodies in the empty context is required.

Both tests still quantify over universe parameters. Pointwise semantic equality
alone does not return a LeanPort typing derivation.

[TraceBoundary](TraceBoundary.v) proves that the pinned declarative
`VEnvTraceWF` condition admits exactly the same environments as `VEnvWF`.
One declaration suffices to contradict separation. Keep the port's Eq block and
prepend an unrelated equation to its list of iota rules. The current declarative
condition tests both sides for typing and closure. It does not tie the added
equation to a recursor. This example concerns that specific relation in the
Rocq port. It makes no assertion of acceptance by the executable Lean kernel.

[NestTransfer](NestTransfer.v) and [NestKernel](NestKernel.v) connect the
transformed and original type expressions directly through ConLeche judgments.

## Removing the model hypothesis

[Residual](Residual.v) proves both two-test equivalences **without any model
hypothesis**. [SepFields](SepFields.v) gives exactly the first and third
fields in the empty environment. The [machine](SepMachine.v) fills any
well-formed context with default values. A [partial equivalence relation](SepCode.v)
at each universe rank relates computations. [Products](SepProduct.v) into
Prop use the indiscrete relation, so classifying them can sample the fibre at
one distinguished point. This avoids descending into arbitrarily large domain
universes. [Soundness](SepSound.v) covers the full strong judgments.

[PullFields](PullFields.v) extends the sort results to pure environments and
certain declaration traces, including an Eq and quotient example.
[StrengthGuards](StrengthGuards.v) gives another equivalence whose conclusions
as well as premises use only empty term contexts.

## Arbitrary dependent fibres

[EquationsReflection](EquationsReflection.v) proves a different statement.
Given a `SetTheory` instance, arbitrary definitionally equal products in
the empty environment have equal interpreted domains and pointwise equal
interpreted fibres for **every** valuation in the pointed model. The key
is to fix a base evaluation, then quantify over a second layer of tests
on the domain and graph of the fibre codes. [EquationsDisplay](EquationsDisplay.v)
and [EquationsLifting](EquationsLifting.v) show why a test can vary without
perturbing the input it inspects. Even impredicative products work. The
conclusion here is semantic. Product cancellation in [Residual](Residual.v)
requires actual LeanPort equalities.

## What the depth and context conditions buy

* [DepthForcesSorts](DepthForcesSorts.v) shows that field two alone forces
  field one for every `VEnvWF` environment. Two depth-one derivations for
  `Π _:Prop, Sort u` and `Π _:Prop, Sort v` force the two result universes
  to agree. Ordinary product cancellation plus sort injectivity is equivalent
  to the depth-sensitive field.
* [StratEndpoints](StratEndpoints.v) puts even the reverse weakening test
  into a closed proposition. It uses `Π z:⊥ᵤ, Π P:T z → Prop, P x`. Here
  the hidden type may still depend on the absurd assumption. The argument
  must be recovered back in the empty context.
* [NestFields](NestFields.v) recovers the exact depths on the nested
  fragment and proves weakening in both directions given original `nWF`
  witnesses. [NestReflect](NestReflect.v) proves structural matching
  equivalent to LeanPort equality for those endpoints under `SetTheory`.
  No restriction on intermediate expressions in an equality is imposed.
* [TraceCollapse](TraceCollapse.v) shows how a single extra polymorphic
  equation between products with identical domains can collapse judgmental
  equality via proof irrelevance. Its premise is absent from `venv_empty`.

## Syntactic injectivity by varying a predicate on syntax

[ThreeFields](ThreeFields.v) combines [EquationsCancel](EquationsCancel.v)
with the depth reconstruction. Given a set hierarchy and informative excluded
middle for syntax decoding, this gives three full fields for `venv_empty`
and uniqueness of types up to sorted equality. It leaves exactly
`constant_bottom_faithful`. Unlike the first two-layer model, the fibres
of [this construction](EquationsSyntax.v) are indexed by actual typed terms.
A test sees the domain and the open codomain themselves after substitution.
[StratProbe](StratProbe.v) shows that one may use membership in the
congruence class of the pair as the test. [EquationsFundamental](EquationsFundamental.v)
proves invariance under every constructor of strong equality. The critical
instantiation is the identity substitution.

[PointSort](PointSort.v), [SubjectHeads](SubjectHeads.v) and
[StratWhnf](StratWhnf.v) separately prove weak-head exposure and the
proof-or-computation dichotomy without either premise.

## Removing both premises from product cancellation

[EmptyKernel](EmptyKernel.v) derives the first three fields and
`empty_unique` with **no model or decision premise**.
[SepSite](SepSite.v) fixes a target context. Its relation records how
corresponding product heads must be related in that context and under the
domain. This is an invariant to be proved. [SepWorldPi](SepWorldPi.v) checks
product formation, [SepInterpret](SepInterpret.v) handles all strong equality
rules, and [SepCancel](SepCancel.v) constructs the identity valuation using
stuck variables. Reading its result on explicit product heads yields both
LeanPort judgments. Universe rank uniqueness for types is proved first by a
separate, simpler semantics. This ordering avoids assuming type uniqueness
in the proof of product cancellation.

[RecoverCut](RecoverCut.v) reconstructs typing of the smaller context and
endpoints from conversion reflection at already well-typed endpoints.
The application case recovers the function's product shape by weak-head
reduction before checking the argument. Thus `empty_only_typed` isolates
the remaining conversion problem at a common type.
