# How the four fields fit together

[Result and scope](README.md) · [Final proof](Injectivity.v) ·
[Standalone replay](core/README.md) · [Applications](APPLICATIONS.md)

The problem is circular if approached by ordinary typing inversion alone.
An application can have many apparent function types because of conversion.
Comparing two such typings needs equality of the domains and fibres.
Recovering that equality by normalizing both sides typically uses uniqueness
of typing or a conversion theorem. The following order avoids these cycles.

```text
rank and head separation
  → uniqueness of the sort of a type
  → typed observation of dependent products
  → uniqueness of typing and recovery of depths
  → finite normalization and inversion of neutral applications
  → comparison trees and transport under thinning
  → recovery of endpoints and context
  → DefEqInjectivity venv_empty
  → preservation for pure global extensions
```

Here Γ ⊢ x ≡ y : T abbreviates LeanPort's `VIsDefEq`. The universe
parameter count and environment are held fixed. `VIsDefEqU` existentially
hides T. `SortedEq` restricts that existential to literal sorts. The
distinction is important whenever two conversions are composed.

## 1. Fill any context to read universe levels

[SepMachine](SepMachine.v) reserves two forms of a constant unavailable
in the empty source environment as instructions in an auxiliary machine.
For a type A the operation `point A` gives a default. Applied to a sort
it produces an atom. Applied to a product it builds a section that
computes by returning a point of the instantiated fibre.

[SepCode](SepCode.v) interprets a type at a numerical rank by a partial
equivalence relation on machine terms. The relation respects weak-head
observations. The rank for a sort is one above the rank it classifies,
so the interpretation of lower universes can be supplied as a table.
Each code relates its default to itself. This is how the model can test
judgments even in an inconsistent open context. It deliberately cannot
be used to prove consistency.

A product with a positive-rank fibre compares functions at all related
arguments. A product landing in Prop relates all proofs. In that case
the code needs only the rank-zero fibre over `point A`. It need not
recurse into a domain of arbitrarily high rank. The point is also present
in the domain relation of a computational product, so a rival code
cannot give the very same product conflicting ranks.

[Soundness](SepSound.v) interprets the strong judgments. Vary the
universe assignment while filling the context with defaults. Comparing
literal sort heads now gives equality at each assignment, and a sort
cannot have a product head ([SepFields](SepFields.v)). The same type A
typed at two sorts has the same numerical rank in both interpretations
([StratUnique](StratUnique.v)). This last fact only concerns the sorts
of a *type*. We still need to establish uniqueness for arbitrary terms.

## 2. Observe the open fibre in syntax

The first model forgets too much to return a source equality. Consider
`Π x : A, B(x)`. Evaluating at a closed argument would require inhabiting
A, and evaluating at a machine point would leave the source calculus.
Use a second interpretation relative to a fixed well-formed target Γ.

[`leads`](SepSite.v) observes a product head on one side, finds a
product on the other, and records precisely the following information.

```text
P ⇓ Π x : A, B       Q ⇓ Π x : C, D
Γ ⊢ A ≡ C : Sort u   Γ, x : A ⊢ B ≡ D : Sort v
```

The relation `tracks` requires the observation both ways, agreement on
absence of a head, and agreement of tags. To compose observations, first
transport an equality under C to one under A, then compose the typed
equalities at aligned sorts by step 1. The rank of a fibre is supported
by a typing under the binder. No element of A in Γ is needed.

Why is it legitimate to ask for component equalities inside a model of
the equality relation? [SepWorld](SepWorld.v) tests a function only on
arguments that satisfy the candidate relation **and** have a source
equality at the domain. Thus dependent instantiation has an actual
substitution proof. Neutral variables provide the identity substitution.
[SepInterpret](SepInterpret.v) establishes the invariant by induction on
the strong derivation. In the product congruence case the input derivation
already relates the corresponding components. Transitivity uses the
composition lemma above. Proof irrelevance concerns inhabitants of
propositions, while the head test concerns types.

[SepCancel](SepCancel.v) specializes soundness to the identity and reads
off the components of literal products. The theorem `empty_sorted_pi`
has no normalization, confluence, set model or injectivity premise.

## 3. Use impredicativity to compare conversions at different levels

[StratChain](StratChain.v) gives a reusable argument even outside the
empty environment. If A ≡ B at one sort and B ≡ C at another, map each
type T to `Π _ : T, ⊥`. Both equations now hold at literal Prop, since
`imax(u,0) = 0`. Transitivity followed by domain cancellation gives
A ≡ C at some sort. This permits an induction on typing without assuming
that every change of universe has already been aligned.

With sort injection and sorted product cancellation, `strat_unique`
recovers equality of the types of one term. [StratReduction](StratReduction.v)
then returns the precise `VHasTypeStratified` witnesses demanded by the
record. Inverting a product of depth `S k` gives components of depth k.
Changing the sort annotation costs one conversion layer. Pay this cost
independently on each side, preserving both supplied depths n and n′.

The depths carry mathematical information. For any `VEnvWF`,
[`depth_pi_exact`](DepthForcesSorts.v) equates the stratified field to
ordinary product cancellation **together with** sort injectivity.
Depth-one products `Π _ : Prop, Sort u` force agreement of the universe
labels on their bodies. Thus field two already implies field one.

## 4. Build finite comparisons before deleting variables

A reverse weakening proof cannot substitute an arbitrary value for a
discarded assumption. It might assert bottom. A derivation can also
mention the variable in its intermediate types even when neither endpoint
mentions it.

[StrengthNorm](StrengthNorm.v) defines a finite hereditary weak-head
observation. Typed proofs can stop immediately. Products and lambdas
continue under their binders, and variable-headed application spines
continue into their arguments. This gives no strong normalization
claim for all reduction sequences.

[EquationsNorm](EquationsNorm.v) assigns a unary computability predicate
at a level evaluated with every parameter set to one. Zero at that
assignment implies zero everywhere for scoped levels
([StratPositive](StratPositive.v)). This choice detects precisely when
a proof leaf is available. At positive products, the domain predicates R
are supplied for every future context extension. An argument must remain
in R under each extension. Its result is tested locally. This formulation
keeps the inductive code strictly positive. [Coherence](SepCoherence.v)
and [StratKArg](StratKArg.v) align different choices of R.
[StratFundamental](StratFundamental.v) proves computability under typed
substitutions and reflects a fresh variable to extend one under a binder.

A neutral spine consists of a variable and its sequence of arguments.
[NestInversion](NestInversion.v) observes it at an atomic result type.
[SubjectSpine](SubjectSpine.v) handles function types by applying at
fresh variables. It deliberately leaves the argument equalities in
the enlarged context. Removing those variables now would use the very
theorem being proved.

[StrengthPairs](StrengthPairs.v) constructs a finite comparison tree.
The [weights](StrengthBounds.v) are 2n for a term of depth n and 2n+1
for a spine whose arguments have bound n. In an η step extending a bare
variable costs at most one, while removing the opposite lambda saves two.
This gives strict descent even for a lambda compared with a neutral.

## 5. Read a comparison backwards along an insertion

[ReadTree](ReadTree.v) transports the tree along a thinning of contexts.
At first require that the smaller endpoints already have a common type.
For spines the induction hypothesis instead accepts individual typing
witnesses. [ReadSpine](ReadSpine.v) starts at the common variable and
uses the recovered function equality and product cancellation to align
each new argument type. Composing two thinnings skips the temporary
prefix from step 4. This proves `DownAt` without assuming that arbitrary
equalities can already be moved down.

[RecoverTyping](RecoverTyping.v) specializes this to types.
[RecoverCut](RecoverCut.v) reconstructs typings structurally. In an
application the smaller function may have an inferred type with no
visible product head. [SubjectRename](SubjectRename.v) reflects
weak-head exposure through the renaming. Once that product is found,
cancellation in the larger context and downward comparison of the
types let us check the smaller argument. The same reconstruction
recovers well-formedness of the smaller context itself.

[EmptyKernel](EmptyKernel.v) packages the reduction to `DownAt`.
[Injectivity](Injectivity.v) supplies it from the comparison trees and
applies LeanPort's own pure preservation theorem. This is the point
where the fourth field is discharged without smaller-context premises.

## Alternative tests and limits

[StrengthReduction](StrengthReduction.v) proves that one oldest
assumption `z : Π X : Sort u, X` suffices to simulate arbitrary context
insertions. Apply z to each missing type. [StrengthClosed](StrengthClosed.v)
reduces the remaining question to equality of constant lambdas over
that type with closed bodies. [StrengthGuards](StrengthGuards.v) gives
a version of the entire record stated with empty term contexts. The
quantifiers over universe parameters and raw expressions remain.

The inverse implication between the fields fails in an instructive way.
[CollapseExact](CollapseExact.v) exhibits a one-declaration environment
where reverse weakening holds but all three inversion properties fail.
Here equality merely tests variable scope, levels and constant lookup
with the correct arity. These checks survive renaming, even though all
type distinctions have disappeared. Weakening by itself is therefore
a poor test of a proposed declaration policy.
