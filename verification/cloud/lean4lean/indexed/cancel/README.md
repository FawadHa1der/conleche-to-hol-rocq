# Closed tests and a fresh variable

[Read the illustrated article](https://fawadha1der.github.io/conleche-to-hol-rocq/discoveries/)
or start with [Reach](../reach/README.md) for the generated declaration and
the exact ordinary admission question. All claims below concern the pinned
LeanPort rules and this project's history reader. The starting theory is
`Reach.Positive.model`, with B, its constructor C and eliminator F.

## A closed test cannot replace a generic argument

[Canonical.closed_extensionality_fails](Canonical.v) gives two well-typed
closed functions B → B. One returns its argument, the other rebuilds the
argument from its field. Their applications are definitionally equal at
**every** well-typed closed B input. There is no definitional equality of
the functions at any common type. This concerns closed-argument testing,
not propositional function extensionality.

* [Canonical.closed_box](Canonical.v) proves every closed input of type B
  computes to C p, returning the field's typing and the typed equality.
  Closed well-formed types also expose a sort, B or a product. These are
  weak-head results, even with universe parameters.
* [Boundary](Boundary.v) proves exactness of the disputed type observation
  D x from the two-call checker experiment. At arity zero in a well-formed
  context and for x : B, the observation equals Sort 2 iff x equals its
  reconstruction iff x computes to a constructor. The new syntactic proof
  of the typing failure complements the earlier graph interpretation.
* [Example.section_type](Example.v) supplies a genuine term of the requested
  type Π b : B, D b. The outer elimination uses the dependent motive D.
  [Pointwise.agreement_exact](Pointwise.v) characterizes the arguments on
  which this program agrees with the submitted constant program. They are
  exactly the ones that compute to a constructor. Thus **each** closed
  application of the submitted function has the required result type,
  although the function lacks the required product type.

## What has been discharged

[Cancel.product_depth](Cancel.v) proves the full stratified dependent product
field including both depth bounds. There is no purity condition on either
component. [Rank](Rank.v) uses the interpretation in the empty theory only
for constraints that really do reflect, including sort labels. That
interpretation alone loses the distinction between C p and a generic B.

[Machine](Machine.v) records a weak head. [World](World.v) requires a typed
equality to accompany computation when changing an endpoint. In particular
a constructor observation carries its field and a judgmental equality of
the original term with its constructor form. [Constants.mem_F](Constants.v)
uses this evidence to move the result between dependent fibres. Only an
open target must reflect headless variables. This distinction gives the
closed canonicity result. [Sound](Sound.v) covers every strong equality
constructor, including level instances and the extra rule. Applying the
identity substitution lets [Cancel](Cancel.v) read the component equations
in their original contexts. None of this assumes inverse weakening.

## The remaining field

[Typed.typed_exact](Typed.v) proves an equivalence with the entire
`DefEqInjectivity` record in this theory. For each universe u, write
bottom(u) = Π X : Sort u, X. For x and y independently typed in the empty
term context at one T, it suffices to cancel the same unused lambda binder
of domain bottom(u) from equality at Π _ : bottom(u), T. The desired result
is x ≡ y at T. The upper equality derivation can use the binder even though
the bodies do not. The universal implication remains open.

* [Recover](Recover.v) reconstructs typing from transport of equality on
  already typed pairs. [Lift](Lift.v) and [Subject](Subject.v) expose the
  smaller function type without assuming inverse weakening.
* [Residual.tail_iff](Residual.v) restricts the test to pairs involving
  constants, equal at the translated type in the empty theory and equal
  in the sparse graph model at every assignment. It suffices to handle
  equalities persisting along a whole tail of ranks with one zero pattern.
* [Trees.transport](Trees.v) lowers finite comparison trees. [Steps](Steps.v)
  and [Compute](Compute.v) supply concrete beta and iota paths. Constructing
  a tree for every relevant equality would suffice. No such general
  existence claim is made here.
* [Visible.visible_lambda](Visible.v) needs a finite observation on only
  one side. [Example](Example.v) proves instances with arbitrarily nested
  elimination and products of unbounded length. The fields supplied to
  the constructor can themselves be arbitrary closed propositions.

## A two-variable formulation

[Frontier.functions_iff](Frontier.v) and [Fresh.fresh_iff](Fresh.v) narrow
the target further. It is enough to consider closed functions x and y
already typed at a literal Π a : A, D whose sort is not identically zero.
For every such pair, every well-formed universe u and every allowed arity,
the entire outstanding obligation is

```text
z : bottom(u), a : A  ⊢  x a ≡ y a : D(a)
------------------------------------------------
               a : A  ⊢  x a ≡ y a : D(a)
```

Here A is closed and D can mention a. The applications in the actual
code use de Bruijn lifting. It is only z that must be removed. The rule
is an open goal. The equivalence with injectivity is a checked theorem.

The case split in Frontier is useful for planning proof search. The
common closed type computes to a sort, B or a product. At B the field
comparison is a comparison of propositions. At a sort, canonicity of
types and cancellation by Visible leave literal products to consider.
At a product of identically zero sort, proof irrelevance applies. Finally
a pair of product types X,Y at Sort v can be carried by the functions
λ _ : Sort 1, X and λ _ : Sort 1, Y. Applying at Prop recovers the
original equality. This last encoding is why the function test alone
suffices. It is not an argument that every function can be tested on
closed inputs.

[Fresh.always_apart](Fresh.v) strengthens the closed test separation.
Even if one adds arbitrary well-formed assumptions, the two functions
remain definitionally distinct. In particular the counterexample to
testing all closed inputs does not refute the two-variable implication.
Proving or refuting that implication is still necessary for deciding
certification of this particular predecessor.

A promising next test is to compare two stuck recursors on a fresh
variable of type B. Try recovering comparisons of their arguments at
computational result types, with proof-valued results treated separately.
A reduction to closed inputs would lose precisely the distinction proved
in Canonical. Avoid using any general confluence result whose hypotheses
already include the missing injectivity record.

If the remaining field holds, [Gap.conditional](../reach/Gap.v) gives a
counterexample to preservation from reachable certified predecessors. If
the field fails, this specific predecessor cannot serve as that example.
The positive and negative alternatives for the general question are not
interchangeable.

## Reproduction

From `verification/cloud/lean4lean`, use the Lean4Lean repository at
`5aaf5789ca978a823f2bca76d8882281b61cdf79` as LEAN_ROOT and the Linux
Rocq 9.2 / OCaml 5.4.1 toolchain. The first command checks archived evidence
and local proof sources. The second also compares upstream sources.
The final two commands require new output paths. A verified existing
Reach build can be reused by running only the final build command.

```sh
python3 -B indexed/cancel/replay.py
python3 -B indexed/cancel/replay.py --lean-root "$LEAN_ROOT"
source ../activate-linux.sh
python3 -B indexed/reach/replay.py --lean-root "$LEAN_ROOT" --build "$REACH_BUILD" --jobs 4
python3 -B indexed/cancel/replay.py --lean-root "$LEAN_ROOT" \
  --parent-build "$REACH_BUILD" --build "$CANCEL_BUILD"
```

The [v4 archive](../../../evidence/lean4lean-cancel-v4.json.xz) verifies
247 parent object hashes and records 29 freshly compiled modules, 329
closed queries and the recursive check of 443 libraries. No axioms,
type-in-type, unsafe recursive definitions or assumed positivity were
reported. The v1, v2 and v3 archives remain at commits a4eb10c4b, bad5b2ed0
and 97c87e5d2
with their corresponding source snapshots. The independent 195-target
audit is paused. Keep `full_port_complete=false` and `proof_acceptance=false`.
