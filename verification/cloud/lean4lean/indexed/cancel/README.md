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

## When one constructor test is complete

Write R M f for a recursor F applied to its motive and its branch,
waiting for a major argument. A *waiting* function is definitionally
equal to some R M f in the indicated context. A probe of x evaluates
x (C p) under a **fresh field** p : Prop. Neither p nor C p is closed.

* [Motive.motives](Motive.v) starts with just the two typings at a
  common type for R M f and R N g. The product result types expose
  M b and N b. Product cancellation, function eta and sort uniqueness
  recover equality of the motives and equivalence of the levels.
* [Field.probe_exact and minor_exact](Field.v) show that the two
  recursors are equal exactly when their probes agree, or equivalently
  when their branches agree. Iota and function eta at p recover the
  branch equation. The probe equivalence extends to any two waiting
  functions at the same dependent product over B.
* [ProbeCut.field_cut](ProbeCut.v) and [Field.waiting_lambda](Field.v)
  cancel the unused binder for independently typed closed waiting pairs
  when the left constructor application is visible in the larger
  context or its result type is proof-valued in the smaller context.
  This includes [the actual dependent section](OneSide.v) against any
  waiting peer at its type.
* [OneSide.one_side_fails](OneSide.v) compares the actual type observer
  D with the constant function returning Sort 2. They agree on the
  fresh constructor but are unequal as functions. Only D is waiting.
  The underlying separation works at every well-formed universe label.

## Repairing the submitted program

For M : B → Sort u, consider the following program transformation.

```text
P x = F.{u} M (λ p : Prop, x (C p))
```

[Projector](Projector.v) proves that on typed sections of M, P is
idempotent up to definitional equality. Its fixed points are exactly
the waiting sections. P x and P y are definitionally equal iff the
probes of x and y agree.

[Repair.local_exact](Repair.v) goes further. Given raw x, the judgment
p : Prop ⊢ x (C p) : M (C p) holds iff some well-typed section agrees
with x on this probe. It also holds iff P x has the desired section
type. P x is then the unique **waiting** such section up to definitional
equality. These statements allow additional well-formed ambient contexts.

[Repair.submitted_repair](Repair.v) applies this to the exact submitted
value and family. The original lacks the requested dependent type, its
local check succeeds, and its repair is definitionally equal at the
requested type to the independently written section from Example.
The construction changes the submitted program. It does not change
the checker or repair an existing history in place.

## Two public submissions, one rebuilt environment

[Public.same_header](Public.v) runs the original checker on the two
bodies, starting each time from the same generated table. The fuel is
12 in both runs. The name, opaque kind and requested dependent type
are identical. One body is the original proposal. The other is the
surface expression for P x, with the original proposal still present
in the branch. Both requests are accepted. The new row reads back as
the exact expression from Repair. Exactly the second history is
declaratively well formed.

[Public.one_environment](Public.v) proves both outputs rebuild to
the very same semantic environment and satisfy the project's
correspondence relation with it. The scanner reads opaque bodies but
[installation](../PrefixMatchReplay.v) adds no equation for them.
Consequently [Public.no_environment_test](Public.v) rules out **any**
predicate of the reconstructed environment alone deciding realizability
for all readable successful single admissions from reachable realizable
tables. The obstruction is loss of information at installation.
It applies even to predicates that need not be computable.

[Public.future_pair](Public.v) preserves this distinction under identical
further ordinary rows whenever the extended repaired history is realizable.
This concerns replay of the same rows. The theorem does not assert that
future checker calls on different concrete tables return identical answers.

[Public.conditional_certification](Public.v) records exactly what would
follow if the open injectivity field holds. The repaired output would
be certifiable and the original output would still fail even realizability.
This would refute Gap.preserves. The hypothesis is still open.

## Why removal of the binder is still open

[Carrier.carry_exact](Carrier.v) shows that even waiting recursors with
constant motive and constant method can encode arbitrary closed, typed
payloads. Apply at C (Π P : Prop, P) and take an iota step and a beta
step to retrieve a payload. Only the proposition is passed as a field.
No proof of it is needed. [Carrier.carrier_iff](Carrier.v) makes removal
of the binder even for these pairs equivalent to full injectivity for
the singleton. Recovering branch equality in the large context cannot
by itself justify removal.

A next target is a genuine equality at a fresh B variable between one
waiting function and an arbitrary peer, under the extra assumption.
Seek a witness that the peer is fixed by P in the smaller context.
Agreement on constructors alone cannot be that witness. A second target
is an induction producing finite comparison trees for nested eliminators
on a variable. Ensure any descent into a branch decreases a justified
measure, since a constant method can hide an arbitrary payload. Avoid
confluence lemmas that already require the missing injectivity record.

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
The third command runs negative controls against in-memory copies of the
archive, including a missing kernel check of the impossibility theorem.
The final two commands require new output paths. A verified existing
Reach build can be reused by running only the final build command.

```sh
python3 -B indexed/cancel/replay.py
python3 -B indexed/cancel/replay.py --lean-root "$LEAN_ROOT"
python3 -B indexed/cancel/test_replay.py
source ../activate-linux.sh
python3 -B indexed/reach/replay.py --lean-root "$LEAN_ROOT" --build "$REACH_BUILD" --jobs 4
python3 -B indexed/cancel/replay.py --lean-root "$LEAN_ROOT" \
  --parent-build "$REACH_BUILD" --build "$CANCEL_BUILD"
```

The [v6 archive](../../../evidence/lean4lean-cancel-v6.json.xz) verifies
247 parent object hashes and records 37 freshly compiled modules, 400
closed queries and the recursive check of 451 libraries. No axioms,
type-in-type, unsafe recursive definitions or assumed positivity were
reported. The first five archives remain at commits a4eb10c4b, bad5b2ed0,
97c87e5d2, 305e46c43 and 56d28debe with their corresponding source
snapshots. The independent 195-target audit is paused.
Keep `full_port_complete=false` and `proof_acceptance=false`.
