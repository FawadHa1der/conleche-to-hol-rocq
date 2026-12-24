# Which programs run, typecheck and survive admission?

The three questions have different answers even for an identity
applied to itself. The definitions below refer to the pinned
[LeanPort source](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
The [replay instructions](REPLAY.md) cover all the proofs here.

## From arbitrary arrow trees to public whnf

Give each binder of a scoped untyped lambda term its own binary arrow
tree. Independently choose the desired result tree. Interpret the leaves
by readable expressions in the surrounding context. They may refer to
local variables. [ArrowReader](ArrowReader.v) lifts the leaves under
new binders, emits LeanPort expressions and proves that reading them
recovers the labelled translation. Substitution commutes with emission.
The checker's simultaneous substitution down a lambda prefix contracts
a nonempty sequence of ordinary weak-head beta steps.

[ArrowMachine](ArrowMachine.v) proves the following for **public**
`whnf`, in any executable environment. The term must be scoped in
the specified slots, each bound by an assumption, and the leaves
must read at that depth.

* `halting` and `runs_out` say that some fuel returns a result exactly
  when the erased source reaches weak-head normal form. Divergence
  means `Decline OutOfFuel` at every fuel.
* `result_image` identifies the actual output as the emission of a
  reachable labelled normal form. In `project_result`, existence of
  fuel and a returned expression reading as y is equivalent to
  declarative `VWHRedS` to y together with `VWHNF` of y. This pure
  fragment needs no relation between the two global environments.
* `budget` gives success at every fuel ≥ n+2 for n ordinary steps to
  normal form. The bound is sharp for n nested identities around an
  applied variable. Conversely, `Batched.compressed` takes just 2
  fuel on a closed family with arbitrarily many steps. Fuel cannot
  be recovered by counting source steps alone.
* `slot_control` binds the variable to a looping definition instead
  of an assumption. Now even a source variable can run out of fuel
  forever. This is a raw execution control without a typing premise.
* `no_classifier` transfers the earlier diagonal argument to machine
  success. It excludes closed source classifiers with the stated
  Scott-encoded branch behavior on self-inputs.

For typing, assume a well-formed declarative environment satisfying
[the generic identity test](GenericProgram.v). Read a valid context,
take the program variables from proof slots and require every leaf
to denote a proposition. Then `typed_outputs` proves that the input
and every successful result read at **any requested tree type**.
Conversely `ArrowReader.readable_iff` recovers the identity test from
universal typing of readable inputs. The [finite recursor theorem](COMPOSITION.md)
decides this property within its family. These typing judgments use
`VHasType`. They make no promise that `infer` accepts the program.

## A control with the same erasure and reduct

Let all leaves be ⊥ = Π X : Prop, X and let I(A) be λ x : A, x.
[ArrowControl.decide_application](ArrowControl.v) gives an exact
criterion in every well-formed environment with `DefEqInjectivity`
and every valid context.

    I(A) I(B) has some type  ⇔  A has the shape B → B.

Thus I(A) I(A) has no type for any finite tree A. Yet the identical
reader output and its reduct have every such tree type and are
definitionally equal there in the declarative two-recursor example
`MultiExample.both`. That history fails executable admission.

In the empty environment and in the generated small block the
following results hold at every fuel from the displayed threshold.
Below each threshold the operation declines for lack of fuel.

| Operation | I(⊥) I(⊥) | I(⊥ → ⊥) I(⊥) |
|---|---|---|
| whnf | I(⊥) from 2 | I(⊥) from 2 |
| infer | TypeMismatch from 6 | ⊥ → ⊥ from 2 |
| defeq against I(⊥) | false from 6 | true from 3 |
| check_defeq against I(⊥) | TypeMismatch from 6 | success from 3 |

Only the outer binder changed. The raw comparison on the ill-typed
input exits through the proof-irrelevance shortcut. Its unchecked
inference assigns the two sides different types before reduction
(`type_only`, `early_exit`). This is a reason to track the checked
comparison separately.

## Admission and both open branches

Fix the one-parameter family B and both nullary constructors of
[the shared-universe block](LIMIT.md). [MultiGate](MultiGate.v)
projects every valid list of the named recursors in our encoding
to its declarative signatures and rules. For any prior executable
environment, `admitted_iff` proves exact success within this encoding.
The generated names must be fresh, fuel must be at least 2 and the
list must consist of the single canonical recursor with literal
level zero. The output is the generated small block followed by
the prior environment.

On an empty prefix all valid lists pass preparation. Below 2 fuel
they decline. At sufficient fuel every nonmatching list fails member
verification with `MalformedDeclaration`, including both example
pairs. Even a nonliteral level equivalent to zero is rejected though
`conservative_rejection` proves declarative injectivity in this case.

[DualPrefix.bridge](DualPrefix.v) goes beyond the encoded list for
the same family and constructors. For **any successful proposal list**,
an injective declarative history with the same name domain as the
prior executable environment extends by the projected generated
declaration. It preserves injectivity and the name agreement. Both
matching open branch calls at the parameter have the expected
declarative equality and executable reduction, inference and checked
comparison. The prefix hypothesis does not assert correspondence
of the bodies of arbitrary prior declarations.

Now vary the constructor b and explicit selector i independently.
In the generated small history over the empty prefix, for any
well-scoped level u, [DualReader.type_exact](DualReader.v) proves

    the open call has some type  ⇔  b = i or u is equivalent to zero.

The motive and two branches are local assumptions. [DualOpen](DualOpen.v)
and [DualChecks.admitted_exact](DualChecks.v) connect these calls to
the executable for five universe expressions, both constructors,
both indices and every fuel after admission. Checked comparison with
the selected branch succeeds exactly when the reader, context,
reduction, inference and declarative equality **at the returned type**
agree as specified in `agreement`.

All these calls reduce to the constructor's branch from fuel 3.
Matching calls infer from 2 and pass checked comparison from 3.
For crossed calls the two operations share the following thresholds.
Below the threshold each declines.

| Written level | First decisive fuel | Crossed result |
|---|---:|---|
| parameter u | 7 | TypeMismatch |
| 0 | 7 | success |
| 1 | 8 | TypeMismatch |
| imax (u+1) u | 9 | TypeMismatch |
| imax (u+1) 0 | 7 | success |

The executable table is finite in level syntax. The declarative
criterion quantifies over all well-scoped levels. A general comparison
theorem and a correspondence for the full declaration stream remain
open.
