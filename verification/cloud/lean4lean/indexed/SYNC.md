# Two programs, one index obligation

A dual recursor receives an index and a major premise. The index can
be a program just as the major can. Give them different code and
independent delays. They can both choose left, or both choose right.
**Typing requires agreement. Public evaluation only forces the major.**

## Exact typing criterion

Use the certified seven-action history and an empty term context.
The universe count is arbitrary. Let v be successor zero. Keep the
same motive as in [DecisionTree](DECISION.md), so the type of each
minor is the fixed proposition `goal` up to conversion. Assume two
raw head-beta paths on executable syntax.

* The written index computes the projection P or Q at v.
* The major computes the corresponding kind of constructor L or R
  at v. Its choice is independent of the index.

Given successful reads of the four arguments,
[SyncTyping.raw_agreement](SyncTyping.v) gives a reading of the
complete call. **Existence of any declarative type** for this reading
is equivalent to the conjunction of four conditions.

1. The index reading has some type.
2. The major reading has some type.
3. The two choices agree.
4. Both branch readings have type `goal`.

The separate typing conditions matter. Beta reduction can discard an
ill-typed argument. Agreement of the final values alone cannot validate
the original programs. Nor is an untyped comparison of the caller's
public result sufficient.

The proof uses [active preservation](JointSafety.v) and type uniqueness
to recover the known type of each endpoint at the original program.
The type of the major must be B applied to the written index.
Transport along the index computation then identifies the major's
fibre. [Family cancellation](TwinHead.v) at positive rank separates
the two projections in the empty context. Conversely, agreement
permits a cast into the required fibre, after which `intro_node`
constructs a typing at `goal`. The direct telescope criterion `parts`
also holds in open well-formed contexts.

## Exact executable cost

[SyncRuntime.public](SyncRuntime.v) applies to an enclosing gate with
two arbitrary valid [decision trees](DECISION.md) as branches. Assume
the usual readable leaf assignment and local assumption slots. A
guard clock for a bare constructor, with callback threshold `1 + m`,
gives the exact answer at every fuel f.

* Below `2 + m` the call declines for lack of fuel.
* At or above that threshold the answer is the public response of
  the selected decision tree at fuel `f − 2`.

The public formula requires only that the index reads. No termination
premise is needed for that index. The core equation `run` permits
even an arbitrary expression there. The proof follows the concrete
recursor through `core_to_constructor`, checks the exact callback
threshold, and contracts the selected minor. It does not force the
index or the discarded child. A miss can retain the index in public
syntax, so this statement requires a hit.

For an initially typable gate in a well-formed context,
`SyncRuntime.active` gives the equivalence for each candidate result Y.
Some public run returns an expression reading as Y exactly when the
whole reading actively reduces to Y and Y is normal. This uses the
[absence of repairs for the typed child](DECISION-TYPING.md). It
covers either choice. It does not require the index to be a literal.

## A matched and a mismatched call at every pair of delays

[SyncSample](SyncSample.v) computes both choices with Church programs.
The index applies a selector to P and Q. The major applies another to
L and R with the corresponding constructor types on its binders.
Add k identities to the first program and j to the second. Both
programs are typed in isolation, including at unequal choices.

[SyncChoice](SyncChoice.v) uses two different weak-head normal forms
for the branches. Names below replace de Bruijn indices.

| Major | Returned syntax |
|---|---|
| L | λx. x |
| R | λx. (λy. y) x |

Both have the same type with domain `strat_bottom`. They are different
syntax. The example makes no claim of inequivalence under full beta
conversion. `cost` proves the exact public threshold **3 + j**.
The index alone needs **2 + k**. Increasing k can widen the gap
without limit. `iff_index` and `separates` show that changing just
the index choice reverses typability and keeps the answer unchanged
at every fuel. On matching choices `active` proves the corresponding
active endpoint.

## Independent controls and limits

The second part of [decision.mjs](decision.mjs) models these finite
programs with atomic selector values and a simple type check of the
Church functions. It checked 880 combinations, 440 aligned, at 8,800
fuel settings. In 572 combinations the index alone took more fuel than
the caller. Replacing the index by Ω gave the same public result.
An incorrectly annotated identity confirmed the need for individual
typing in this model. The first attempt to lift an atomic label
treated it as an application. Treating constants as fixed under lift
and substitution corrected the test. The model has no dependent
conversion and supplies no proof evidence.

These results concern a new enclosing gate over the earlier decision
trees. Its arguments are actual LeanPort expressions. The comparison
theorem requires the specified reductions, and the examples are
families of closed programs. A recursive language of such gates,
translation of general dependent conditionals, executable inference
and public admission are further questions. See [next steps](ADVANCE.md)
and the [replay guide](REPLAY.md).
