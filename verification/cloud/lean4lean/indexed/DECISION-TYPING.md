# When a typed guard must choose

For the [decision compiler](DecisionTree.v) with a **fixed left index**,
a terminating, correctly typed guard always returns a bare constructor.
In an empty term context it must return the left one. These results
are conditional on termination. They give no normalization theorem.

## What typing requires

Work in the seven-action environment [BodyChecks.ds](BodyChecks.v)
with `chunks ds` and a certified history. The compiler supplies the
index `P v` to every dynamic node, with `v = succ 0`. Its major
therefore needs type `B v (P v)`. The two children share the fixed
goal `strat_bottom → strat_bottom`.

[DecisionTyping.tree](DecisionTyping.v) characterizes having that
goal type in any well-formed term context. Assume a valid tree,
readable label assignments and a successful read of the compiled
expression. Every guard must read at the required type and every
static program leaf must have the goal type. Both conditions extend
into discarded subtrees. For a tree rooted at `ask`, `exact` shows
that **having any type** is equivalent to the same obligations.
The proof inverts the dual recursor's telescope and uses the fixed
motive to recover both child types. The converse constructs a typing
of the full application.

## Open contexts and closed contexts

[DecisionCanonical](DecisionCanonical.v) separates two conclusions.

* In any well-formed context, `classified` excludes a miss for a
  terminating guard of the required type. Under the tree obligations
  `no_repair` identifies the public and repaired syntax in every
  trace. With the slot, reading, validity and goal-typing hypotheses,
  `exact` identifies a public result reading as Y at some fuel with
  active weak-head reduction to Y in weak-head normal form.
* In the empty **term** context, with arbitrary universe count,
  `forced` selects left. By `plan` and `closed`, public success at
  some fuel for a valid, readable, goal-typed tree with the required
  slots is equivalent to halting of each guard along the leftmost
  dynamic path and of the program chosen by the final static menu.
  That menu follows its own choices. Discarded subtrees still have
  typing obligations.

[DecisionIndex](DecisionIndex.v) proves the extra closed-context step.
Preservation moves the major type to its endpoint. A right constructor
there would have both the required type and `B v (Q v)`. Type uniqueness
and [family cancellation](TwinHead.v) would equate the two projections
at a positive universe, contradicting their separation. The separation
used here assumes an empty term context. The open result alone leaves
the constructor choice unspecified.

## Why a miss is impossible

[DecisionRigidBase](DecisionRigidBase.v) uses reduction to product
shape and preservation of a neutral variable head under parallel
steps. [DecisionRigidSteps](DecisionRigidSteps.v) transports this
exclusion through constant erasure, definition unfolding and
conservative schedules. [DecisionRigid.opaque_head](DecisionRigid.v)
requires no bare equation for the name and excludes the
single-constructor recursor name, whose auxiliary presentation adds
a bare definition. The dual family passes both tests in this history.

Consequently `B v i` cannot be definitionally equal to a product
even in an open context. A bare lambda cannot inhabit it and a
constructor cannot take an extra argument. A lambda with arguments
would still have a beta step. The guard translation leaves only the
bare constructors as possible typed endpoints.

## Equal execution can hide a typing failure

[DecisionChurch](DecisionChurch.v) types each unpadded Church choice
at its own fibre. The padding identities use the left fibre.
[DecisionParity](DecisionParity.v) gives the two choices identical
identity-program branches. With n delays both runs return the same
syntax from fuel `3+n`. Putting the comparison in the discarded right
child of a left choice makes the threshold three for every n. The
closed hidden tree has a type exactly when its discarded choice is
left. This already fails for the right choice at n = 0, where each
isolated selector and both program leaves are well typed. Agreement
at every public fuel therefore cannot certify declarative typing.
