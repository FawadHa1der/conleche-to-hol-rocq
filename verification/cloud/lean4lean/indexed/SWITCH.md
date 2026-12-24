# Computing one branch and typing the whole tree

Use the environment `BodyChecks.ds` produced by the actual
[seven-action stream](BodyChecks.v). It includes the dual recursor,
a polymorphic definition, Direct and a transparent constructor alias.
[SwitchTree](SwitchTree.v) compiles a finite binary menu. Its leaves
are arbitrary open lambda programs, with an independently chosen
finite arrow tree on each binder. A single leaf assignment supplies
the meanings of the tree variables, shifted under binders.

## What is computed

A node carries a Boolean b. Its [compiled key](SwitchKey.v) places
the transparent `value one` in the major position of Direct. The
stored body unfolds to `C (p one)`. Direct applies the minor to that
field. Beta returns L or R according to b, and the dual recursor
selects the corresponding subtree. These are four distinct active
steps. The delta step runs under both major positions. Branch choices
are specified by the menu. There is no input-dependent test of the
halting behavior of another program.

Take well-scoped leaves at d, readable leaf assignments under ps and
d, and assumption slots in the executable context. Write h for the
number of nodes **on the chosen path**, t for its leaf program and X
for the reading of the whole menu.

* [SwitchImage.active](SwitchImage.v) gives an equivalence for every
  candidate Y between a public success at some fuel with result
  reading Y, and a path from X to Y with Y normal for the
  [joint active rules](JointPatterns.v). The path starts at the
  whole menu, including the unselected subtrees.
* `halts` identifies existence of public success with untyped
  weak-head halting of the erasure of t. `divergent` identifies
  nonhalting with `Decline OutOfFuel` at **every** fuel. A discarded
  subtree can diverge. It must still be scoped and readable.
* [SwitchSteps.lengths](SwitchSteps.v) counts paths to normal forms.
  There is such a path of length k exactly when the erased program
  reaches a weak-head normal form in n contractions with k = 4h + n.
  The step presentation is equivalent to LeanPort's `VWHRedS`
  after existentially quantifying the count.

In particular an arbitrary untyped lambda program can still be run
inside any number of these mixed choices. See the underlying
[erasure and public halting result](MACHINE.md) for the precise
computational sense of universality.

## All possible public thresholds

For h = 0 the run is the leaf run at the same fuel. Otherwise
[SwitchTree.public](SwitchTree.v) gives `Decline OutOfFuel` below
2h+3. At every f ≥ 2h+3 it gives exactly the public leaf response
at f−2h. A leaf needing m units therefore gives a tree threshold
of 2h + max(3,m) when h is positive.

For a fixed h and a fixed erased contraction count n, the set of
possible least successful fuels is the entire integer interval below.
These bounds concern the raw program image, without a typing premise.

| Chosen path | Minimum | Maximum |
|---|---:|---:|
| h = 0, n = 0 | 1 | 2 |
| h = 0, n > 0 | 2 | n+2 |
| h > 0 | 2h+3 | 2h+max(3,n+2) |

[SwitchBounds.active_bounds](SwitchBounds.v) proves necessity for any
such tree. [SwitchSpectrum.spectrum](SwitchSpectrum.v) proves
attainability with a single assumption slot. Its witnesses put Ω in
every right subtree and always choose left. `unused` proves every
public run of that discarded program exhausts its fuel. The witnesses
use a batch of arbitrary length followed by individually exposed
identity applications, or an applied variable for the upper endpoint.
For example, at h = 2 and n = 5 there are thirteen active steps and
the possible thresholds are 7, 8, 9, 10 and 11.

## The typing boundary

For a certified reading of this history and a valid declarative context,
[SwitchTyping.read_exact](SwitchTyping.v) proves that **a menu rooted
at a choice has some type iff every leaf has type T**, where
T = ⊥ → ⊥ and ⊥ = `∀ P : Prop, P`. The result uses the fixed motive of
the dual call. Inversion recovers both minor obligations even for
discarded arms. Beta identifies both fibres with T. In the other
direction, the computed key is typed using its actual body check and
the two minor proofs suffice to type the whole call. For a single
leaf, `branches` characterizes typing at T only.

[SwitchControl](SwitchControl.v) uses I = λ x : ⊥, x and I I at
the leaves. Every menu rooted at a choice in this family returns I
with threshold 2h+3. A menu has a type exactly when every leaf is I.
At a single node, replacing the right I by I I preserves the public
response at **all** fuels for either value of b. Yet `check_defeq`
at fuel eight accepts the clean term and rejects the changed term
with `TypeMismatch`, even when the changed arm is discarded.

This result distinguishes operational correspondence from universal
typing. The admissible history preserves injectivity. It supplies
neither a general typing theorem for arbitrary arrow programs nor an
executable example of total collapse. The raw and declarative
conclusions use different premises. See [replay](REPLAY.md).
