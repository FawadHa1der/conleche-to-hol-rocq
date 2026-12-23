---
layout: default
title: One value, many types
---
# One value, many types

*Reconstructed research note · dependent observers*

Take the identity function. Give its argument a fixed annotation B.
Can exactly the same piece of syntax serve as a function from B to B,
as an argument to itself, and as a value of the type
`((B → B) → B) → (B → (B → B))`?

In ordinary simply typed lambda calculus, self-application already stops us.
In a particular broken typing environment, we can go much further.
What breaks is the distinction between propositions. The evaluator can
still tell the difference between programs.

## The small hypothesis

Work in a well-formed LeanPort environment satisfying
[S(1)](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/2b232bc3b24f8ecf5eb8efdc1f2ae3b82aeebcc6/verification/cloud/lean4lean/dependent/spectrum/README.md).
The two closed selectors that choose the first and second elements of
a type in Sort 1 agree at a common type. The earlier selector result
lets us specialize to X = Prop, since Prop lives in Sort 1.
For any propositions P and Q we get P ≡ Q at Prop. Ordinary proof
irrelevance only identifies proofs of a common proposition. Here we
can change the proposition itself by conversion.

This is a conditional experiment in the declarative rules. The earlier
two-branch recursor family supplies bad environments. Nothing here shows
that a production Lean kernel admits such a declaration.

## Pick any finite arrow tree

Start with B = ⊥, encoded as ∀ P : Prop, P. Build trees by taking B or
joining two independently chosen trees L and R as L → R. All are
propositions by product formation. Consequently every tree converts
to every other one. The argument also works with distinct closed
propositions at the leaves.

For I = λ x : B, x, formation gives B → B. Convert to B, or to the
tree at the start of this article. In I I, use the function view on
the left and the B view on the right. One beta step gives I again.
No cast appears in the program.

## From one value to every program

Translate an untyped lambda term by keeping variables and applications
and annotating every binder with B. In a context of B variables, prove
by induction that the result has type B.

* A variable gets B by lookup.
* For an abstraction the body gets B in the extended context. Form
  B → B and convert back to B.
* For an application convert the operator to B → B and feed it the
  operand at B.

Convert once more to any requested tree. In fact each binder may choose
its own tree if we convert variables at lookup and the resulting products
at abstraction. The target tree places no constraint on program size.

Erase the annotations and the original program returns. Substitution
commutes with this translation because the annotations are closed.
Thus every untyped beta step has a matching raw step. This gives
universal computation via the untyped lambda calculus. It takes more
than a loop to establish that claim.

## How much conversion is needed?

For trees with a single leaf symbol B, even S(1) is stronger than
necessary for the typing argument. Assume just B ≡ (B → B) and close
the equation under symmetry, transitivity, reflexivity and arrow
congruence. Fold both children of a node to B, then fold B → B to B.
Induction folds every finite tree, including unbalanced ones. The
Rocq theorem **recursive_type** uses precisely this generated relation.
It does not imply that arbitrary propositions are equal.

## What can we observe?

Let D = λ x : B, x x. Then D D steps back to itself. By contrast,
the two Church selectors applied to I and D reduce to I and D
respectively. Those outputs are different normal forms as syntax,
even though the declarative theory equates them. A normal-order
evaluator can also discard D D in an unused argument.

So the observation matters. Counting raw beta steps and inspecting
normal forms can distinguish programs. Asking for declarative equality
at B cannot. Nor does this argument settle whether a fixed positive
rank collapses every higher universe. The earlier
[complete collapse test](https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/2b232bc3b24f8ecf5eb8efdc1f2ae3b82aeebcc6/verification/cloud/lean4lean/dependent/collapse/README.md)
uses a free universe parameter.

## New LeanPort results

[The first bounded case](../bounded/README.md) now gives an example
where every program above inhabits every proposition while the selector
equalities stop at rank one. [Universal.v](Universal.v) proves the typing
criterion for the whole two-branch family. [WeakHead.v](WeakHead.v)
establishes exact weak-head and parallel reduction correspondence, even
with arbitrary pattern rules. [Diagonal.v](Diagonal.v) gives an internal
halting obstruction. The [safety reduction](../safety/README.md)
connects weak-head halting to raw reductions reaching an untypable
state. [The finite classification](../safety/SMALL.md) gives the exact
exceptions through eleven nodes. See [continuation notes](../bounded/CONTINUE.md)
for the remaining questions and [Exact](EXACT.md) for the standalone
typing classification.

## Evidence

The standalone Rocq model in Arrows.v proves **embedding**. Under an explicit
conversion hypothesis, each closed program has every tree type, and a
beta step between two programs holds exactly when it holds between their
translations. This checks the reduction argument relative to untyped
lambda calculus. The model does not derive its hypothesis from LeanPort
or formalize a Turing machine simulation.

[Research directory](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/research/dependent-observers/verification/cloud/lean4lean/arrows)

Run these commands in a fresh directory containing the two source files
with Node 24 and Coq 8.20.1.

```sh
node experiment.mjs
coqc Arrows.v
coqchk -silent Arrows
```

The independent JavaScript experiment checks 626 shapes with up to seven
arrows, six terms per shape, 36 Church products, capture avoidance and
a one-step loop. Its checking strategy always chooses B for an application
argument. The control with conversion disabled is incomplete for general
simple types. The experiment provides finite evidence only.
