# Cancelling dependent products when cut zero is missed

In a valid [shared block](SHARED.md), suppose the two Church selectors at
rank one are distinct. This is exactly failure to cross cut zero. A cast
path between two types in the following fragment forces the same tree
on both sides, down to the de Bruijn indices and up to equivalence of
universe expressions.

* Every sort is allowed, including Prop.
* Take dependent products recursively, with no bound on nesting.
* A variable may occur wherever its binder has the form `Sort u`
  with u positive on every assignment. This includes `Type` and
  `Type u` in Lean notation. The variable can occur in both the
  domain and the codomain of another product.

The context can have other entries. The endpoints must belong to this
fragment. The path may pass through arbitrary intermediate expressions,
use different universe levels on successive edges, and use recursor
equations. There is no injectivity hypothesis.

[ProductShape.structure](ProductShape.v) gives the forward implication.
`exact_path` proves the converse given a well-formed context, typing of
the left endpoint as a type, and well-scoped levels on the right.
`compress` replaces the entire path by one sorted equality.
In particular, `cancel` takes a path from Π x : A, B to Π x : P, Q and
yields sorted equalities between A and P and between B and Q. The latter
is in the context extended by **A**. The component judgments are actual
LeanPort equalities.

## How the graph reads a variable under a product

[ProductCode](ProductCode.v) interprets numerical level zero at rank zero
and every positive i at i + 1. Leaving room above zero permits two
independent tests even in the first positive universe. The shift preserves
`imax`, and rank zero is still thin. In every recursor instance, either
the selector input is positive or the output level is zero. Thus the
existing graph implementation of both iota rules still applies.

Write D(A) for the tokens t such that A contains `ty t`. Every eligible
variable gets a value X whose D(X) contains `ty atom`. It contains
`atom` exactly when an independently chosen bit for that variable is set.
The first test distinguishes a variable from a product. The second
separates any two different variables, and a false bit distinguishes
a variable from any sort. Repeated `ty` tokens read the level of a sort.

A product exposes an arrow token only when all the finite inputs are
allowed by its domain and the body supplies an output on the resulting
argument. To test a candidate domain token, include it in the input list
and add a marker if the new variable needs one. The body then has an
output by induction. This gives equality of the decoded domains.
[ProductReflect.second](ProductReflect.v) uses that equality to select
a common finite input supporting the requested bit for the new variable.
Reading all possible outputs gives equality of the decoded bodies there.
The induction compares bodies in **different** telescopes. It never
assumes context conversion between them.

## Why the same argument stops at Prop

[ProductLimits.positive](ProductLimits.v) separates the following types
for every uniformly positive u under the original missing-cut hypothesis.

    Π X : Sort u, X → X
    Π X : Sort u, Prop → X

At u = 0 both are still well-formed. In every well-formed environment
with `DefEqInjectivity` there is no cast path between them. Cancelling
twice would identify X with Prop. Substituting ⊥ for X would identify
a product with a sort.

Yet **every** sparse graph interpretation satisfying `Graph.Hierarchy`
gives them the same empty graph. For a proposition X, both the empty
set and D(X) are admissible values at X. Thinness forces D(X) to be
empty. Hence neither inner product can expose any output, regardless
of its domain. The proof of `blind` allows arbitrary assignments and
constant interpretations. Changing the sort hierarchy alone cannot
resolve this loss of information.

The general `SortedPiCancellation` question at this cut remains open.
A next step is to attach an observation to the product code that survives
when its output decoding is empty. Check congruence, the impredicative
formation rule, and soundness of the recursor interpretation before
using such an observation to separate the pair above.

Compile ProductCode, ProductReflect, ProductShape, ProductLimits in that
order. The four modules contain 43 named assumption queries. The results
concern declarative environments. No executable admission result follows.

`full_port_complete=false` and `proof_acceptance=false`.
