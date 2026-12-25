# Identical checker failures can hide arbitrary computation

[Replay](../REPLAY.md) · [Selector regimes](../canopy/README.md) · [The two-definition family](../grove/README.md)

Choose any natural n. There is one wrapper for which **all** payloads
give identical public inference and checking replies, even if we vary
the executable table or the requested arrow type. At every fuel below
5 + n both calls decline for lack of fuel. From 5 + n both reject
with `TypeMismatch`. Yet a weak-head call on the wrapper returns the
exact answer of the original program with one extra fuel unit.

## Construction

Write B for the common bottom leaf, R₀ = B and Rₙ₊₁ = B → Rₙ.
In the notation of [Mask](Mask.v) the wrapper is

```text
badₙ    = λx : B. (λz : Rₙ → B. z) x
wrapₙ t = (λu : B. λv : B. v) badₙ t
```

The checker processes the discarded argument first. Its inner
application compares the expected function type with a leaf.
That comparison costs 4 + n, then the entry to inference accounts
for the remaining unit. The failure occurs before looking at t.
The evaluator consumes both outer lambda binders in a single batch,
substituting t for v. [Mask.costs](Mask.v) proves the exact equation

```text
whnf (S f) env ps g (body (wrap n t)) = whnf f env ps g (body t)
```

for scoped t and the matching slot hypothesis. This covers success,
the full returned syntax and insufficient fuel. It does not require
typability. [Uniform.admission](Uniform.v) proves the same rejection
for a single definition, opaque value or theorem at a fresh, permitted
name and closed payload. The decisive fuel is the maximum of 5 + n
and the style's header cost.

## Classification under a fixed response promise

The semantic regime is the one proved in [Cases](../canopy/Cases.v).
The lower case has a pullback to a well-formed injective model.
The upper case has S(1). An arbitrary bare hypothesis ¬S(1) is not
used to justify the lower case.

In the upper case every scoped wrapper has every requested tree type.
[Uniform.equality](Uniform.v) shows that any two closed wrapped payloads
are definitionally equal at each such target. [Diagonal](Diagonal.v)
asks for an object-language program d which consumes a query and two
branches and chooses the branch corresponding to weak-head success.
All three inputs are promised to have every tree type and the same
inference and checking replies for every fuel, executable table and
expected tree. Even allowing d to be untyped, no closed d works.

The diagonal uses `r = λx. d (wrapₙ (x x)) (wrapₙ Ω) (wrapₙ I)`
in erased syntax. Query d on `wrapₙ (r r)` and the two displayed
branches. A successful query would force divergence and a divergent
query would force success. This only uses the object language and
the public success observation. The lower case has no such specimens,
so the classifier promise there is vacuous. The separate
[unrestricted classifier result](../canopy/Classifier.v) handles all
programs at any one given type.

[Uniform.instance](Uniform.v) instantiates the diagonal at each finite
positive selector threshold over the actual ordinary Church definitions.
The two histories share their scanned ordinary rows. The public table
is fixed. The model built declaratively above the recursor types the
wrappers. The certified model from empty excludes those typings.
Public admission of the positive recursor has not been established.

## Other exact correspondences

* [Check](Check.v) characterizes lower-case acceptance of public
  `infer` and `check` at every fuel. In both regimes a missing
  executable check at all fuel for a readable declarative typing
  occurs exactly for positive rank, scoped input, and a source
  synthesis mismatch at that type. Missing inference requires
  synthesis to fail altogether.
* [Admission](Admission.v) characterizes singleton ordinary batches
  in the lower case, including freshness, reserved names, body typing,
  style and budget. A direct computed example at fuel 5 rejects Ω at
  the leaf for a definition, theorem and opaque declaration. The
  assumption case passes because it does not submit a body.
* [Conversion](Conversion.v) covers the public raw `defeq` on painted
  arrow types. Declarative equality despite a raw negative answer occurs
  exactly in the upper case for different shapes at sufficient fuel.
  [ConversionTyped](ConversionTyped.v) also accounts for comparing the
  inferred sorts inside `check_defeq`. Against a leaf on the left, choose
  a right arrow whose codomain has right depth 2 + n. Raw comparison
  returns `Accept false` from 5. Checked comparison rejects with
  `NotDefinitionallyEqual` from 5 + n. Both decline below their cutoffs.

## Independent experiment and next conjecture

Run `node indexed/verdict/search.mjs` from `verification/cloud/lean4lean`.
The script implements a structural inference model and simultaneous
de Bruijn substitution on closed spines. It enumerated 10,180 closed
payloads through ten term nodes with B at each binder. Nine delays
and two wrappers gave 183,240 trials. It tested the predicted inference
failure, node count and one-batch residual. It does not call LeanPort
or certify the new candidates.

The proved wrapper adds ten term nodes, excluding annotations.
A shorter candidate uses `(λu : A. λv : B. v) M t`.

| First rejection | A | M | Added nodes |
|---|---|---|---:|
| 5 | B | `λx : B. x x` | 9 |
| 6 + k | `(Rₖ → B) → B` | `λx : B. x` | 7 |

Prove these formulas by reducing `BottomCost.supplied`. For the second
row the left-domain comparison fails after 4 + k units, with an
additional outer product and inference entry. Test minimality against
all closed one-batch spines returning the last argument. Specify
whether annotation nodes count before widening the grammar. No
minimality claim for these wrappers is made here.

```text
full_port_complete=false
proof_acceptance=false
```
