# What the public checker certifies

Three results extend the [previous machine correspondence](MACHINE.md).
They concern the [pinned LeanPort implementation](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
The fuel values below refer to this implementation's recursive
argument. They are independent of elapsed time and allocation.

## Open recursor calls at every level

Take the generated small recursor on the indexed proposition with
two constructors. Its motive and both branches are local assumptions.
The constructor b and the written selector index i may be chosen
independently. Let v be any universe expression accepted by
`check_level ps v`. The list ps of universe parameter names can
be arbitrary. Let c(v) be the least fuel at which `normalize_level`
succeeds.

| Public operation | Matching index | Crossed index |
|---|---|---|
| `whnf` | constructor's branch from 3 | constructor's branch from 3 |
| `infer` | written output type from 2 | decision from 6 + c(v) |
| `defeq` against that branch | true from 3 | Boolean decision from 6 + c(v) |
| `check_defeq` against that branch | success from 3 | decision from 6 + c(v) |

Below the threshold each operation returns `Decline OutOfFuel`.
For a crossed call, the decision is positive exactly when v evaluates
to zero with all variables set to one. On failure raw comparison
returns `Accept false` and the two typechecking operations reject with
`TypeMismatch`. The reduction still succeeds. These formulas hold
with any prior executable environment after the generated block.

[CrossBase](CrossBase.v), [CrossCall](CrossCall.v),
[CrossSelector](CrossSelector.v) and [CrossView](CrossView.v)
reduce the call to comparison of the family indices and then to
the universe of the selector type. [CrossLevel.cost_exact](CrossLevel.v)
proves the exact threshold against zero. Every generated constant
atom has positive height and every guard fires at the all-ones
valuation. The zero test is equivalent to the reader's level being
identically zero. See [inference](CrossInfer.v), [comparison](CrossCheck.v)
and [weak-head reduction](CrossRun.v) for the public entry points.

**Equal size and equal meaning do not bound the gap in fuel.**
Put d(0) = 0 and d(n+1) = max(0,d(n)). Compare imax(d(n),0) with
d(n+1). Both are zero and have the same number of nodes. The first
crossed call succeeds from fuel 7, the second from n+8.
[CrossSharp](CrossSharp.v) also proves the general bound of
6 + level node count sharp for a string of successors over a
parameter, where the answer is rejection.

[CrossRead.admitted](CrossRead.v) assumes a successful admission with
the fixed family and constructors, an injective well-formed prior
history and matching prior name domains. It recovers the extended
history F and proves two equivalences for every checked v, b, i
and fuel. Checked comparison succeeds exactly when

* the threshold is met and the projected call has a type in the
  **small history over the empty prefix**, or equivalently
* the actual context, call, branch and inferred output read back,
  the context is valid in F, evaluation and inference succeed as
  specified, and the call equals the branch at the returned type
  in F.

The second equivalence includes operational premises. A failed call
does not by itself prove an absence of declarative typing in every
extension F. The first equivalence uses [DualReader.type_exact](DualReader.v)
in its original environment.

An independent finite VM run of [OpenTrial](tests/OpenTrial.v)
enumerated 556 expressions through six nodes with one parameter
and 411 through five nodes with two parameters in reverse order.
The grammar includes zero, parameters, successor, max and imax.
It compared public inference and checked comparison for both
constructors, both indices and fuels 0 through 13 with the predicted
decisions. All 108,304 verdicts agreed.
This is a computation on the empty prefix. It uses the checker and
the level normalizer directly, independently of the proof of the
formulas. It does not certify the inferred output type.

## Arbitrary applications of annotated identities

Put ⊥ = Π X : Prop, X at every leaf of a finite binary arrow tree.
For each such tree A, form an identity I(A) annotated by A. Build
arbitrary finite binary applications of these identities. There
are two independent trees here, the program's application tree
and the annotation on each identity.

[TreeCheckProgram](TreeCheckProgram.v) gives an exact structural test.
For each subtree let its tip be the annotation of its rightmost
identity. A leaf passes. At an application f x both children must
pass and the tip of f must have the shape B → B for B the tip of x.
The comparison ignores numeric labels on bottom leaves.

* For **every** such program, even one failing the test, `whnf`
  returns the rightmost identity exactly from fuel one plus the
  number of applications. Lower fuels run out.
* In any well-formed injective declarative environment and valid
  context the test is equivalent to having some type.
* `infer` returns the type of the rightmost identity exactly when the
  test passes and the inference threshold is met. For applications
  there is a separate sharp threshold for `check_defeq` against that
  identity. The public verdicts agree with the declarative typing
  and equality judgments at the specified fuel. A failing test gives
  `TypeMismatch` for both operations from one plus the computed
  inference budget.

[TreeCheck](TreeCheck.v) proves the annotation comparison costs.
Alpha comparison succeeds precisely on equal shapes within the
256-node shortcut, counting each bottom leaf as three expression
nodes. A bottom on the left and product on the right cost 5 fuel.
Reversing them costs 3 plus the right-spine depth of the product's
domain, counting a leaf as one. [TreeCheckCall](TreeCheckCall.v)
works through the two-identity case.

For any n, nest n+3 copies of I(⊥ → ⊥) around I(⊥). Inference
succeeds at 2 and checked comparison with I(⊥) succeeds at 3.
Weak-head evaluation still runs out at n+3 and succeeds at n+4.
The proof-irrelevance path can finish comparison long before raw
normalization. The broader [open lambda simulation](ArrowMachine.v)
concerns reduction. The new inference theorem is specific to
applications of identities over closed bottom trees.

## Reconstructing a mixed admission history

[PrefixMatchReplay](PrefixMatchReplay.v) reconstructs the semantic
environment of any well-formed declarative trace, handling all seven
declaration constructors. It proves uniqueness of that environment.
The [concrete scanner](PrefixMatchRead.v) handles a smaller language
of concrete blocks and ordinary declarations. It reads a returned
list without being handed its block boundaries.

Whenever reconstruction from that list succeeds,
[PrefixMatch.rebuild_exact](PrefixMatch.v) proves equality of name
domains, no shadowing, exact signatures at every name and an
if-and-only-if for all stored equations. Actual admission and
well-formedness require additional work.

[PrefixMatchStream.accepted](PrefixMatchStream.v) starts from empty
and composes any successful finite sequence of the following events.

1. Admit one of Direct, Wrapped, Hidden or the two-constructor
   indexed family, with any proposals for the recursor list.
2. Instantiate a prior constant at universe arguments and infer
   its type. Use that type to submit an assumption, or submit the
   reference itself as a safe definition, theorem or opaque entry.
   The new ordinary name must have no primitive table entry.

The resulting list reconstructs a well-formed injective history
with one event per declarative entry. See [block extension](PrefixMatchBridge.v)
and [alias admission](PrefixMatchAlias.v). [PrefixMatchInst](PrefixMatchInst.v)
proves substitution through the expression reader. For a constant
reference, successful inference is equivalent to positive fuel
and readable declarative typability under the stated role and
environment hypotheses. [PrefixMatchDelta.delta](PrefixMatchDelta.v)
shows that a successful `core_unfold` returning a body for a bare
constant gives declarative equality at the type actually inferred.

[Six concrete events](PrefixMatchChecks.v) yield 11 declarations,
six trace entries and five equations. The two inductive admissions
use fuel 2. With common ordinary fuel below 2 the stream declines.
With fuel at least 2 it succeeds. The example unfolds through a
theorem and an earlier polymorphic alias across an intervening
inductive admission. The opaque and assumption references have
no unfolding.

### Two controls on the invariant

* Duplicating the second branch loses the original first equation
  while preserving all signatures. The executable rejects the
  proposed block at sufficient fuel.
* Wrapping a constructor's metadata as unsafe preserves the scanner
  output and reconstructed equations. Inference on the constructor
  rejects it at every positive fuel despite declarative typability
  of the read expression. This raw modified list is a control for
  the role hypothesis.

These results concern the specified fragment. General declaration
translation, arbitrary bodies and the rest of the full-port audits
remain open. See [how to replay](REPLAY.md) and [next steps](RESEARCH.md).
