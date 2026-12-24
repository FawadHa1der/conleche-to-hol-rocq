# A computed index can change the answer to raw conversion

The [240-case experiment](MOTIVE.md) predicted a difference between
evaluation, raw conversion and checked equality. The new proofs
cover **every** choice of the three Booleans, every pair of delays
and every fuel, including all responses after the first decisive one.
They use the actual public functions on the seven-action
`BodyChecks.ds` environment, no universe parameters and an empty
term context. In this family, raw conversion can disagree with
the identity returned by evaluation only on an ill-typed call.

## One wrong bit

The [eliminator](Motive.v) returns an identity proof at type
B(i) → B(i). Its two minors are identities annotated with different
fibres. Write c for the separately programmed index, b for the
major's answer and d for the requested fibre. The identity around
the index repeats k times, the one around the major j times.
Let T = max(9, 5 + k).

Set c to left, b to right and k = j = 0. At fuel 10 the public
evaluator returns the **right** identity. Raw conversion with that
identity returns `Accept false`, and comparison with the **left**
identity returns `Accept true`. Inference rejects the original call.
So do checked equality with either answer and admission under either
header. [MotiveBridge.disagreement](MotiveBridge.v) generalizes this
example to c ≠ b at any fuel covering both 3 + j and T + 1.

| Operation | Least decisive fuel | Result there and above |
|---|---:|---|
| [Weak-head evaluation](MotiveRun.v) | 3 + j | Identity at b |
| [Inference](MotiveInfer.v) | T | Family applied to the written index and the major if c = b, otherwise type mismatch |
| [Raw conversion](MotiveRaw.v) with identity at d | T + 1 | `Accept` of the Boolean c = d |
| [Type check](MotivePublic.v) at d | T | Success iff c = b = d |
| [Checked equality](MotivePublic.v) with identity at d | T + 1 for success, T for failure | Success iff c = b = d |
| [Admission](MotiveAdmit.v) at d | T | Extend iff c = b = d |

Below the specified fuel all six operations decline with
`OutOfFuel`. Every failed type check, checked equality and admission
in the table rejects with `TypeMismatch`. The last row includes
theorems, safe opaque declarations and safe ordinary definitions
with arbitrary hints at the designated fresh name.

## Why the extra unit appears

1. The [runtime proof](MotiveRun.v) forces the major. The [active
   reduction proof](MotiveDecl.v) identifies exactly the same unique
   normal form in the LeanPort relation for the active rules. No type
   hypothesis is needed for this result.
2. [Inference](MotiveInfer.v) checks the last argument by comparing
   the carrier at the written index with the major's inferred type.
   The [fibre cost](SyncFilter.v) inside this comparison is
   max(8, 4 + k). Entering the final application adds one.
3. [Raw conversion](MotiveRaw.v) takes the proof-irrelevance shortcut.
   Its internal inference assumes typed operands, so the returned type
   still mentions c even if the major computes the other choice.
   The [type comparison](MotiveCompare.v) reduces the two motive
   binders and compares the domains. On success it compares the
   codomains under [an extra binding](MotiveUnder.v). Both recursive
   calls have the same fuel. Invoking the comparison from the proof
   shortcut adds the extra unit.
4. Checked equality first verifies both terms and their types. Failure
   stops there. On success the raw comparison still has to complete.

## What the correspondence establishes

Given a certified reading of the history,
[MotiveBridge](MotiveBridge.v) proves the following equivalences.

* Public inference succeeds iff the term is declaratively well formed
  and fuel covers T.
* Checked equality succeeds iff there is declarative equality at a
  common type and fuel covers T + 1. On a well-typed source, raw
  agreement and checked success coincide at every fuel.
* Admission succeeds iff the value has the proposed type and fuel
  covers T. [MotiveAdmit.admission_iff](MotiveAdmit.v) also identifies
  the **exact output environment** and ties success to having a
  well-formed history for its actual scanned declarations.

See [declarative typing](MOTIVE-DECL.md) and the [opaque endpoint
counterexample](MOTIVE-HISTORY.md). These are results about a
particular dependent motive and its typed and ill-typed calls.
Nothing establishes general conversion completeness, general
injectivity or executable admission of collapsing recursors.
