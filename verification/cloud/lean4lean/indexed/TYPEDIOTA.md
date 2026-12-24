# When can the Direct recursor use its constructor field?

For the generated singleton with `B : Prop → Prop` and `C : ∀ p, B p`,
write `F M m i t` for the saturated recursor. The executable reducer,
given major `C p`, continues with `m p`. The declarative equation
obtained via `IndexedDelta` instead gives `m i`. The gap matters for
dependent motives and for elimination into a universe above Prop.

## The exact condition

Fix a well-formed environment with `DefEqInjectivity`, the generated
Direct block's three signatures and iota rule, and any well-formed
context. All equalities here are LeanPort declarative judgments.

* `TypedIota.supplied` starts with a derivation assigning any type T to
  `F M m i t`. It proves equality to `m i` at T for every major t. It
  instantiates the recursor equation, lifts it through the four
  applications and checks the four beta steps. Application inversion
  handles conversions in the original typing derivation.
* `TypedIotaExact.required` recovers both proposition typings and
  `B p ≡ B i` from the typing of `F M m i (C p)`.
* `TypedIotaExact.cancellation_iff` proves that equality to `m p` at
  the original type for **all** such typed calls is equivalent to
  cancellation of B on propositions in this context. Cancellation
  means that `B p ≡ B i` implies `i ≡ p`. For necessity a single
  motive `fun _ _ => Prop` and minor `fun p => p` suffice. Given a
  family equality, cast the major and type this test. Its result
  distinguishes the two indices exactly up to definitional equality.
  The quantifier over calls matters. A constant branch can erase the
  distinction.

`TypedIotaReflect.pure_indices` discharges the comparison altogether
for the isolated Direct update from the empty environment, empty
term context and constant-free indices at any universe budget. Only
the original call needs a typing derivation. To recover each index's
typing in the empty theory, interpret `B p` by applying
`fun q => q → q` to p and invert that application. Then
`TypedIotaPure.pure_call` applies `IndexMismatch.index_cancel` and
transports the result back. The motive and minor may use constants.

## Certified histories and actual calls

`TypedIotaBridge.recorded` recovers the signatures and rule by locating
the actual recursor entry in the parsed stream and replaying its
effects. It requires `chunks`, `certified` and `entries ds Direct`.
No assumption of family cancellation occurs in this recovery.

* `at_index` always permits the supplied index in this fragment.
  `tail` permits the field after a semantics-preserving path from the
  major to `C p` and a successful bounded `ConvertSweep.meet` between
  i and p. Both argument typings come from the source. Arbitrarily
  many extra arguments are allowed. `dispatch_typed` pairs this
  guarantee with the actual core method equation for constructor
  majors and checked levels.
* `TypedIotaPure.sound` composes finite, nested certificates of head
  beta, transparent unfolding and Direct iota. Each iota carries its
  own comparison and a recursively certified major path. This proves
  readability preservation and typed equality. Deriving such a
  certificate from an arbitrary successful public run remains open.
* `TypedIotaRuns.via_constructor` uses two gated public WHNF runs,
  one on the major and one on the resulting branch with its extra
  arguments. The surrounding call can fail the global passivity
  check. The two runs have independent fuel and filters.

`TypedIotaRuns.concrete` checks this in `BodyChecks.ds`, the seven-action
mixed stream. The major is a theorem that unfolds via a polymorphic
identity. The supplied index has a beta wrapper. The whole-call gate
fails and comparison at budget zero fails. One sweep suffices. At fuel
10 public inference, WHNF and checked equality succeed.
`TypedIotaRuns.reflected` recovers the declarative equality in the
rebuilt environment at the actual inferred type via `ConvertGrade`
and the two gated runs. These closed examples are Rocq computations
and proofs. The earlier `IndexMismatch.mismatch` remains a negative
control for unrestricted raw comparison.

Compile after the existing indexed modules in this order
`TypedIota`, `TypedIotaExact`, `TypedIotaBridge`, `TypedIotaRuns`,
`TypedIotaPure`, `TypedIotaReflect`. The six files include 28 named
assumption queries.

A next step is to transport the interpretation to open constant-free
contexts, proving context well-formedness survives removal of the
generated block. For general histories, any argument for eliminating
the comparison must cover indices that themselves mention B. The
current interpretation changes such indices. Neither general
cancellation nor full checker correspondence follows here.

`full_port_complete=false` and `proof_acceptance=false`.
