# Which named calls preserve a universal computation?

An open identity forwards an argument. An open constant function
discards it, even if the replacement itself diverges. An opaque
head can return the original, unevaluated suffix. The checker also
has a round limit, and a particular syntactic change can trigger an
unsupported native reduction even on well-typed input.

These statements concern the LeanPort
Rocq checker at `5aaf5789ca978a823f2bca76d8882281b61cdf79`.
There are two distinct results. The operational theorem accepts
untyped, arbitrarily annotated programs. The typed theorem proves
termination up to the round limit and result preservation in a
certified fragment. The latter theorem excludes the arbitrary
divergent programs used in the former.

## Operational semantics

Use a nonempty list w of [frames](PolicyLink.v), outermost first.
Each names a monomorphic declaration with a painted arrow signature.
Its body, when present, is the identity or a lambda returning a
closed local arrow term. Heads need not share a domain or codomain.
The hypothesis `known` checks the concrete lookup, including the
stored form, and the scope of any replacement. An assumption has no
stored body. Definitions open even with `HintOpaque`. Theorems open
too. Assumptions and opaque declarations stop. The last distinction
is between the hint on a definition and the declaration kind.

The seed x may be any [ArrowMachine.program](ArrowMachine.v). It
has a scoped lambda term, arbitrary arrow-tree annotations and
variable slots without values. Its labels need no reader for the
checker method. For public WHNF, core support suffices. The usual
reader implies support. The heads have empty universe arguments.

Scan from the outside. Let j count opened heads. Only identities
continue scanning.

| First event | Selected computation or output | Effect on j |
|---|---|---|
| End of list | Reduce x | None |
| Open eraser returning s | Reduce `body s` | Count the eraser |
| Hidden head | Return its full suffix applied to x | Leave this head uncounted |

For method fuel f+1 the initial depth requirement is f ≥ 2 if the
first head is an open identity with a nonempty suffix, otherwise
f ≥ 1. Require also **j strictly below the round cap**. Missing
either condition gives `Decline OutOfFuel`. Otherwise a selected
local computation uses the local core at depth f, which may itself
run out of fuel. See [PolicyRounds.method](PolicyRounds.v) and the
public normal-mode version. This separates the two counters even
for a single identity followed by a hidden declaration.

[PolicyImage.exact](PolicyImage.v) gives the precise eventual
output relation. In either mode a local result is exactly a raw
weak-head normal form reached by a finite raw path. A hidden result
is exactly the unmodified suffix. [PolicyTrace](PolicyTrace.v)
transports local paths to labelled source paths and halting to
ordinary untyped weak-head halting under erasure. No type or
injectivity assumption is used here. See [the original
construction](../arrows/README.md) for the separate premise needed
to attach universal typing.

[PolicyScott.classification](PolicyScott.v) makes the distinction
precise for the two-branch diagonal test. Fix the environment, mode
and frames. Allow any choice of arrow annotations for each whole
test, subject only to erasing back to that test. For each closed
candidate decider, the classifier equations hold iff the round
budget fails or the scan does not forward the input. In these cases
every observation is constant, even if deciding whether a fixed
replacement terminates would be hard. When the input survives,
[Scott.no_decider](../safety/Scott.v) rules out every closed candidate.
The proof addresses the specified tests. It gives no external
decision procedure for Lean typing.

[PolicyGap.gap](PolicyGap.v) uses one certifiable table. Repeat its
open identity 100,000 times around a local identity. No depth fuel
produces a normal-mode answer. Eager mode returns the local identity.
The two caps are 100,000 and 1,000,000. The proof works through a
general formula in the repetition count. It does not unroll the
large application or assert that the public type checker accepts
a particular large fuel on that application.

## From admission to typed results

[LinkedRun.admission](LinkedRun.v) starts with a realizable
environment partitioned into the supported chunks. Extend it with
a successfully checked [SpineRun](SpineRun.v) history. Each step
is a value declaration whose named operators are already present.
Other steps may themselves contain arbitrary heterogeneous spines.

A queried frame can be an import with the specified lookup, or
its declaration can occur anywhere in the batch. Its replacement
must be closed. Calls can repeat and be reordered.
[PolicyHistory](PolicyHistory.v) proves that freshness preserves
every such lookup. The new environment has a certified declarative
interpretation. In it, take **any public check** of a nonempty
linked expression at a painted arrow tree over a painted local
telescope, with empty universe parameters. The theorem proves all
of the following.

* Public normal WHNF succeeds at some depth fuel iff the counted
  heads fit under the normal cap. Each checker method separately
  satisfies the corresponding iff for its mode.
* Every accepted result has a concrete residual representation.
  It consists of a still-linked suffix, possibly empty, and a local
  term. It is definitionally equal to the original at the original
  type in the certified interpretation.
* For that representation, public `check` of the result at the
  original type succeeds **exactly** from `LinkedCheck.check_cost`
  onwards. Public `check_defeq` comparing the original and returned
  expressions succeeds exactly from `LinkedCheck.compare_cost`.
  These are independent thresholds. No assumption that the input
  checking budget is sufficient for both appears in the result.

The proof needs no assumed delta equations, source scope or local
termination hypothesis. [LinkedDelta](LinkedDelta.v) recovers the
equation from a certified chunk and actual open lookup.
[LinkedBeta](LinkedBeta.v) uses safe beta reduction, including
substitution into a closed replacement. [LinkedFold](LinkedFold.v)
composes those equalities at the original type and also recovers
typing for the seed. [LinkedTrace](LinkedTrace.v) uses typed local
normalization on the selected branch. Its `local_image` proves the
local declarative weak-head path and normality for every pattern
parameter. For a hidden head the result is a retained expression.
The full chain is related by declarative **equality**. The theorem
does not assert that each global unfold is a declarative beta step.
[LinkedCheck](LinkedCheck.v) connects the residual to the public
interfaces.

## A boundary case with a convertible argument

One cannot silently enlarge the seed language to arbitrary named
values. For any arrow tree b let C be b → b. First admit a named
identity of type C. In separate histories admit either of these
operators of type C → C.

| Operator name | Declaration |
|---|---|
| `Lean.reduceNat` | Definition returning its argument |
| `Lean.reduceBool` | Opaque constant function returning the inline identity |

In each history apply the operator first to the named identity and
then to its inlined body. [PolicyNative](PolicyNative.v) proves
public batch acceptance at sufficient fuel and certifiability.
[PolicyNativeType](PolicyNativeType.v) proves that both applications
pass public checking from `BottomSelfPublic.bind_fuel b` onwards
and gives declarative equality. [PolicyConversion](PolicyConversion.v)
proves that public conversion succeeds exactly from `fee C C`.

Nevertheless WHNF of the named case declines at every fuel. From
fuel two the reason is `UnsupportedExpression`. At that same fuel
the inline argument already succeeds. Both methods and public
WHNF exhibit this split. LeanPort checks the native name on an
application to a bare constant before deciding whether to open the
operator. The branch can therefore fire even on the opaque eraser.
This is a coverage limitation. The comparison and admission results
provide no counterexample to type soundness.

## Experiments and next checks

Run `node policytrace.mjs --check` for 346,632 finite comparisons
over 1,111 words plus ten long boundary cases. The JavaScript
evaluator and its predictor are experimental. For finite checks
against LeanPort, write `node policytrace.mjs --emit` to
`PolicyCases.v` in a fresh working directory, compile under
`-Q . Joint` with the pinned `-Q path/to/LeanPort LeanPort`,
and run recursive `rocq check` on `Joint.PolicyCases` with the
same paths. This emits one admission and 103 examples covering
2,472 outcomes. Both local extractions checked them. The generated
file has SHA-256
`d4e72ba3c0eb41d70d965a22e09e580224e991318c2223f2741aa0fbdca3509b`.
These examples are separate from the [paired theorem audits](REPLAY.md).

The next generalization is a bare named seed with a certified local
body. Test the hook at the innermost visited application only.
A preceding hidden head or eraser must bypass it. Account separately
for the seed's own delta round if it is reached. Try both opaque and
open seeds and distinguish unsupported native calls from genuine
depth and round exhaustion. A second open question is how far the
typed result extends to stored bodies that themselves call earlier
declarations. Track the checked history order for that induction.
