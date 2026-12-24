# What a reached dual call proves

[MixedPublic.public](MixedPublic.v) extends the earlier
[Direct result](NESTED.md) to histories where a second generated
recursor may also fire. The public evaluator decides which calls
are reached. No auxiliary execution trace, test on the written
indices, or premise on an inferred output type is needed.

## Scope

The input is readable and the executable local slots in scope are
assumptions. The environment has a certified [chunk history](PrefixMatchStream.v).
If it contains the project's singleton, its schema must be Direct.
Ordinary declarations and the dual block can appear in either order
around Direct, subject to the history invariant. The theorem includes
dual-only and ordinary-only histories. [MixedLookup](MixedLookup.v)
recovers the sibling constructor entries and the structure checks from
the parse, history and name uniqueness. Finding Direct in a certified
history is enough to discharge the singleton restriction.

For any successful public WHNF call returning y, the theorem supplies
a positive least fuel m. Every lesser budget declines with OutOfFuel,
and every budget from m onward returns exactly y. The output is readable
and in weak-head form for the **empty** pattern relation. For every
typing of the source in a valid context, its reading and the output
reading are definitionally equal at that source type. Raw success
cannot discharge the source typing premise. For the internal evaluator
[rectangle](MixedPublic.v) gives the exact separate thresholds on
outer rounds and recursive depth.

[MixedLoop](MixedLoop.v) factors the calculation through one round's
cost and a typed equation. Both recursors pay for an entire nested
major and for the first round of the chosen continuation. If the
major misses, the original application survives, including its
original major. [TwinCore](TwinCore.v) handles the two nullary
constructors. [MixedActive](MixedActive.v) checks each kind of
dispatch, and [MixedReflect](MixedReflect.v) recovers the cost and
equation from successful core execution by induction on depth.

## Three level expressions, one dependent call

The dual family B takes a Church selector at level v. Its two
constructors L and R have respective indices P and Q. Its motive can
depend on the selector and the major proof. The executable dispatch
looks at the constructor and ignores the supplied selector. Even
the level expressions of the recursor and constructor can differ.

[TwinHeadCore](TwinHeadCore.v) proves simultaneous cancellation of
both the head and the argument of type-valued neutral applications.
When erasing a polymorphic constant, two instances can turn into
**different** variables. The generalized lemma keeps that case.
[TwinHeadSchedule](TwinHeadSchedule.v) carries the invariant through
schedules, definitions and replacement by a well-formed
theory with the same derivable typed equations that preserves the
tracked constant lookup when present. [TwinHead.across](TwinHead.v) recovers both universe
equivalence and argument conversion for the dual family in every
certified chunk stream containing its generated recursor.

[TwinStep.computes](TwinStep.v) recovers universe agreement from typing,
moves the major to the recursor's universe and proves equality to the
actual chosen branch. The proof uses irrelevance only after identifying
the correct fibre. It permits arbitrary trailing arguments and a
computed major in [tail](TwinStep.v).

For the call with recursor level v, selector i at j, and constructor b
at w, [TwinSpectrum.exact_call](TwinSpectrum.v) proves that **some**
typing exists exactly under all of the following conditions.

* The motive and both branches have their required types at v.
* All three levels are scoped and v, j, w agree under every valuation.
* The chosen selector matches the constructor, or v is equivalent to zero.

This conclusion permits arbitrary well-formed local contexts and
arbitrary certified histories with the dual entry, including the
other singleton shapes. [TwinSpectrumOpen.open_exact](TwinSpectrumOpen.v)
shows that in any well-formed environment with DefEqInjectivity,
an open-context P ≡ Q at some type forces the selector level to be
zero. Its separating test extends the context by a fresh sort variable.
It works even if the old context has no closed substitution.
[TwinDecision.exact](TwinDecision.v) decides the level and selector
part on a finite grid. See [the smaller uniform test set](RAYS.md).

## Alternating calls

[MixedExample.all_depths](MixedExample.v) uses the actual seven-action
[BodyChecks](BodyChecks.v) history and an assumption x : Prop. Let L
be the left constructor at level one. A dual call maps L to C x,
using a motive returning the singleton family B₁ x. A Direct call
maps C x back to L. A final Direct call instead returns the stored
field at Prop.

    t₀     = L
    tₙ₊₁   = pop (push tₙ)
    eₙ     = answer (push tₙ)

Every eₙ is typed and definitionally equal to x at Prop. The least
public fuel is **5 + 2n**. At n = 2, fuel 8 declines, 9 succeeds,
and checked equality succeeds at 24. In the single-pair controls a
crossed selector and a constructor at level zero both compute x at
fuel 5, but checked equality at 24 rejects them. A different spelling
max(1,0) of level one succeeds. [MixedStream.seven](MixedStream.v)
retains the public theorem after any batch accepted by the
[lazy preparation procedure](LAZY.md).

[Independent tests](mixed.mjs) exercise an untyped de Bruijn
interpreter. They check 16,924 terms at 321,370 budget pairs, including
6,832 terms reaching both eliminators, plus a matrix of 36 level
pairs. They make no claim about typing or kernel acceptance.

## Limits

The theorem excludes Hidden and Wrapped singleton dispatch and does
not establish termination. A Hidden owner passes the structure test,
so an inference callback can intervene on a neutral major. The
[active-pattern counterexample](WRAPPED.md) explains why the empty
pattern condition on the returned value matters. No accepted
collapsing history has been obtained.

[Replay instructions](REPLAY.md). Both acceptance flags remain false.
