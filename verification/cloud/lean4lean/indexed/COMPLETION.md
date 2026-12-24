# Where a successful public call stops

A public weak-head result can still contain arbitrarily many active
reductions. There is nevertheless a precise relation to the normal form.
[JointPublic.public](JointPublic.v) proves that the public result lies
on the unique terminating active computation. If any work remains, only
the demanded major of a stuck eliminator needs to change.

## Hypotheses and conclusion

Take a raw declaration environment `ds` that satisfies all of the following.

* [chunks](PrefixMatchStream.v) builds the list from the supported
  generated blocks and ordinary declarations.
* [certified](PrefixMatchBridge.v) supplies a successful scan, a well-formed
  declarative history and `DefEqInjectivity` in its final environment E.
* [allowed](MixedLookup.v) restricts any generated singleton recursor
  present to Direct. The dual recursor can also be present.

Assume a source e with reading X at depth d under parameters ps, and
assumption slots for the first d entries of the executable context.
Suppose `whnf f ds ps g e = Accept y`. Then there are a positive least
fuel m ≤ f, a reading Y of y, and a Z such that

1. every public run below m declines with `OutOfFuel`, and every run
   from m onward accepts exactly y,
2. X reduces to Y and Y reduces to Z under LeanPort's `VWHRedS` with
   [the lookup-based rules](JointPatterns.v),
3. X is accessible for these steps. From any intermediate W reachable
   from X there is a path to Z, and W is in `VWHNF` iff W = Z,
4. for every valid context G at the parameter count and every typing
   of X at T, X and W are definitionally equal at T, as are W and Z.

Items 1–3 do not need a source typing. A separate
[preservation theorem](JointSafety.v) applies directly to any active
path in certified chunks. No public call or `allowed` premise is needed
for that theorem. Its relation still includes only the specified rules.

[JointStream.install](JointStream.v) transports the conclusion through
a positive batch preparation with any reliable comparison method.
`seven` specializes this to the seven-action [BodyChecks](BodyChecks.v)
history and the [resumed binder comparison](RESUME.md).

## How the path is recovered

* A Direct rule uses the actual recursor and constructor lookups.
  A dual rule needs all three lookups. A delta rule needs a transparent
  declaration and a closed reading of its stored body. Universes are
  instantiated at the occurrence. A raw iota step does not compare the
  written selector, index or universe expressions.
* [JointPatterns.shape](JointPatterns.v) proves equivalence to the
  explicit step relation in both directions. [JointNormal.unique](JointNormal.v)
  proves determinism without a history or typing premise. The lookup
  requirements rule out any competing delta step at a demanded
  recursor prefix or matching constructor.
* [JointRoute](JointRoute.v), [JointCore](JointCore.v) and
  [JointLoop](JointLoop.v) follow a successful execution through beta
  batches, forced major calls, branch selection and transparent head
  unfolding. A missed constructor test returns the original application.
  [JointStop](JointStop.v) and [JointIdle](JointIdle.v) show why
  completing the ignored work cannot turn that miss into a hit.
* In [JointRest.repair](JointRest.v), replacing one demanded major by
  its normal form preserves the head, the number of arguments and all
  other arguments, including surplus ones. Repair permits a zero-step
  replacement. If Y differs from Z the replacement is nontrivial.
  The resulting spine has width at least four, or five for the dual head.

[JointChecks.all](JointChecks.v) tests every depth n of the earlier
alternating, open [mixed example](MixedExample.v). The answer is the
variable at slot zero, typed at Prop. There are 3n+3 active steps and
the public threshold is 2n+5. `raw` also gives the three-step path for
either selector and every readable constructor level. The earlier
`MixedExample.controls` rejects the crossed selector and the wrong
universe in checked conversion.

## Three independent cost measurements

The following witnesses use the admitted Direct block and the earlier
[Direct pattern](WrappedRunPattern.v). They require no conjectural
collapse or axiom. They distinguish the costs of committing a prefix,
finishing a residual, and recursively inspecting a neutral argument.

| Family | Least public fuel | Active steps to returned reading | Further active steps to normality |
|---|---:|---:|---:|
| [DebtSplit.realize](DebtSplit.v), any p,n ≥ 0 | 4 | p+1 | n+1 |
| [DebtStuck](DebtStuck.v), rerun the returned term | 3 | 0 | n+1 |
| [DebtDepth.realize](DebtDepth.v), any k ≥ 0 | k+1 | 0 | 0 |

[DebtBatch](DebtBatch.v) feeds a tower of binders equal arguments.
The public evaluator collects a whole tower in one beta batch.
A second tower inside a major evaluates to a variable, so the
constructor test fails and the stored major survives. In the last
row every level of nested Direct instead has to inspect an already
neutral major. Thus neither public fuel nor active step count alone
bounds the other in this typed fragment.

## Limits and independent checks

This is a forward implication from public success. The
[switch-tree image](SWITCH.md) has a converse. Outside that image the
loop's fixed round limit and the behavior of unsupported operations
must still be accounted for. The proof uses `VPatRel` directly.
The [obstruction to PatternParams](WrappedRunPattern.v) for the
lambda-abstracted equation remains.

[active.mjs](active.mjs) independently compares a one-step evaluator
and a batched strategy with a finite round cap. Its 69,045 runs include
29,808 nonempty residuals, plus 960 fixed-depth controls. These are
untyped experiments. See [replay](REPLAY.md) for the separate kernel
evidence. During proof development, unconstrained repeated inversion
on a reader equation was interrupted. Restricting it to the actual
application and named-head cases gives the terminating proof in
`JointStop`.
