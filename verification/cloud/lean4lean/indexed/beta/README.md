# When precomputing a beta step changes its cost

LeanPort consumes a visible prefix of lambdas together. Under an
outer lambda, its parameter can stand for a lambda that will
lengthen that prefix when the function is called. Here is a
counterexample in raw syntax. Let I be the identity and take
the body below under a binder for x.

    (fun y => x) I I

1. Open x with I. Both lambdas are visible in the same batch.
   At local core fuel two, the result is I.
2. Contract the apparent batch in advance. This leaves x I under
   a metadata layer for the charge. Open x with I and the result
   at fuel two is out of fuel.

[Batch.missed](Batch.v) proves these exact statements about
whnf_core_method for both modes, either cheap flag, and arbitrary
environments, contexts and parameters. This example concerns raw
operational cost. The [separate admitted pair](../total/Complete.v)
shows why beta matters at publicly checked sites.

## A sufficient guard

Only inspect a spine headed by a literal lambda. While there are
arguments and visible lambdas, traverse one binder and consume one
argument. If arguments remain when the traversal stops at a variable,
reject the contraction when its index is the number of binders
traversed. That variable names the parameter about to be replaced.
With no arguments left, the batch size is fixed.

[Batch.collect](Batch.v) proves commutation under this guard.
It uses ArrowReader.many_cons and [Swap.exchange](../zeta/Swap.v)
for simultaneous substitution including loose indices. Every
accepted batch costs one local step, independent of its length.
For one argument the guard always allows a literal lambda. This
covers the inner redexes of the two admitted examples.

The bounded transformer mixes metadata, lets and guarded batches.
Batch.inside preserves the actual core method after substitution
for the outer parameter. Batch.beta and Batch.rounds give the
corresponding step and whole round equalities for the application
of that outer lambda. Batch.uses preserves any predicate on written
dependencies. This supplies the local facts needed to lift the
operation to tables. The [current public planner](../total/Sites.v)
still uses only the let and metadata transformation.

**Do not iterate until stable on arbitrary input.** Batch.no_bound
shows that every further step on raw Ω changes the result by
leaving another metadata layer. No claim is made that this Ω passes
declaration checking. A bounded beta budget can instead coexist
with the [exact let depth](../total/Grade.v).

## Finite cross-check

Run `node batches.mjs` from this directory. In 30,000 generated
lambda spines the guard allowed 28,701 and none of these changed
their batch size or result after accounting for substitution.
438 of the remaining cases grew a longer visible prefix on opening.
The experiment is separate from [the two recursive checks](../REPLAY.md).
The guard is sufficient. Some rejected cases are benign for
particular parameters.

Next lift Batch.rounds and Batch.uses to the original environment
using the split between the planner and the actual continuation in
[Head](../zeta/Head.v) and [Factor](../zeta/Factor.v). Check native
interruption and public support. Require a conclusive split of the
two admitted beta examples before claiming a stronger reader.
Keep `full_port_complete=false` and `proof_acceptance=false`.
