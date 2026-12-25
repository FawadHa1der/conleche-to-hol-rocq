# What happens after the last forwarding call?

## Two definitions the old measurements cannot distinguish

[Twins.counterexample](Twins.v) builds two environments from empty.
Each has two definitions. The second calls the first. Write B for
the bottom leaf, A for B → B and M for one LeanPort metadata node.
The first definition, of type A → A, is one of

    plain = λf : A. M(f)
    eta   = λf : A. M(λx : B. f x)

Both batches and the same closed query on the identity at B pass
public checking at fuel 7. LeanPort's executable `check_defeq`
also accepts the two bodies at fuel 12 in the empty environment.
Their full binary forwarding tables agree. At every name, both
the original instruction reader and the first suspended-value
reader agree. At every word the two quick classifiers agree.
On the relevant query both return an inconclusive answer.

Now keep the two call sites fixed and replace the identity with a
raw encoded program. Pick **any** assignment of arrow-tree binder
annotations preserving erasure. With plain, success at some fuel is
equivalent to source weak-head halting on every closed program.
With eta, even Ω returns an abstraction at fuel 3. The metadata
wrapper is significant for the analysis. Stripping it without
charging depth would give an incorrect evaluator equation.

Thus no predicate of the forwarding table alone can characterize
halting reflection for these publicly installed, checked sites.
This is an obstruction to a particular summary. It says nothing
about the decidability of stronger analyses. The replacement Ω is
raw. Neither it nor all replacements are asserted to pass typing.
In particular this does not exhibit inconsistency, divergence of a
well-typed Lean program, a hostile selector admission or S(1).

## Exact execution

* [Resume.resume](Resume.v) factors a finite forwarding path in
  an arbitrary environment. At a first native interruption it
  charges that position. Otherwise it charges the prefix and resumes
  the actual evaluator on the entire residual word and argument.
  It retains both the remaining rounds and the pending beta step,
  which changes depth requirements. No grammar is imposed on the
  continuation. [Compressed.admitted](Compressed.v) implements the
  equation on public tables using binary costs and alarms. It caps
  them at the round limit before converting to unary. It still runs
  the residual checker. The method equation covers both policies,
  and the public equation includes fuel zero and support preflight.
* [Suspend](Suspend.v) recognizes a monomorphic definition whose
  outer lambda has an immediate lambda, Pi, natural literal or
  Sort 0 body. After d forwards, a safe supported argument gives
  the instantiated body exactly when d+1 is strictly below the
  round limit and depth fuel is at least 2 for d=0 or 3 otherwise.
  [Interrupt.accepted and interrupted](Interrupt.v) remove the
  safety assumption and include the native test at the last call.
  A hook can fire before there is room for the final beta step.
* [Eta](Eta.v) works through the earlier [MixedCases](../MixedCases.v)
  example and a newly admitted forwarding call. The open variable
  0 moves to 1 beneath the fresh lambda. [Controls](Controls.v)
  checks the last round, public support, native names, a metadata
  case and an expansion count of 2^65−1.
* [Probe](Probe.v) preserves each prior conclusive answer. Its
  additional observation stores a body, suffix and whether the beta
  round fits. For supported local programs it characterizes all
  possible outputs and halting. On conclusive words the identity
  versus Ω test is equivalent to halting reflection for all scoped
  programs with erasure-preserving annotations. Its remaining
  boundary is exactly an in-budget unknown head that also fails
  the suspended-value test. The raw decision permits cycles.
  The binary implementation requires chronological order, implied
  by successful admission from empty. Extension preserves the
  suspended method result for safe payloads even if the suffix
  was initially untyped. The public stability theorem for all
  conclusive cases starts with a checked call.
* [Metadata](Metadata.v) handles a different endpoint, a singleton
  residual whose body returns its argument through h+1 metadata
  wrappers. It uses one unfolding round after the forwards and
  gives the local evaluator depth fuel minus h+2 (saturated at 0).
  When the beta round fits, the exact output relation and halting
  behavior of a supported local program survive. This theorem is
  separate from Probe. The two tables in Twins show why that
  boundary must be handled with additional information.

## All arities and simultaneous queries

Count the forwarding calls before the continuation on a **singleton**
query. Bound the word length of each recognized forwarding body by k.
Other declarations can block expansion. Let P be any family of desired
counts. One public table of n rows realizes P exactly when a circuit
starting at 0 can cover P with at most n gates. Each gate adds one to
the sum of at most k earlier registers, allowing repetition.

[Needed.exact_prefix](Needed.v) recovers the exact set including zero
at every chronological prefix. A blocking argument contributes its
own visited cost, with all unvisited siblings omitted. [Install](Install.v)
builds the converse table and pads unused rows. [Arity](Arity.v)
connects the two directions. Increasing the cap strictly enlarges the
spectrum at each fixed size of at least two rows.

| Arity cap | Exact criterion for one table |
|---|---|
| 0 | Every target is at most min(1,n) |
| 1 | Every target is at most n |
| k ≥ 2 | One increasing k-input addition chain starting at 1 reaches every (k−1)d+1 for d in P in at most n additions |

[Weights](Weights.v) first sorts and deduplicates the unscaled
circuit. Pad short argument lists with zeros. After scaling, every
zero contributes one, so each addition uses exactly k inputs.
[Uniform.simultaneous](Uniform.v) gives the same criterion plus
strict positivity for one typed graph. Each target selects its own
register and a trace shared across every arrow-tree annotation.
It includes a concrete check at leaf zero, exact checking fuel for
all trees and both evaluator policies. In the unrestricted result a
missing name can realize zero. An in-range identity register cannot.

Write p(0)=0 and p(n+1)=1+k·p(n). For k,n ≥ 2, the two largest
counts at size n are p(n) and p(n)−k^(n−2). They need exactly n+1
rows together. See [Second](Second.v). The [policy theorem](Threshold.v)
holds even for k=0,1. An admitted singleton forwarding to a local
program can exhibit eager-only success iff p(n) ≥ 100,000. The
same criterion gives typed identity witnesses at all trees.
Reaching a positive threshold a guarantees an attainable count
in [a,2a). Trim the number of copies at the first crossing.
This handles peaks that overshoot both policies.

[Boundaries](Boundaries.v) transfers the four binary targets
99,999, 100,000, 999,999 and 1,000,000 to one table. The exact
minimum is 26 rows for unrestricted admitted tables and for
uniform typed witnesses. Only the middle two give eager-only
success on these identity instances.

## Finite checks and follow-up

From the indexed directory run `node live/circuits.mjs` and
`node live/resume.mjs`. These are independent finite checks.
Neither script imports Rocq or implements the declaration checker.

* For k,n from 0 through 4 the first script enumerates 55,135
  chronological tables and compares whole sets of attainable
  singleton costs with circuit profiles and, where applicable,
  independently enumerated scaled chains. At k=n=4 there are
  674 profiles, 59 counts and top values 85 and 69.
* The second checks 459,270 comparisons across 135 three-row
  tables including missing names, hooks, shielding, beta, lifting
  and low budgets. At exposure it compares continuation states.
  A separate BigInt check places a callback at index 2^65−1.

For kernel evidence and replication see [REPLAY](../REPLAY.md).
Next try peeling arbitrary outer metadata from the residual body
and distinguishing projection from suspension. Preserve its depth
charge and do not reset rounds. For a nonempty suffix,
[Depth](../depth/README.md) proves the maximum charge for a block
of projections before another ordinary named call.
Test the two Twins tables first. The stronger classifier should give
opposite answers there, while preserving every old conclusive answer.
