# What a head let costs

A head let can hide a forwarding path. It can also hide the
difference between evaluating an argument and returning a lambda.
[LetCases](LetCases.v) gives two public examples. Write x for the
outer argument. The two bodies are

    let y := x in x
    let y := x in (fun z => y (y z))

Both two-declaration batches pass LeanPort admission from empty
at fuel seven. Both pass the same closed identity check. The two
definitions pass the executable check_defeq test at fuel twelve.
Yet the first site reflects weak-head halting of every closed raw
replacement with any erasure-preserving arrow-tree labelling.
The second succeeds even on Ω. The replacement experiment has
no premise that the new input passes the identity's type check.

[LetCases.all_words](LetCases.v) proves the previous metadata
probe gives the same outputs on every external name sequence for
the two sites. A single head-let contraction distinguishes them.
There is [a least sufficient depth](../total/README.md) for each
table and a counterexample for which no depth suffices to decide
reflection.

## The operational correspondence

[Sweep](Sweep.v) transforms just monomorphic definitions whose
value is a lambda. Under this binder, spend one unit of analysis
depth to cross metadata or to instantiate a head let. In the
latter case leave a metadata layer in its place. Stop on every
other head or on exhausting the analysis budget. This models the
one local fuel decrement of a let. The step consumes no extra
outer WHNF round. Analysis depth, WHNF fuel, round limit and the
fuel used for declaration checking are distinct parameters.

* [Swap.exchange](Swap.v) commutes the enclosing substitution
  with let contraction on arbitrary LeanPort expressions, including
  loose de Bruijn indices. [Sweep.inner](Sweep.v) and
  [Sweep.beta](Sweep.v) use it inside the actual checker step.
* [Head](Head.v) and [Factor](Factor.v) follow the translated
  forwarding path while resuming evaluation against the original
  declarations. Replacing the entire evaluator environment would
  require extra justification for the residual. [Plan](Plan.v)
  uses binary summary costs and stops for native callbacks.
  Its method theorem covers both policies. Its admitted theorem
  equates the planner with public whnf, including support preflight,
  for arbitrary payloads, contexts and fuel after successful
  admission from empty.
* [LetCases.native](LetCases.v) tests a native callback in an
  initializer. Discarding the value succeeds at fuel two. Using it
  exhausts fuel two and declines as unsupported at three. The
  checker still rejects a discarded ill-typed value. A discarded
  unsupported literal can also pass the internal WHNF method while
  public whnf declines. These distinctions survive the named tests
  where specified by LetCases.named.
* [Endpoint](Endpoint.v) and [Extension](Extension.v) prove exact
  round and method equations on conclusive paths for local programs.
  A checked query preserves its probe under a later admitted batch.
  For a conclusive site the WHNF equality holds for local program
  replacements at every fuel. No general preservation of arbitrary
  unchecked lookups is assumed.
* [Oracle](Oracle.v) interprets conclusive probes. Pass is equivalent
  both to reflection and to success on identity with failure on Ω.
  Each other conclusive result has constant success behavior. For a
  closed Scott candidate the answer condition holds exactly in that
  constant case, where the test cannot distinguish its branches.
  This transfers the earlier diagonal obstruction to the actual site.
  [Refinement](Refinement.v) preserves every conclusive result on
  ordered tables as depth increases. Depth zero recovers the old probe.

## Public checks and translated typing

[LetGraph](LetGraph.v) installs a forwarding word as a let
initializer and returns its value. Its self-comparison of the
intermediate type is accounted for even on the empty word.
[LetAdmit.public](LetAdmit.v) characterizes public acceptance
exactly by validity, the previous graph fuel threshold and the
returned environment. The charged identity query is also exact.

[LetTyped.old and peeled](LetTyped.v) prove that both earlier
history readers fail for every nonempty table in this family.
One contraction per row suffices, then metadata erasure gives
the original composition graph. [Reader.recover](Reader.v)
recovers names, signatures and soundness. The declarative
equations come from **translated** histories. In particular
[LetTyped.word](LetTyped.v) gives a common trace length for
an arbitrary visible word, translated identity typing, semantic
trace and a method equation in the actual let table at every
arrow tree, policy and fuel. No rule admitting general recursion
or typing arbitrary replacements has been introduced.

## Joint prices with three budgets

A row with no body references has price one. A forwarding row
has price one plus the sum of the referenced prices, counting
multiplicities. Share one table among the requested singleton
queries. Count body references, maximum references in a row
and declarations separately. The external queries are free.

[Enumerate.bounded](Enumerate.v) decides feasibility for any
finite target list, width k, at most n+1 rows and at most c body
references. Each transition spends a reference on an unfinished
word, with an option to finish the row. Unused budget can remain
in an unfinished word. One initial empty word suffices. Taking
k=n=c decides the problem with only the total expense constrained.

* [Gaps](Gaps.v) proves the first missing positive price below
  the peak. Through five references there are no gaps. At six the
  peak is 16 and only 14 is missing. Seven suffice via the prices
  1, 2, 5, 11, 14. The old necessary test accepts 14 at six for
  every recursion depth. At three references 3 and 5 are separately
  attainable but cost four together.
* [JointTest](JointTest.v) and [Trade.public](Trade.v) carry the
  decision to arbitrary admitted environments at any sweep depth,
  for positive targets. Charge the references recognized after
  sweeping and stripping. Allow a nonempty final residual. The
  query count measures expansion even when round limits stop
  the actual run. [Trade.translate](Trade.v) gives the equivalent
  feasibility test on the typed let family.

For the four demands 99,999, 100,000, 999,999 and 1,000,000,
[the total optimum](../forty/README.md) is 40. At this budget
[Trade.frontier](Trade.v) proves the entire joint boundary.

| Maximum width | Minimum rows |
|---|---:|
| 0, 1 or 2 | Impossible |
| 3 | 20 |
| 4 | 18 |
| At least 5 | 16 |

[Cap](Cap.v) computes a sharp upper bound from available rows and
references. [Demand](Demand.v) works backwards from a simultaneous
weighted demand. Group the occurrences supplied by the latest row
and pass their combined multiplicity to each operand. [Prune](Prune.v)
bounds the remaining sum by the peak and checks divisibility for
equal weights. Its rejections are sound. [Lower](Lower.v) excludes
99,999 within 31 references using 11 unrestricted rows, 12 rows of
width four or 14 of width three. [Rows](Rows.v) requires at least
four more rows above this cut and [FourRows](FourRows.v) at least
five for width at most four. [Ternary](Ternary.v) rules out width
two at 40. Its witness and [Small](Small.v) attain all three corners.

## Reproduction and limits

From this directory, run `node search.mjs` for the forward
multiset search and `node lets.mjs` for the finite syntax tests.
The latter uses 25,000 substitution cases and 129 pairs of
let stacks. Omitting lifts can make both orders agree on a
captured variable. An independent expected-index test detects
that shared error. Both scripts are experiments. See [REPLAY](../REPLAY.md)
for assumptions, kernel transcripts and reproduction instructions.

The [marker collapse spectrum](../MANY.md) has different inputs
and costs. Nothing here discharges the selector hypothesis S(1).
Keep `full_port_complete=false` and `proof_acceptance=false`.
