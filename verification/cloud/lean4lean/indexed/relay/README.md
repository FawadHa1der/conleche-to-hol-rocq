# When the probe computes weak head normal form

For a closed lambda term with an arbitrary arrow tree on each binder,
a bounded probe can recover the **exact public LeanPort answer**.
Its residual syntax stabilizes exactly when the unlabelled program
halts at weak head. This is a theorem about raw terms. Two further
results concern public checks. A family of checked graphs has a
direct declarative translation of its original definitions, and
there are checked sites where even an unbounded search through
these probes misses a successful evaluation.

## The raw computation

[Machine.exact](Machine.v) puts the closed body under an unused
parameter in the two-row environment `Twins.env`. Probe the word
`[c]` with the same budget k on both rows. For every environment,
parameter list and context on the **payload** side,

    observe k t = decode (whnf (S k) env ps g (body t)).

Here `body` uses the bottom interpretation of the leaves. Decode
maps a successful y to `Some (Pause true y [])` and failure to
`None`. In this fragment each application has a lambda at the
head of its spine. Closedness prevents the guard below from
rejecting it. A batch stays inside the closed fragment and costs
one unit. The extra unit observes the final lambda. The answer
retains all tree labels in y. The theorem does not require the
two rows or the input program to typecheck.

[Diagonal.adjacent](Diagonal.v) shows that equality of consecutive
full residuals at k and k+1 already gives stationarity from k on.
Keeping the metadata is essential for detecting progress on Ω.
By `universal` and `segmented`, eventual stationarity and eventual
termination of the segmented analysis both coincide with
`wh_halts (forget t)`. Permanent uncertainty at this site is
equivalent to failure to halt. For any labelling preserving erasure,
apply this construction to p applied to its own Scott code.
`obstruction` and `no_probe_classifier` rule out a closed internal
Scott classifier for stability and for eventual observation.
The formal quantifier is over programs satisfying `Scott.answers`.

## How far can a batch be moved?

[Rewrite](Rewrite.v) assigns a budget to each expression under an
outer lambda. It moves through metadata, head lets and batches of
visible lambdas using [Batch](../beta/Batch.v). Each early beta batch
leaves a metadata charge. Suppose d lambdas were consumed, arguments
remain, and the residual head is bound variable d. That head is
the outer parameter. Substituting a lambda for it could have extended
the batch without a second charge.

[Optimal.exact](Optimal.v) proves a biconditional on literal
lambda-headed application spines. The guard passes exactly when
the charged shortcut agrees locally for every substitution and
fuel. This holds for either policy, either cheap flag, and arbitrary
environments and contexts. Every rejected spine has a closed raw
counterexample at local fuel two. A tower of lambdas discards the
remaining arguments in the original batch. The shortcut has already
spent fuel and fails. These general witnesses have no typing premise.

[Guard](Guard.v) supplies a separate checked instance. Write b for
the bottom identity type, arg for that identity and fn for identity
on b. Under an outer x of type b → b, compare

    (fun y : b => x) arg arg
    metadata (x arg)

Both declarations, their common query z fn, and the equality test
between the two outer functions pass at checking fuel 12. Public
WHNF returns arg exactly from fuel 3 in the first case and from
fuel 4 in the second. The guard correctly blocks the shortcut.
The price of staying conservative is visible here. On the original
row and word [z], `Meter.probe` returns None at **every** depth.

## From a plan to a public result

[Operational](Operational.v) separates planning on the rewritten
table from continuing evaluation in the source environment.
[Plan.admitted](Plan.v) proves equality with public WHNF at every
fuel after successful declaration checking from empty, including
support checks and stopped residuals. The method equation covers
both policies. [Semantics](Semantics.v) transfers halting reflection
and Scott tests at conclusive sites for erasure-preserving labels.
[Later](Later.v) gives stability under successful later admission
for a previously checked query, with conclusiveness required for
the replacement results. [Increase](Increase.v) proves that raising
budgets pointwise preserves conclusive observations on ordered tables.

[Segment](Segment.v) saturates head lets and metadata before and
between at most n guarded beta batches. It computes the least
ordinary depth that gives this result. [SegmentStop](SegmentStop.v)
detects terminal residuals by comparing successive metadata counts.
A nonterminal residual strictly increases the count. Once terminal,
the returned depth is the least depth of permanent stabilization.

[Meter.start](Meter.v) at n = 0 recovers the earlier
[head-let table](../total/Complete.v). On ordered tables `cofinal`
shows that each particular answer attainable with some function from
bodies to budgets is attainable at a finite n, and conversely.
One batch distinguishes the earlier pair hidden behind a beta redex.

[Strict.obstruction](Strict.v) extends this to **every** h. Use just
two declarations and the same closed identity query, all checked
at fuel seven. The two sites agree on every word exactly for n ≤ h.
Above h, [c] passes the payload on one side and returns a lambda
on the other. Only the first reflects raw halting. Even different
budgets chosen by inspecting the two bodies fail to separate them
when both stay at or below h. The checked equality of the earlier
unpadded pair is not assumed for the padded family.

## Certificates for the original forwarding graphs

[Graph](Graph.v) puts k+1 identity applications around each row.
[GraphCert](GraphCert.v) and [GraphTrace](GraphTrace.v) construct
a certified history and a trace in the **original** environment.
Each forwarding step uses a delta step, the outer beta step and
k+1 identity beta steps. [GraphTyped.exact](GraphTyped.v) covers
open labelled inputs in a bottom-compatible telescope. Installation
and checking succeed exactly for a valid graph, a word using visible
rows, sufficient checking fuel, and the specified compatible type.
`correspondence` and `source_trace` give equivalent formulations
using certified declarative typing and the direct trace.

The checking threshold is independent of k. The meter needs k+1
batches to see each row. For the identity query, the method at
either policy requires d strictly below its round limit and at
least the following fuel, where d is the expanded forwarding count.

| d | 0 | 1 | ≥2 |
|---|---:|---:|---:|
| Fuel | 1 | k+3 | k+4 |

[GraphRun.closed](GraphRun.v) for a closed raw payload requires both
the normal round bound and weak-head halting for eventual success.
[GraphResult](GraphResult.v) for a checked query discharges the
halting premise and identifies the entire set of successful outputs
with direct payload evaluation under that bound. In every original
certificate, `preserves` reads back each output at the same type,
definitionally equal to the original call and in weak head normal
form for every pattern. These certificates cover this graph family.
The raw universal computation theorem does not supply such a
certificate for an arbitrary program.

## Independent experiment and next test

From indexed, run `node relay/check.mjs`. The fixed seed covers
24,000 closed applications (11,985 answers and 12,015 exhaustions),
24,000 open spines (21,597 allowed and 2,403 rejected) and 49 depths
for identity stacks and Ω. Every rejection had the predicted witness.
The first closure evaluator delayed older bindings that direct
substitution had already exposed. The regression `older` takes three
batches, while the faulty variant takes four. The corrected evaluator
agreed with substitution throughout. This finite experiment omits
types and admission. See [REPLAY](../REPLAY.md) for proof checks
and [BinaryCost](../binarycost/README.md) for the width bounds.

Next, restrict the raw site to a closed derivation of the compatible
type. Combine `DLeafRealize.normal` with `Machine.halting` and the
adjacent test to extract the least successful budget. Audit admission
of the surrounding two rows separately. The open body in `Guard`
shows why extending such a result to all admitted sites would fail.
