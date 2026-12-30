# Continue from selector thresholds and executable checker failures

**Cancellation checkpoint.** Read [Closed tests and a fresh variable](cancel/README.md)
and the [illustrated article](https://fawadha1der.github.io/conleche-to-hol-rocq/discoveries/).
Run `python3 -B indexed/cancel/replay.py` from `verification/cloud/lean4lean`.
The exact dependent product field now holds for the reachable singleton.
Every closed box reduces to a constructor. Even all closed inputs together
fail to distinguish the identity and rebuild functions, although a fresh
variable distinguishes them in every well-formed extension.

**Opaque replay checkpoint.** [Public](cancel/Public.v) runs both
submissions through the unchanged checker at fuel 12. Both histories
are reachable. Only the repaired history is realizable. Both have
the very same rebuilt environment. No predicate of that environment
alone can decide history validity on these inputs. The separation
persists under identical ordinary rows if the repaired extension is
realizable. Keep evidence about the checked bodies. For certification
read Public.conditional_certification and Gap.exact_premise.

**Fresh field checkpoint.** [Field](cancel/Field.v) proves a complete
constructor test for two waiting functions and conditional cancellation
under a visibility or proof hypothesis. [OneSide](cancel/OneSide.v)
shows the one-sided test fails. [Projector](cancel/Projector.v)
classifies its fixed points. [Repair](cancel/Repair.v) builds a
well-typed replacement from the submitted value. The original remains
invalid. [Carrier](cancel/Carrier.v) shows unrestricted cancellation
even for constant motives and methods would suffice for injectivity.
Next isolate a witness for a waiting right endpoint in the smaller
context, starting from a genuine equality in the larger one. Constructor
agreement alone is insufficient.

The open target is [Fresh.fresh_test](cancel/Fresh.v), equivalent to
`DefEqInjectivity Reach.Positive.model`. Work on comparisons of functions
applied to one generic argument, removing only the extra bottom binder.
[Visible](cancel/Visible.v) constructs comparison trees on a one-sided
fragment. [Trees](cancel/Trees.v) reads them back. Arbitrary blocked
eliminations over fresh variables still need justification. Do not assume
all equalities have trees or that closed tests imply generic equality.
See [Gap.conditional](reach/Gap.v) for the certified admission consequence.
Keep both completion flags false. The separate full audit remains paused.

## Earlier Reach checkpoint

**Reach checkpoint through `3e69c170a`.** Read [Reach](reach/README.md)
and run `python3 -B indexed/reach/replay.py` from `verification/cloud/lean4lean`.
The two public calls from empty disprove general admission for readable,
realizable predecessors. Both a header and a body fail on the same
generated singleton. All three concrete oracle contracts in the pinned
LeanPort InferSoundness file fail there. [Spine](reach/Spine.v) proves
typed delta preservation for arbitrary applications over reachable
reconstructed histories.

The remaining case requires both reachability and certification.
Start at [Gate.criterion](reach/Gate.v) for the exact two expression
tests. [Gap.conditional](reach/Gap.v) turns injectivity of
`Reach.Positive.model` into a certified counterexample. Work on
[Pull.remaining](reach/Pull.v) and use [Retract](reach/Retract.v)
to distinguish generic variables from constructor values.
[Collapse](reach/Collapse.v) rules out reflecting all endpoint
equalities from the translation to empty. Keep both flags false and
leave the paused audit, Pages and scheduling unchanged.

## Earlier checkpoint

**Checkpoint following `57a0e2c71`.** [FibreCheck](fibrecheck/README.md) answers the
ordinary admission question negatively for arbitrary certified prefixes.
The example is unreachable from empty under the two admission APIs.
Continue with readable, reachable histories using `Counts.shape` to
recover generated block boundaries. Preserve the earlier audits and keep
`full_port_complete=false` and `proof_acceptance=false`.

Use only `research/dependent-observers`. Check actual resources,
history and the live remote first. Preserve historical evidence.
Leave Pages and scheduling alone. Keep `full_port_complete=false`
and `proof_acceptance=false`. The successful historical 180-target
audit does not complete the [195-target audit](../../CONTINUE.md).

## Checkpoint following `740f7afee`

Start with [Verdict](verdict/README.md), [Canopy](canopy/README.md),
[Grove](grove/README.md) and [REPLAY](REPLAY.md). Treat older
open questions below as historical where the new results answer them.

* [Grove](grove/Transaction.v) resolves the broader Church search.
  All 30,995 bodies through size 34 are covered, with zero and one.
  The unique minimum for the normal/eager split is still (2,3,4).
  Eight exceed the eager cap. The full grammar has exact checking,
  round and depth spectra. The bound counts outer-body term nodes.
* [Canopy](canopy/Trichotomy.v) preserves the exact selector spectrum
  above the two-constructor Elim family under the stated extension
  conditions. Positive bounded ceilings admit universal labelled
  arrow programs without total collapse. Two typing tests distinguish
  zero, positive finite and unbounded ceilings. [PairModel](canopy/PairModel.v)
  realizes the two ordinary Church definitions over all these bases.
  Only the ordinary definitions have the exhibited public admission
  from empty. No positive recursor is claimed publicly admitted.
* [Verdict](verdict/Uniform.v) holds the complete inference and checking
  replies fixed while shifting the entire raw WHNF result by one unit.
  The positive finite models support all these programs at every tree.
  The certified model from empty excludes those typings. The internal
  halting diagonal survives the common rejection promise. The precise
  inference, checking, conversion and declaration results cover
  common-bottom annotations.

### Next proof and tests

1. Close the ordinary admission gap or find a counterexample. Start
   with [SelectorLocal.local_iff](grove/SelectorLocal.v). For successful
   `check_declarations` on a certified prefix and a readable new block,
   try to derive `VConstantWF` or `VDefValWF` in each reconstructed
   predecessor. Start with a one-row extension. The [two examples](grove/SelectorExamples.v)
   already disprove automatic readability. Test readable constants
   and applications with conversions before expanding the reader.
   A public failure to accept a declaratively typable term on a
   positive recursor base does not refute soundness on a certified one.
2. Extend the exact upper/lower decisions to mixed leaves or genuinely
   dependent domains. First test whether the pullback fixes their
   annotations. [Fixed](canopy/Fixed.v) relies on the absence of
   constants in the common-bottom image. Preserve the distinction
   between a pullback to an injective theory and absence of S(1).
3. The independent [smaller wrapper search](verdict/search.mjs)
   tested 183,240 cases. Prove the seven- and nine-node upper bounds
   in [the note](verdict/README.md), then seek a lower bound for
   closed one-batch wrappers. Include cost of annotations separately.
   The proved ten-node construction is in [Mask](verdict/Mask.v).

The general total-collapse and public-admission questions remain
open outside these hypotheses. No change to either project gate
or to the paused full-port evidence follows from the research replays.

---

## Checkpoint following `9c41e3bab`

Read [Chord](chord/README.md), [Weave](weave/README.md) and
[REPLAY](REPLAY.md). Preserve both evidence pairs and their ancestry.

The former Church numeral conjecture is proved. In the left-associated
triple grammar with i,j,k ≥ 2, [Classify](chord/Classify.v) gives
all 16 policy splits and the unique 34-node minimum. The triple
(2,3,4) needs 262,146 rounds and depth 17. Public checking with
both definitions succeeds from fuel 2. [Higher](chord/Higher.v)
establishes 2^(2^n) + 2 rounds in 8n + 12 nodes, crossing both
round limits at n = 5.

### Next proof after the three-numeral classification

Start from the wider syntax Q ::= Nᵣ | Q Q and X ::= f | Q X
in [the research note](chord/README.md). The independent
[enumerator](chord/trees.mjs) tested 185 bodies through 34 nodes.
Only the known triple separated. Eight exceeded the eager cap.
This wider result is experimental. Prove the node lower bound
and classify the finitely many shapes with at most three numerals.
For the right-associated case use [Growth.lift](chord/Growth.v)
twice. For multiple blocks above f combine `Growth.scales` on
each operand. Retain the depth-to-first-call bound and the exact
residual invariant in [Action](chord/Action.v). Extend to arbitrary
numeral trees if possible, or exhibit the first later peak.

Keep the earlier selector and admission questions separate.
The [four-target width spectrum](binarycost/README.md) and
[marker collapse result](MANY.md) do not settle general collapse.
The existence of a raw halting observer does not grant typing of
arbitrary replacements. S(1) and the full 195-target audit remain open.

---

## Checkpoint following `6e7fbfbb1`

Read [Weave](weave/README.md) and [REPLAY](REPLAY.md) first.
The two-declaration test below is solved. The new evidence pair
extends Least, preserving both Total and Beta ancestry.

* [Outcomes.opposed](weave/Outcomes.v) resolves C (D p) versus
  C (D′ p) on the original declarations. The two inner definitions
  have identical individual halting behavior. The composites have
  opposite reflection and Scott results. [Price](weave/Price.v)
  gives exact depth and savings relative to inlining for normalized
  closed operands. [SeriesCost](weave/SeriesCost.v) and
  [Outcomes.chain](weave/Outcomes.v) extend to finite chains of
  literal frames, including the effect of the actual round caps.
* [Series](weave/Series.v) separates public admission, certifiability
  and realizability for finite independent rows from empty. The
  public test includes freshness, nonreserved names, body typing
  and fuel. [SeriesCert](weave/SeriesCert.v) covers original-history
  equality even along routes that skip or reuse rows.
* [Walk.rounds](weave/Walk.v) proves exponential round cost with
  a fixed query and just two checked definitions. [Cutoff](weave/Cutoff.v)
  proves the exact normal and eager thresholds. A 140-node outer body
  passes checking with the query at fuel 2, always runs out of rounds
  under normal reduction and returns I at eager depth 20. Local
  inlining terminates. The body uses no recursive definitions.

### Next proof after the doubling family

[The independent experiment](weave/check.mjs) suggests a 34-node
outer body made from the Church numerals 2, 3 and 4. It measures
262,146 rounds at depth 17. Prove this first for the typed triple
and then for arbitrary a, b, c ≥ 2 as in [the note](weave/README.md).
Derive the declaration price via `BottomCost.analyze` and
`PairCert.exact`. Model the effect of a transformer on any pending
tail using [Stretch.next](weave/Stretch.v) and [Walk.tail](weave/Walk.v).
Count the depth to the first exposed call separately from the
rounds to the final tail. For arbitrary unary application trees,
a useful intermediate language has a base action f and composition
with a fixed iteration count. The first-call prefix must also bound
the later depths. Test that invariant before extrapolating to
arbitrary typed higher-order terms.

[Dispatch](weave/Dispatch.v) leaves a real residual with substituted
operands. A classifier that assumes those operands closed excludes
the doubling witness. Open work also includes S(1), hostile ambient
tables, the general selector collapse problem and the 195-target audit.

---

## Checkpoint following `6d21c0cfe`

Start with [the research note](least/README.md) and
[REPLAY](REPLAY.md). The Least pair extends Relay, including
both the Total and Beta parents.

* [Resolve](least/Resolve.v) classifies **all** one-row sites in
  [Domain](least/Domain.v) admitted from empty, for arbitrary
  arrow trees with a common bottom leaf. Evaluate the open body
  with its parameter x free. A bare x reflects raw weak-head
  halting. A lambda makes every closed replacement succeed.
  A head x with m operands defeats the static probe at every
  budget but recovers universal computation with m unused
  lambdas around the replacement. For this last case, direct
  reflection fails and no internal Scott classifier satisfies
  the branch contract. [Trap](least/Trap.v) handles occurrences
  of x in the operands themselves. Only the original declaration
  has to pass admission in this raw replacement theorem.
* [Classify.spectrum](least/Classify.v) decides exactly which
  domains guarantee probe coverage. [Inhabit](least/Inhabit.v)
  constructs witnesses and refutations by interpreting the
  common leaf as false. This classification of arrow terms does
  not assume S(1) or collapse the distinct arrow constructors.
* [Model](least/Model.v) computes ordinary contractions.
  [Compute](least/Compute.v) uses the leading metadata from one
  bounded pass to compute the least stationary batch depth, exact
  result and public fuel. [Telescope](least/Telescope.v) gives the
  exact interval of possible final charges in each assumption
  telescope, even for open programs. Slot order matters.
* [Predict](least/Predict.v) gives independent checking and
  evaluation charges for real two-row installations and exact
  fuel on the earlier wrapped graphs. [InstallResult](least/InstallResult.v)
  preserves typed outputs in original certificates. An accepted
  [doubling family](least/DoubleRun.v) needs checking fuel two
  and evaluation fuel 2^(n+1)+1 on a linear-size body.

### Next proof after the one-row classification

Take I : b for b = B → B, B the common bottom leaf. Install
D : b → (b → b) with D x = λy : b. x, then C : (b → b) → b
with C f = f I. Also test D' x = λy : b. I. The
[JavaScript experiment](least/check.mjs) distinguishes inlined
C (D x) and C (D' x) despite identical individual observation
classes. Establish public installation and exact WHNF through both
delta steps, including the pending I, and transfer the two Scott
outcomes. A plausible representation for longer acyclic chains is
an open result term together with pending operands. Retaining just
the number of operands loses which argument survives. Test for
duplicated parameters and changes to the round boundary.

The [four-target width spectrum](binarycost/README.md) and
[marker family total-collapse result](MANY.md) remain separate.
S(1), admission for general hostile environments, and the 195-target
audit are still open.

---

## Checkpoint following `6be78c561`

Read [the computation and admission proofs](relay/README.md),
[the price spectrum](binarycost/README.md) and [REPLAY](REPLAY.md).
The new pair joins both Total and Beta. Preserve both parents.

* [Machine.exact](relay/Machine.v) recovers the exact public
  WHNF of any closed arrow-labelled program at fuel k+1 from
  a k-batch probe in a two-row raw environment. Full residual
  stabilization is equivalent to weak-head halting. The
  [diagonal](relay/Diagonal.v) precludes an internal Scott
  classifier under every erasure-preserving labelling.
* [Plan.admitted](relay/Plan.v) gives the all-fuel public
  evaluator equation after admission from empty with a budget
  chosen per body. [Meter](relay/Meter.v) preserves conclusive
  answers and separates the previous pair with one batch.
  [Strict](relay/Strict.v) separates every consecutive budget,
  still with two rows and checking fuel seven.
* [Optimal.exact](relay/Optimal.v) makes the static guard
  necessary and sufficient for the charged local rewrite of
  lambda spines. [Guard](relay/Guard.v) has public checks and
  equality at twelve, WHNF thresholds three versus four and a
  permanent unknown on the original. Termination of rewriting,
  conclusiveness of observation and acceptance are distinct.
* [GraphTyped](relay/GraphTyped.v) and [GraphResult](relay/GraphResult.v)
  provide direct original certified histories, typing, traces
  and output preservation for identity-wrapped forwarding graphs.
  The round bound is strict. The raw computation theorem does
  not grant admission of arbitrary arrow-labelled programs.
* [Transfer.spectrum](binarycost/Transfer.v) completes the joint
  width frontier for 99,999, 100,000, 999,999 and 1,000,000.
  Width two costs 45 references in at least 26 rows, attained
  together. The four counts include expansions past a round limit.
  The cost counts references written in recognized rows.

### Next proof after the raw computation theorem

For a closed term at a compatible type, derive the least successful
probe depth from [DLeafRealize.normal](DLeafRealize.v),
Machine.halting and the adjacent equality test. A constructive
search needs a termination argument. Use the typed derivation to
prove eventual success, then search for the first successful k.
Prove the matching minimal public fuel k+1 and readback at that
type. Check actual installation of a constant-body row and its
query separately, allowing the row type to depend on the input
tree. For open bodies like Guard.risky, try retaining pending
operands until the argument arrives. Any replacement must match
the exact small-fuel failure as well as eventual success.

The [marker family](MANY.md) still has its separate exact
total-collapse spectrum. The new forwarding costs do not extend
that result to arbitrary selectors. S(1), general hostile admission
and the 195-target audit remain open.

---

## Checkpoint following `8b99c041e`

Start with [the exact depth](total/README.md), [batched beta](beta/README.md),
[head lets and joint prices](zeta/README.md) and [REPLAY](REPLAY.md).
Three pairs of recursive checks cover 34 new modules with 339 closed
named assumption queries. The two builds share the Rocq implementation.

* [Sites.admitted](total/Sites.v) gives a public WHNF planner after
  successful admission from empty. The analysis has a computable
  least table stabilization depth. [Complete](total/Complete.v)
  captures every conclusive bounded answer and every permanent
  unknown on ordered tables. Successful identity typing and semantic
  traces for arbitrary trees use the [translated reader](zeta/LetTyped.v).
  Reflection and Scott tests concern raw replacements.
* [Alias](zeta/Alias.v) separates each consecutive depth using just
  lets, two declarations and checking fuel seven. The bound is
  tight. [Complete.counterexample](total/Complete.v) gives two
  accepted definitions that pass check_defeq at twelve and agree
  on every word at every analysis depth, yet only one site reflects
  halting. A single beta redex hides the difference.
* [Batch.rounds](beta/Batch.v) and Batch.uses preserve the original
  operation and dependencies under bounded guarded head reduction.
  Contracting a visible lambda prefix without its guard can turn
  success into fuel exhaustion. Raw Ω rules out extending the
  least-depth theorem unchanged to unrestricted beta steps.
* [Gaps](zeta/Gaps.v) proves 14 needs seven references. The earlier
  necessary test accepts it at six at every test depth. Three and
  five together need four. [Trade.frontier](zeta/Trade.v) settles
  the four singleton demands at 40 references. The minimum rows
  are 20 at width three, 18 at four and 16 at five or more.
  [Sites.frontier](total/Sites.v) also covers saturation.

### Next proof after the guarded beta lemma

Lift Batch.reduce to a table on monomorphic lambda definitions.
Use Batch.uses for chronology and Batch.rounds in place of Sweep.rounds
in [Head.enter_body](zeta/Head.v). Reuse Factor.jump with the new
cost table and the original environment for the continuation.
Give a public equation including native alarms, support preflight
and arbitrary residuals. Prove the new observer separates the pair
in Complete.counterexample. Check the monotonicity premise anew.
A stopped application need not behave like a stopped let. Bound
beta steps independently and use Grade.grade on the let segments.
Do not claim unbounded termination from admission.

For joint costs, determine the next optimum at width two.
[Ternary.lower](zeta/Ternary.v) gives 41 as a lower bound. It
does not show this bound is attainable. Search the demand
multiplicities before invoking the complete forward enumeration.
The [marker-family collapse result](MANY.md) remains separate.
S(1), general hostile admission and dependent cancellation remain open.

---

## Checkpoint following `f818dd045`

Start with [the four targets](forty/README.md),
[the call budget](slots/README.md), [the refined reader](peel/README.md)
and [the replay commands](REPLAY.md).

* [JointPrice.exact](forty/JointPrice.v) proves the shared optimum
  of 40 written body references after stripping for four singleton
  queries. The lower bound allows arbitrary public tables and
  nonempty residuals. A tagged graph of 19 rows and maximum width
  five attains it with typed identity probes at every arrow tree.
  These bounds concern forwarding counts, including blocked runs.
* [Frontier](slots/Frontier.v) proves the sharp 30-call threshold
  for policy disagreement on an exposed supported local payload
  with one external name. Counting rows and query occurrences too,
  41 is exact with unrestricted query length. Reaching the eager
  round count with one name costs at least 37 references and this
  is attainable. [Envelope](slots/Envelope.v) proves the exact
  maximum with any budget and any query length.
* [Jump.admitted](peel/Jump.v) covers all payloads after public
  admission. The last beta step must still pay for metadata.
  [Tests](peel/Tests.v) refutes a summary using only count, residual,
  maximum and total depth. [Refine](peel/Refine.v) distinguishes
  the earlier Twins and preserves all conclusive answers.
  [Diagonal](peel/Diagonal.v) transfers the Scott obstruction to
  reflecting sites. [Stable](peel/Stable.v) preserves outcomes under
  later admitted batches for checked conclusive sites. Replacing
  an argument with Ω is still a raw experiment in the semantics.
* [Cert](peel/Cert.v) identifies exactly where the old declarative
  reader fails on tagged graphs. The translated reader recovers
  the identity typing and semantic traces through stripping.
  [Prices](peel/Prices.v) and [Family](peel/Family.v) give sharp
  row and arity trade-offs. They are separate from the total call
  budget and from the [marker-family collapse theorem](MANY.md).

### Next proof after the 40-call theorem

Track the joint availability of two distinct scores when the
budget counts all body references. [Hole.possible](forty/Hole.v)
is a necessary test. It accepts a mixed step as soon as the
numerical upper bound permits one. Try six references and a target
of 14. The peak is 16, but the independent search finds no 14.
For a last gate with three operands, the only mixed candidate at
the bound needs 5, 5 and 3 with three references left. Prove or
refute joint availability of 5 and 3 at that budget. Include the
uniform and other arities in the proof. Then determine the minimum
row count and width under the exact 40-reference constraint.
Neither minimum follows from the current witness.

For the port, extend the reader to let-bound forwarding bodies.
First test a closed admitted let whose bound value is unused, and
one whose body duplicates the bound variable. Derive the exact
beta and zeta charges before extending the planner. Require an
actual LeanPort method equality including native interruption and
public preflight. Keep the original declarative equations separate
from the ones read after translation. S(1), hostile admission,
general dependent cancellation and the full port are still open.

## Historical checkpoint following `3f421316e`

Start with [the two definitions](live/README.md), [Twins.v](live/Twins.v)
and [the replay instructions](REPLAY.md). Both definitions are admitted
from empty. Both give the same closed, checked identity query. They pass
LeanPort's `check_defeq` and have identical binary forwarding tables.
Both current quick classifiers agree on every word. Yet only one
reflects halting under raw replacement by arbitrary closed lambda
programs with any erasure-preserving assignment of arrow trees.
The other returns a lambda even on Ω. The replacement itself has
no typing certificate. This is a limitation of the summary and of
using that equality test for this purpose.

* [Compressed](live/Compressed.v) resumes the actual checker after
  any forwarding prefix on ordered tables. It accounts for native
  failures and both budgets, even at unrecognized residuals.
  [Probe](live/Probe.v) extends the conclusive classifier and
  proves stability. [Metadata](live/Metadata.v) separately proves
  release through arbitrary positive metadata depth.
* [Arity](live/Arity.v) and [Uniform](live/Uniform.v) solve the
  shared spectrum at every arity. For k≥2 scale each count d to
  (k−1)d+1 and use k-input addition chains. Typed identity targets
  require positivity. [Threshold](live/Threshold.v) proves the
  sharp criterion for a normal/eager disagreement on singleton
  exposure. [Boundaries](live/Boundaries.v) transfers the four
  binary policy targets to one typed graph with minimum 26 rows.
  [Second](live/Second.v) gives the exact runner-up and joint cost
  at every k,n≥2.
* [ManySpectrum](MANY.md) already resolves the marker-family
  question about total collapse and rounds. Neither that result
  nor these execution results derive S(1), hostile selector
  admission, or the full con-leche and con-agua correspondences.

### Next proof

Peel a maximal prefix of EMData nodes inside the body of a
monomorphic lambda declaration. Distinguish projection from a
suspended body. Start with a singleton residual, reconcile
[Metadata.method](live/Metadata.v) with [Suspend](live/Suspend.v)
at depth zero, and prove the exact suspended case at positive
depth. The old two classifiers cannot distinguish the Twins
environments. Require the new one to distinguish them. Use
[Interrupt](live/Interrupt.v) for the first native failure and
test unsupported literals at public preflight.

The nonempty suffix now has a partial solution. [Depth](depth/README.md)
proves that a block of metadata-wrapped identities before an ordinary
named definition or assumption consumes the sum of its rounds but
only the maximum depth charge. Next combine this with the previous
binary path summary. Verify where the first name following the block
comes from, and treat missing or unsupported lookup separately.
Do not reuse the maximum rule for an arbitrary unknown endpoint.

For a quantitative branch, minimize shared scaled targets for
k≥3. The second-largest count controls a singleton gap. It need
not control the minimum for a prescribed family. Use the
independent [finite enumerator](live/circuits.mjs) as a test
before attempting a reflected lower bound.

### Audit and recovery

Both [Live and Depth](REPLAY.md) passed paired recursive replay,
with 21 new modules, 162 named queries closed per copy and 22
further rejected changes. The JavaScript comparisons in live
are separate finite experiments. The previous 210 indexed archives
and their union counts are unchanged.

Recheck the host checkout at `/dev/shm/observer-next` against GitHub.
The persistent checkout at d49fb04a9 was left alone. The overlay
had 420 KiB available. Use `TMPDIR=/dev/shm` and `python3 -B`.
The two build caches are documented in REPLAY. Host RAM was
17.6 GiB, the memory cgroup 16 GiB, five visible CPUs, quota four,
no swap. The pre-existing OOM counters did not increase.

---

# Continue from the exact binary spectrum and named correspondence

Use only `research/dependent-observers`. Verify resources, remote
history and the active checkout before editing. Preserve the original
research checkpoint, newer work and historical audit evidence.
Keep `full_port_complete=false` and `proof_acceptance=false`.
The [195-target audit](../../CONTINUE.md) remains open. Leave Pages
and scheduling alone.

## Checkpoint following `f7b0b930a`

Start with [named forwarding](link/README.md), [the binary cost
spectrum](count/README.md) and [paired replay](REPLAY.md). The
older [marker result](MANY.md) already settles the two-round
total-collapse question on its promised family.

### New results

* [Agreement](link/Agreement.v) matches the expansion count and
  every name in the residual on the shared indexed grammar.
  [Interface](link/Interface.v) recovers both inferred answers
  and exhibits a typed query whose ignored suffix defeats the
  earlier reader. [Observe](link/Observe.v) characterizes the
  halting probe even on cyclic raw environments when conclusive.
* [Chronology](link/Chronology.v) derives decreasing first-hit
  ranks for explicit references from successful public admission
  starting at empty. Thus scanner cycles cannot occur there.
  [Stable](link/Stable.v) proves equality of actual results at
  every fuel under subsequent accepted extensions for conclusive,
  initially checked calls with replacement local programs.
* [CostTable](link/CostTable.v) computes exact binary cost and
  residual. [Alarm](link/Alarm.v) accounts for native interruptions
  on bare arguments. A 66-row public batch realizes a potential
  interruption at 2^65−1. The normal evaluator runs out of rounds
  first. [Double](link/Double.v) gives a tight geometric bound for
  every arity, row count and query length. [Rigid](link/Rigid.v)
  characterizes every positive-arity singleton maximizer.
* For a singleton query and binary bodies, the attainable counts
  are exactly one less than the outputs of addition chains with
  at most as many additions as rows. [Spectrum](count/Spectrum.v)
  and [Realize](count/Realize.v) cover simultaneous targets and
  uniform typed identity instances at every arrow-tree annotation.
  Seventeen rows are necessary and sufficient for the first
  normal/eager disagreement after forwarding to a local program.
  At that size it requires the maximal chain, d=131,071 and a
  halting argument. The minimum row counts to hit d=99,999,
  100,000, 999,999 and 1,000,000 are 20, 20, 23 and 24.
  [Shared.boundaries](count/Shared.v) gives 26 as the exact
  minimum to cover all four weights in one increasing chain.

These are results about the specified LeanPort checker and the
stated source machines. They do not derive the universal typing
hypothesis S(1), an admitted hostile selector, or the remaining
con-leche and con-agua correspondences. The successful historical
180-target audit has not been promoted to 195 targets.

### Audit

[REPLAY](REPLAY.md) records ten new recursive kernel replays
across five pairs. Bridge and Count add 38 distinct modules with
334 named assumption queries. All were closed. Both cumulative
reviews passed over the prior 210 indexed archives plus the new
records and direct head pair. They retain the earlier indexed
counts of 1,320 project objects, 1,128 indexed modules and 8,982
queries. The pinned review rejected 45 further edits across
the new records. Both toolchains use Rocq 9.3.1 on the same host.

### Next proof

Resolve an actual in-budget outside head. A concrete starting point
is [MixedCases.eta](MixedCases.v) installed by proposal. The new
[Interface.beyond](link/Interface.v) recognizes the hidden call
but returns None for z alone. Test z on identity and Ω under
both policies and immediately after a forwarding prefix. Derive
an exact equation for the exposed lambda with the correctly lifted
argument under the new binder. Prove the output and fuel cases
through the checker before extending Observe or Fast. Keep
support preflight, native callbacks and the distinction between
raw and checked arguments explicit. Check whether a new Hold
case needs a residual expression instead of a word. Do not assume
that all unsupported heads act like this eta example.

The next quantitative problem is the shared cost for arbitrary
arity k≥3. Examine the scaled weight (k−1)d+1. Padding unvisited
or unused arguments with unit weights suggests a k-input addition
circuit. Test early stops in each argument position. Prove necessity
from all publicly admitted tables, and sufficiency with one typed
graph for every positive target in a family. Check the single-query
specialization against Double and Rigid. The separate shared proof
also suggests writing one LeanPort theorem directly tying the four
policy counts and their typed queries to the 26-row lower bound.

### Recovery

Use the host RAM checkout at `/dev/shm/observer-next` if it still
matches the remote. The persistent checkout at d49fb04a9 was left
alone. The host exposed 17.6 GiB of RAM, 16 GiB cgroup limit, five
visible CPUs with a four-CPU quota, no swap and only 424 KiB free
on the overlay. The RAM mount had over 6 GiB available. Recheck
these values and memory.events. The preexisting OOM counters were
one event and one kill. Use the existing toolchains, pinned
LeanPort source and matched parent trees in REPLAY.md. Never run
the historical recovery commands over a newer checkout.

## Checkpoint following `48cdff6a2`

The two research questions at the previous checkpoint have answers.
Read [the full marker spectrum](MANY.md), [neutral execution](NEUTRAL.md),
[the named reader](MIXED-PRIOR.md), [cyclic head expansion](head/README.md)
and [the replay guide](REPLAY.md). Earlier open problems below are
historical.

* For marker total collapse, two rounds cost one extra query exactly
  for h=1, k≥2, D≥h+k+3. Three rounds always match full adaptation.
  The symbolic proof covers the whole former k≥3 conjecture and
  the earlier k=2 boundary. For k=3 at D≥7 the fixed, two-round
  and adaptive counts are 83, 34 and 33. For k=4 at D≥8 they are
  209, 82 and 81. No finite grid reduction is needed.
* [MixedProbe.exact](MixedProbe.v) gives the public raw
  halting-reflection test using only the old table, incoming requests,
  target names and admission fuel. Its domain requires some
  common bottom-painted finite arrow tree and a mixed forwarding
  grammar witness. [MixedFast](MixedFast.v) finds the least old
  names, including references needed only by the query. It reads
  first-visible assumptions without executing a projected table.
* At nonempty residual length L and budget B≥L+1 the sharp expansion
  maximum is P(B−1−L). The first possible normal/eager disagreement
  has size 42+L. See [NeutralFrontier](NeutralFrontier.v) for
  the size convention and public witness. [NeutralBoundSharp](NeutralBoundSharp.v)
  includes the checked call at size 43.
* [HeadDecision.exact](head/HeadDecision.v) independently handles
  cycles and ignored suffixes on arbitrary tables. It decides
  infinite forwarding, even when a loop continually enlarges the
  pending word. A finite endpoint may still require the full checker.
  The direct proofs import no Joint modules.

### Verification

[The replay guide](REPLAY.md) covers the 10 new indexed kernel
replays and four separate direct replays. Both cumulative reviews
passed over 210 archives, 1,320 distinct project objects, 1,128
indexed modules and 8,982 named queries. The source-pinned review
rejected 216 indexed changes and three further direct transcript
changes. The 74 direct cycle queries and 437 direct generated tests
are outside the indexed counts.

### Next proof

Connect these last two paths. Under [NeutralRead.accept](NeutralRead.v)
and an in-range word, prove that [decide](head/HeadDecide.v) on its
spelled names returns a finite expansion list whose length equals d
and whose endpoint equals the spelled residual from [plan](NeutralCost.v).
Induct on [NeutralCost.path](NeutralCost.v) and use HeadScan.encode
on each forwarding hit. Prove the empty and nonempty endpoint cases
separately. Import the frozen direct sources under Front in a new,
separate replay instead of changing the old drivers.

Then use the direct continuation theorem to drop the grammar
requirement on the hidden suffix for **raw observations**. A first
goal is to allow an arbitrary supported payload under a reached
assumption while preserving the public answer. Test the native hook,
loose variables and support preflight in [HeadCases](head/HeadCases.v).
Use [MixedCases.outside](MixedCases.v) as the typed control. Its
publicly admitted eta expansion passes the call check while no
dictionary in the current grammar can include it. Admission still
requires actual chronological checks on all declarations. Keep
certification and the local call check explicit.

Universal typing remains conditional on the selector equality.
No admission of a hostile environment or full correspondence to
con-leche and con-agua follows here. Preserve both false flags.
The historical 180-target audit is still the last successful one.

### Workspace

Prefer the clean host RAM checkout at `/dev/shm/observer-next` if
it survives and still matches the remote. The persistent checkout
was left at its own revision. Verify current disk space, RAM, cgroup
limits, toolchains and Git history before writing. Stagger kernels
and avoid rerunning historical one-time preparation scripts.

---

## Checkpoint following `54e491da3`

Read [the round analysis](PHASES.md), [inferred dependencies](SLICE.md)
and [the replay guide](REPLAY.md). The open questions below the
divider are historical.

* [PhaseSpectrum.compression](PhaseSpectrum.v) proves that three
  rounds always achieve the adaptive count and height for marker
  total collapse. Two rounds cost at most one additional query.
  [PhaseFrontier.spectrum](PhaseFrontier.v) reduces the unresolved
  budget to one marker, at least two outside coordinates and D≥U+2.
* [SideCost.hierarchy](SideCost.v) resolves two outside coordinates.
  For h=1,k=2,D≥6 the fixed, two-round and three-round minima are
  29, 14 and 13 at height D+2. The lower bound holds at arbitrary
  height. At D=5 [PhaseBoundary](PhaseBoundary.v) achieves 13 in
  two rounds. Only h=1,k≥3,D≥U+2 remains for two rounds.
* [SliceFast](SliceFast.v) accepts precisely public successes in
  the existential mixed-prefix forwarding grammar. It infers the
  common arrow domain and a least chronological prior dictionary
  without enumerating permutations. [SlicePath](SlicePath.v)
  identifies required names with first-hit reachability.
  [SliceEnd](SliceEnd.v) gives conditional typed execution and
  preservation of local computations on earlier recognized slices.

### Next selector proof

Run `node hard-sides.mjs` and `node many-sides.mjs`. For one marker
and k≥3 the experiments suggest the two-round optimum is
(k+1)·2^k+2 at D≥U+2. They give finite evidence for 34 with k=3
and 82 with k=4. Use the last section of [PHASES](PHASES.md)
for the candidate levels, five extra distinctions and precise
missing obligations. Start with the general symbolic proof for
strict extensions containing Y. Then prove the disjointness of
the high winners with the five special pairs. A separate branch
argument must bound evictions across the two orientations, since
disjointness within each orientation does not imply that bound.
The structural lemmas in [SidePack](SidePack.v) and
[SideWeight](SideWeight.v) avoid any assumption of distinct
queries, different reference replies or a fixed first-list length.

### Next LeanPort correspondence

Extend the grammar to allow first-visible monomorphic assumptions
at the selected function type. [AutoPriorTests.opaque_header](AutoPriorTests.v)
proves the gap for the current grammar. First characterize a single
assumption in the expansion of a forwarding word. Check the expected
neutral application and unexpanded argument directly, including the
remaining suffix, before extending [PickRun](PickRun.v) or the
[typed theorem](PickTyped.v). The concrete assumption control in
[append-cases.mjs](append-cases.mjs) is a useful starting example.
Separate prior lookup preservation from changes to bare constant
arguments, as [AutoPriorEval.changed](AutoPriorEval.v) requires.
Keep certification of unrelated rows and the local call check
explicit. [Universal typing](../arrows/Universal.v) remains conditional
on the selector hypothesis. Public admission of the hostile family
and the full con-leche and con-agua correspondences remain open.

### Reproduction and workspace

All twelve recursive replays passed. The 288 new named queries in
57 modules closed on both installations. Both reviews passed for
200 archives, with 176 negative controls on the source-pinned path.
Two direct LeanPort checks independently covered 322 concrete
examples on the 23 ordered arrow shapes through five leaves.
The new archives and cumulative reviewer are pinned in `125721b26`.

The host RAM clone at `/dev/shm/observer-next` started clean at
`54e491da3ac7534eb927a7051a8f848f6c604a2d`, matching GitHub.
The persistent clone stayed at `d49fb04a9`. The overlay had less
than 0.5 MiB free. Recheck actual capacity before using it.
Prefer the existing RAM checkout and two pinned toolchain caches
if they survive. The [replay guide](REPLAY.md) explains the memory
limits and staggered checks.

---

## Historical mixed-prefix and marker checkpoint

Use only `research/dependent-observers`. Check GitHub and preserve newer
work, the original research checkpoint and all historical audit evidence.
Keep `full_port_complete=false` and `proof_acceptance=false`.
Leave Pages and scheduling alone. The [195-target audit](../../CONTINUE.md)
is separate and remains open.

## Checkpoint following `e84dc21e3`

Read [the complete costs](ATLAS.md), [hardest splits](HARDEST-SPLIT.md),
[mixed prefixes](APPEND-PICK.md) and [the current replay guide](REPLAY.md).
Earlier open questions in this file are historical. In particular the
counts 83 and 78 now follow from the general theorem.

* [AtlasExact.spectrum](AtlasExact.v) and [AtlasRatio.maximum](AtlasRatio.v)
  settle the fixed and adaptive marker costs for all h,k,D. The global
  maximum of the ratio is 209/81, attained exactly at h=1,k=4,D≥8.
  [AtlasSummit](AtlasSummit.v) proves that all ties for the hardest split
  at fixed U≥4,D≥U+2 have adjacent marker counts and recur infinitely
  often. This concerns deterministic observations of well-scoped levels
  in the public marker family.
* [AppendPickBatch.public](AppendPickBatch.v) and
  [AppendPickEnd.raw](AppendPickEnd.v) extend named forwarding to an
  actual mixed table. They check new requests at their true prefixes
  and preserve all prior successful lookups. Typed execution requires
  certification, chunks and a successful local check. The domain can
  be any bottom-painted arrow tree. Certification of the full old
  environment cannot be read off the selected rows.

### Verification

All 145 new named queries in 27 modules closed on both installations.
The three pairs passed recursive kernel replay. One initial summit
kernel was killed under memory pressure. The fresh retry passed.
Both reviews of 188 archives passed, including 128 rejection controls
on the source-pinned path. The 78 direct LeanPort examples passed
separately. The original arrow experiment and native-hook controls
also passed again. See [REPLAY](REPLAY.md) for source revisions,
exact scope, commands and the memory incident.

### Next LeanPort proof

Remove the prior-name argument from the raw reader. Use
`node prefix-closure.mjs` as a finite specification check. Decode
the raw calls to names first. Traverse dependencies of new bodies
through first-visible old declarations. Distinguish old hits from
names added by the current batch, reject future references and
pending cycles, and emit each required old name after its children.
A proof by decreasing position in any accepting prior order should
give completeness and inclusion in every accepted selection. For
soundness carry the list of already emitted names and prove
[PickRead.accept](PickRead.v) and the raw grammar for the result.
Prove minimality by inclusion. Two independent old names admit
different valid orders, so equality of the output list with every
successful prior is false. Keep public acceptance outside the
grammar separate, as [the assumption example](append-cases.mjs)
shows. For nonempty batches also try inferring the common domain
from the first request as in [PickBatch](PickBatch.v).

### Next selector proof

Investigate **query rounds** at optimal height. In a round, the
entire list must be chosen before receiving any of its replies.
Start with the [two-batch proposal](TWO-BATCHES.md) for k=1 and
run `node two-batches.mjs`. Its 15,000 trials and two failed
constant choices are experimental. The proposed optimum is A+2
in two rounds when k=1. For general k, try three rounds at adaptive
cost A+2 for positive h,k and D>U.
[JointDeep.simultaneous](JointDeep.v) gathers k outside lines.
[DepthFinish.branch](DepthFinish.v) then selects a marker price or
delayed marker line. Try batching the origin with
the remaining fixed tests from [DepthTest](DepthTest.v), ignoring
their replies when the origin fails. For two rounds try paying
one extra query by including both marker probes in round one.
Test whether the extra query is necessary at h=1,k=2,D=6. These are
research proposals. Neither round bound has been checked here.

### Environment

The active host RAM clone at `/dev/shm/observer-next` started clean
at `e84dc21e37978b2800c600fb7746627b61c49986`, matching GitHub.
The older persistent checkout stayed at `d49fb04a9`. The machine
had about 17 GiB visible RAM, a 16 GiB memory cgroup, no swap, five
visible CPUs and four CPU equivalents. Persistent disk space was
under 0.5 MiB. Verify actual capacity and history on each resumption.
RAM paths are ephemeral. Use the two pinned parent trees and cached
tools only after checking them. See the replay guide for details.

---


# Continue from named programs and exact collapse costs

Use only `research/dependent-observers`. Check current GitHub history
before building, preserve newer work and the historical audit logs.
Keep `full_port_complete=false` and `proof_acceptance=false`. The
[195-target run](../../CONTINUE.md) remains separate. Leave Pages
aside. Check actual cgroup limits and disk. During this run the
machine had 16 GiB of cgroup RAM, four CPU equivalents, no swap
and very little spare overlay space. Use [the replay guide](REPLAY.md)
and verify the cached installations and objects before reuse.

## Checkpoint following `935f31c70`

Read [the named forwarding correspondence](PICK.md), [the
two-outside result and general lower bounds](TWO-OUTSIDE.md) and
[the replay instructions](REPLAY.md). The archived runs add
25 modules and 196 closed queries in four matched pairs. Both
reviews of all 182 archives passed. Leave Pages and scheduling alone.

* [PickEnd.automatic](PickEnd.v) connects a raw batch to actual
  lookup, public admission, certification and typed execution.
  Names can be noncontiguous and nonnumeric. [PickEnd.rename](PickEnd.v)
  proves equality of evaluator outcomes at every fuel for local
  arguments. [PickHook](PickHook.v) computes the exact failing
  round of native callbacks on bare constants. See [PickOrder](PickOrder.v)
  for why final lookup alone cannot recover public acceptance.
* [TwinExact.gap](TwinExact.v) gives 29 fixed versus 13 adaptive
  probes at h=1, k=2 and D≥6 with sharp height D+2. The fixed count
  was 14 at D=5. [OutsidePack](OutsidePack.v) now forces every high
  winner on every mask using a nonempty proper subset of outside
  coordinates, plus a separate low observation when a marker is
  missing. The individual support lower bounds are general.
* **Next selector proof.** Sum the high and low demands over those
  masks. Treat the masks with all outside coordinates using
  [DeepLower.ordinary](DeepLower.v). Isolate the no-outside
  contribution and prove a matching upper decoder with the shift
  identity. The counts 83 at h=1,k=3 and 78 at h=2,k=2 are
  experimental predictions. Use `node outside.mjs` for controls.
* **Next correspondence proof.** Generalize from empty-start
  admission to appending a selected forwarding batch after a
  certified prefix. Prove noncollision with existing bindings,
  preserve first-visible lookup under unrelated insertions and
  check each new body at its actual prefix. Use `node pick-hooks.mjs`
  for the callback controls. Keep general hostile-selector admission,
  upstream correspondence and the 195-target audit open.

The active RAM-backed clone `/dev/shm/observer-next` started clean
and matched GitHub at `935f31c70`. The original research checkpoint
is an ancestor. The older persistent checkout at `d49fb04a9`
remains untouched. This run confirmed 17 GiB guest RAM, 16 GiB
cgroup memory, no swap, five visible CPUs and four CPU equivalents.
The persistent overlay had about 400 KiB free and the RAM filesystem
had over 7 GiB available. Recheck both trees and fetch before
proceeding. The recovery instructions below still apply.

## Checkpoint following `d49fb04a9`

Start with [one outside coordinate](ONE-OUTSIDE.md), [recognition
of mixed tables](STREAM.md) and [the current replay](REPLAY.md).
Keep the earlier records and both status flags false. The separate
195-target full-port audit remains open. Use only the research
branch. Leave Pages and scheduling alone.

### Established here

* [SoloExact](SoloExact.v) gives eight fixed probes at h=k=1
  from depth five on. Its lower bound uses genuine total-answer
  pairs. [OneExact](OneExact.v) extends the result to **every
  positive h and k=1** at D≥U+2. Both depth promises require
  A+h+4 fixed probes, attainable at the minimum height D+2.
  Thus the adaptive saving is exactly h+2. The previous one-query
  gap at D=U+1 is a distinct regime.
* [StreamReadTable](StreamReadTable.v) distinguishes a recognized
  slice from an exact table. [StreamReadRequest](StreamReadRequest.v)
  proves public admission equivalence within the request grammar.
  [StreamRun](StreamRun.v) proves the operational formula for a
  visible slice even in an unrelated environment. [StreamEquation](StreamEquation.v)
  and [StreamTyped](StreamTyped.v) require chunks and certification
  of the full environment. They recover the counted derivation,
  typed residuals, rechecking and conversion prices. Seeing a name
  in the final table alone does not prove historical admission.
* The three pairs add 19 modules and 141 closed queries. The first
  pair is a separate specialized derivation of the width-three case.
  All use the same kernel implementation. See [REPLAY.md](REPLAY.md)
  for aggregate review and controls.

### Concrete next steps

1. Try h=1,k=2,D=6. The expensive free outside line excludes
   only one outside coordinate. Use [OneBox](OneBox.v) to hold
   that price fixed and vary the mixed winners involving the other
   coordinate. Test whether a low and high winner can share a query
   when the binary support price is c. A local discrepancy such as
   [DeepSide.next_depth](DeepSide.v) must still be made to change
   `total` before it contributes a lower bound.
2. Move beyond a contiguous numeric slice. Check a list of arbitrary
   fresh selected names, translate body references to positions
   within that list, and prove actual lookup, prefix freshness and
   callback exclusions before transporting [StreamRun](StreamRun.v).
   Keep a case with the same final lookup but an invalid submission
   order. Preserve [StreamReadTests](StreamReadTests.v) as controls,
   especially the binder metadata case.
3. A complete admission theorem for hostile selectors and the
   LeanPort to upstream Lean4Lean correspondence are still open.
   Do not treat the query-model optimum or local halting reflection
   as settling either.

### Workspace recovery

GitHub and the clean persistent checkout agreed at
`d49fb04a9a5d3a4be7db37ce0eeab106ea5ace9b` before these changes.
The original `2b232bc3b` is an ancestor. The LeanPort checkout at
`/workspace/leanport` stayed clean and pinned. Measured capacity
was 17 GiB guest RAM, 16 GiB cgroup memory, no swap and five visible
CPUs with quota four. Only about 400 KiB remained on the persistent
filesystem. To preserve existing files the active Git checkout was
a sparse shared clone at `/dev/shm/observer-next`. The older
`/workspace/conleche-to-hol-rocq` may therefore lag GitHub.
Check the RAM clone and remote first, including uncommitted changes.
RAM paths may require host access and may disappear on a restart.

If necessary create a new shared clone from the old checkout into
an unused RAM directory with `git clone --shared --no-checkout
--branch research/dependent-observers`. Set the HTTPS origin from
the original checkout. Use `git sparse-checkout set --no-cone
'/verification/cloud/lean4lean/' '/verification/cloud/evidence/lean4lean-*'
'/verification/cloud/*.md' '/verification/CLOUD_HANDOFF.json'`,
check out the branch, fetch, compare and fast-forward only when safe.
Keep the shared object store and historical evidence intact. Validate
the parent trees and both toolchains before reuse. This run used
`/tmp/sid/env` and `/tmp/toolchain-v1/env` with the paired signal and
linked builds on RAM storage.

## Checkpoint following `8a4ca8e11`

Begin with [nine checked definitions](COMPOSE.md), [fixed lists above
the width](DEEP-LISTS.md) and [the cumulative replay](REPLAY.md).
The earlier work lists below are historical. The checkout started
clean at `8a4ca8e11bba01c2be8a04cfa2e029678cf89b69` matching GitHub.
The next invocation found the four new composition commits already
pushed through `5092447f5` and preserved the local fixed-list draft.
The original `2b232bc3b` is still an ancestor. LeanPort stayed clean at
`5aaf5789ca978a823f2bca76d8882281b61cdf79`. Use only the research
branch. Leave Pages and the independent 195-target audit alone.
Keep `full_port_complete=false` and `proof_acceptance=false`.

### New results

* [ComposeLocal](ComposeLocal.v) proves the equivalence of actual
  admission plus public checking with a computed price bound and a
  certified typing judgment for a local argument wrapped in arbitrary
  backward unary calls. [ComposeEquation](ComposeEquation.v) counts
  paired declarative equations. [ComposeImage](ComposeImage.v) and
  [ComposeScott](ComposeScott.v) give exact operational and Scott
  tests even without assuming universal typing.
* [ComposeThreshold](ComposeThreshold.v) closes the predicted
  first separation at size 41 over this whole grammar. Under-binder
  calls count. Nine declarations attain the unique maximum there.
  [ComposeCollapse](ComposeCollapse.v) proves that suppressing every
  eager observation first becomes possible at 49. The maxima have
  the affine period in [ComposePeriod](ComposePeriod.v).
* [DeepInside](DeepInside.v) solves deep fixed lists with at least
  two markers and no outside coordinates. [DeepLower](DeepLower.v)
  forces A+3 for both counts positive at any depth above width.
  [DeepEdge](DeepEdge.v) matches it at D=U+1 with optimal height.
  [DeepSide.next_depth](DeepSide.v) refutes the two-probe
  reconstruction at the next depth, leaving the global minimum open.
* Three paired recursive runs add 29 modules and 198 named queries.
  Both cumulative reviews passed, including the 48 rejection controls
  in the source-pinned run. The 132 generated LeanPort examples are
  separate. The flags remain false.

### Next work

1. For positive h,k and D ≥ U+2, try first h=k=1. The new lower
   bound forces six queries there. Decide if six suffice by testing
   whether the high line, outside winner and low signal winner can
   be separated in *total* rather than in the two local price tests.
   [SideStatic](SideStatic.v) is a guide to three incompatible query
   regions. Preserve zero origin and the other free-line conditions
   while varying the low cut. [DeepPoint](DeepPoint.v) already
   isolates the full-marker price from a delayed marker line.
2. For the port, extend [ComposeCert](ComposeCert.v) to recognize
   forwarding rows within a mixed declaration stream. Prove that the
   reader returns a graph and the actual visible bodies, then move
   [ComposeRun.prefix](ComposeRun.v) to that invariant. Separate
   validity, typing and executable visibility. Check native names,
   opaque rows and valued locals before predicting an exact cost.
   [compose.mjs](compose.mjs) already gives a valued-slot counterexample.
3. For alias and forwarding mixtures, charge both the stored spine
   and occurrences inside each lambda. Recheck that queries
   selecting stored arguments do not erase the observation before
   applying the Scott argument. The earlier 632/633 thresholds
   remain scoped to the alias grammar.

### Replay and capacity

Use `python3 -B indexed/edge_pair.py --lean-root /workspace/leanport --controls`
from `verification/cloud/lean4lean`. See [REPLAY.md](REPLAY.md) for
fresh builds. The machine showed 17 GiB RAM, 16 GiB cgroup memory,
no swap, five visible CPUs and four CPU equivalents. The overlay had
about 5.7 MiB free initially and **under 1 MiB** after these records.
Use fresh RAM-backed paths if available and check free space before
writing. The `/dev/shm/lean4lean-{linked,signal,compose,inside,edge}[-reproduction]-v1`
trees and the toolchain environments `/tmp/sid/env` and
`/tmp/toolchain-v1/env` were available here. Revalidate before reuse.
No cache is a substitute for the committed audit. If the checkout
runs short of space, use a separate RAM-backed local shared clone with a sparse
working tree and the same remote,
after checking history and preserving any local work. Keep previous
objects and archives intact.

## Checkpoint following `88578e613`

Start with [stored programs and the limits of sharing](SEEDS.md),
[simultaneous optimality](SIMULTANEOUS.md) and the [current replay
guide](REPLAY.md). Prior work lists below are historical. The checkout
started clean and matched GitHub at
`88578e613356b5fba3ef1a56a0ab6552acf3420c`. The original research
checkpoint `2b232bc3b` is an ancestor. LeanPort remained clean at
`5aaf5789ca978a823f2bca76d8882281b61cdf79`. Use only the research
branch, preserve historical evidence, leave Pages aside and keep
`full_port_complete=false` and `proof_acceptance=false`.

Both verification passes in [REPLAY.md](REPLAY.md) succeeded, including
26 negative controls. Four paired replays add 40 modules and 251
closed queries. The cumulative review covers 162 archives. Separate
paired runs cover 179 generated examples and four fixed-fuel tests
of the nine-declaration candidate. About 6 MiB of persistent space
remained after the archives were committed.

### Results to build on

* [SeedPublic.admission](SeedPublic.v) covers finite, prefix-linked
  batches with stored spines, bare names and operator aliases.
  The final history certifies every body again at the original fuel.
  Eventual typed WHNF requires room and avoidance of the native hook.
  Residual public checking and conversion both have exact prices.
* [SeedSwitch.switch](SeedSwitch.v) gives an admitted 316-declaration
  table that switches between no normal observations and exact eager
  reflection of weak-head halting after 317 shared calls. Ordinary
  public checking holds for the identity test. Arbitrary typing of
  all lambda programs remains conditional.
* [SeedSharp](SeedSharp.v) and [SeedAttain](SeedAttain.v) give exact
  maxima for every positive table size and every
  nonnegative call count. The minimum sizes for separating the two policies
  are 632 raw and 633 typed **within the alias grammar**.
* [Doubling.separation](doubling/Doubling.v) goes outside it. Each
  successor function applies its predecessor twice. With 17
  declarations this takes 131,072 rounds. Both public checks
  succeed at fuel 2. Eager succeeds exactly from 3 and normal never
  succeeds. No declarative history extension for these bodies yet.
* [JointBoth.rectangle](JointBoth.v) attains both minimum adaptive
  count and minimum height for every split and every depth,
  even with a structural cap on impossible replies. The fixed-list
  result in [JointFlatList](JointFlatList.v) covers D ≤ U.

### Next work

1. Prove the declarative history bridge for composition. Start with a
   unary global call whose argument is a bound variable in a one-slot
   telescope. Use [SeedCheck](SeedCheck.v) on the **body** with
   that context. Extend the local lambda inference and substitution
   proofs to this body, then transport through `certificate_iff`.
   First cover one step, then prove admission and certification at
   every chain length. Keep scope, freshness and partial WHNF
   coverage distinct.
2. Generalize composition to a list of unary operator references
   under each lambda, allowing any backward edges. Test the recurrence
   `work(i) = 1 + sum(work(j) for j in body(i))` on pure forwarding
   chains. Prove a sharp size bound charging all stored calls under
   binders. The old [sites](SeedMeter.v) stops at a lambda.
   [Fanout.v](doubling/Fanout.v) checks a nine-declaration example
   at fixed fuel. [The optimizer](doubling/fanout.mjs) predicts
   the first crossing at size 41 for the predecessor-power model.
   Prove the recurrence first, then optimize it. The predicted
   maximum at size 40 is below the normal round cap.
   Native names, erased arguments or opaque heads may stop execution
   early. Test those with [seedcalls.mjs](seedcalls.mjs) before
   generalizing the exact price. A parser that recovers the
   finite expansion from a real prefix would remove a manual
   invariant in [SeedBatch](SeedBatch.v).
3. For deep fixed lists, determine which ordinary winner demands
   can share a query with a signal or origin test. Compare the
   new capped adaptive tree with the separating address regions in
   [HeightPair](HeightPair.v) before summing lower bounds.
   This one-hidden-level question remains separate from admission
   of bad selector declarations and the paused 195-target port audit.

### Space and history

Startup showed 17 GiB guest RAM, 16 GiB cgroup memory, no swap,
five visible CPUs and four CPU equivalents. Only about 16 MiB was
free on the overlay. Temporary builds used `/dev/shm` after checking
the pinned parent trees. Less than 10 MiB remained on persistent
storage before the last evidence copy. Recheck capacity, choose
fresh paths and retain the historical records. RAM-backed files
can disappear. Never assume the cache is still present.

## Checkpoint following `dd6abb6b5`

Use [linked computation](LINKED.md), [the complete depth and rank
table](RANGE.md), [shallow fixed lists](FLAT.md), [signal
height](SIGNAL-HEIGHT.md) and the [replay guide](REPLAY.md).
The previous next steps below are historical. This run started with
a clean checkout at `dd6abb6b5fa2c4804d58ace7a9ae16fb9af7033c`
matching the remote, with the original `2b232bc3b` still in its
history. LeanPort remains at `5aaf5789ca978a823f2bca76d8882281b61cdf79`.
Preserve earlier audits, use the research branch only, leave Pages
aside and keep both completion flags false.

### New results

* [PolicyRounds](PolicyRounds.v), [PolicyTrace](PolicyTrace.v)
  and [PolicyScott](PolicyScott.v) handle heterogeneous linked
  identities and closed erasers, including opaque heads, both WHNF
  policies and arbitrary arrow-tree labels. Eventual success can
  depend on the seed, a closed replacement or just the budget.
  The operational correspondence does not establish arbitrary
  typing. [PolicyGap](PolicyGap.v) distinguishes the policies on
  one certifiable table.
* [LinkedRun.admission](LinkedRun.v) proves a typed result for
  checked histories in this fragment. From public checking, successful
  WHNF at some depth is equivalent to room under the round limit.
  Every returned expression is definitionally equal at the checked
  type. Public rechecking and public conversion have exact thresholds.
  This uses certified history equations and local normalization.
  [PolicyNative](PolicyNative.v) and [PolicyConversion](PolicyConversion.v)
  exhibit a certified boundary case outside the local-seed premise.
  Replacing a lambda by its convertible name can make a native hook
  decline at all fuel values. This is a coverage failure.
* With positive marker count h and width U=h+k+1, the missing
  D=U+1 case costs A+2 for total collapse. [RangeTotal](RangeTotal.v)
  gives the exact adaptive cost at every depth, including h=0.
  [RangeRank](RangeRank.v) gives all numerical ranks and numerical
  collapse at every depth for h positive. [RangeFlip](RangeFlip.v)
  proves both cost ratios unbounded along two splits of the same
  width at D=U. [FlatFixed](FlatFixed.v) solves shallow fixed lists.
* [SignalExact](SignalExact.v) proves the least maximum coordinate for
  the total decision. It is D+2 at positive h and U ≥ 3, min(D+2,4)
  at h=1,k=0, and one at h=0. At positive h and U ≥ 3 the
  [lower bound](HeightForce.v) survives an all-ranks promise.
  [SignalTwo](SignalTwo.v) attains both minima at width two.

### Next work

1. Extend [PolicyRounds](PolicyRounds.v) to a bare named seed.
   For a first step admit one closed local body, with no universe
   arguments. Split the innermost reached application on
   `core_reduce_native`. Use the sharp negative controls from
   [PolicyNativeType](PolicyNativeType.v) and [PolicyConversion](PolicyConversion.v).
   A blocked or erasing outer head must suppress that hook. A fully
   forwarding prefix exposes it, or consumes an extra round to open
   the seed. Use [policytrace.mjs](policytrace.mjs) with `--emit`
   for finite checks. Once a certified body is available, distinguish
   public checking from the additional conditions for successful WHNF.
   Try stored spines next, with induction on the prefix in which
   a body was checked. Keep universe instantiation, unvalued local
   slots and the separate universal-typing assumption explicit.
2. Prove simultaneous query-count and height optima at larger widths.
   For D ≤ U lower the signal threshold in [FlatUpper](FlatUpper.v)
   and the mixed case in [DepthSmall.linear](DepthSmall.v) from U+2 to D+2.
   Track the transcript through `FilterLight.widen`, especially empty
   padding. The updated [finite optimizer](flat.mjs) supports this.
   For D ≥ U+1 the height of [DepthRay](DepthRay.v) already equals
   D+2. Check all low and high winner coordinates and fallback branches.
   Fixed-list length above U remains open in general. Use
   [SignalCap.table](SignalCap.v) as a depth-independent upper
   bound on length. Seek disjoint probes forced by [HeightPair.region](HeightPair.v),
   [FlatPrice](FlatPrice.v) and [RidgeLower](RidgeLower.v).
3. Keep these claims separate from the paused 195-target audit, the
   one-hidden-level versus two-oracle distinction, and the open
   admission problem for the bad selector family.

### Workspace

The cgroup had 16 GiB of RAM and four CPU equivalents, with about
17 GiB visible to the guest, five visible CPUs and no swap.
Only about 31 MiB of overlay space was free at startup. Recheck
before writing. This run used fresh directories on `/dev/shm`
for compilation and recursive replay and copied the compact evidence
only after verification. Verify availability, permission and size of
that filesystem and the cached parent trees each time. Avoid
overlapping memory-heavy kernel phases. Do not remove other trees
or historical archives to recover space.

About 16 MiB remained after archiving the four pairs. The next
large run needs more persistent space or verified temporary storage.
Two pinned sources, `RangeRank.v` and `RidgeEasy.v`, have a final
blank line flagged by `git diff --check` against the prior checkpoint.
They were retained byte-for-byte after replay. Altering these files
also changes the source pins for both marker extensions.

## Current checkpoint after `444ec812c`

Read [the exact cost](TRIPLES.md), [the value of a depth bound](DEPTH.md),
[heterogeneous calls](SPINES.md), [arbitrary program traces](WORDTRACE.md)
and [the paired checks](REPLAY.md). The earlier work lists below are
historical. This run started with a clean checkout matching GitHub
at `444ec812c003342b6058b8fe20faa70df047d42c`. It includes
`2b232bc3b24f8ecf5eb8efdc1f2ae3b82aeebcc6`. The LeanPort dependency
is still `5aaf5789ca978a823f2bca76d8882281b61cdf79`.

### What changed

* [SpineRun.replay](SpineRun.v) connects a linked batch of named calls
  over local arrow programs to admission and certified histories.
  [SpineEqual](SpineEqual.v) supplies the public and declarative
  comparison. Two copies of a block suffice to stabilize the type
  analysis. The [alpha test](SpineObserve.v) can still distinguish
  equal summaries. Two [reachable tables](SpineTrapProfile.v)
  show exactly which words have an error hidden from the restricted
  raw observers. Keep signature and type information in the invariant.
* [WordTrace](WordTrace.v) relates public normal reduction through
  those named calls to open, arbitrarily labelled weak-head traces.
  The round cap and erasure matter separately. [WordScott](WordScott.v)
  proves the precise boundary at which all closed classifiers satisfy
  a vacuous observational test. The raw computation theorem does
  not imply the restricted history types every program.
* [TripleTotal](TripleTotal.v) closes the single-input adaptive
  total-collapse gap for the public marker output. The cost is A+3
  at U ≥ 3 and two at U=2, with A = `MarkerSplit.charge h k`.
  The numerical optimum divided by this optimum is at most 191/82,
  attained only at (h,k)=(1,4). [DepthTotal](DepthTotal.v) proves
  A+2 exactly with a known successor-depth ceiling D ≥ U+2. Exact
  depth gives the same problem. [DepthSmall](DepthSmall.v) gives
  U+1 as an upper bound for D ≤ U. At (9,7) the unrestricted total
  and numerical optima are 1,107,981 and 1,111,298.
* [The latest review](triple_pair.py) extends the earlier immutable
  records with four pairs, 43 new modules and 217 new closed queries.
  Keep the single hidden level distinct from the two-oracle
  [OutputLower](OutputLower.v) problem.

### Next work

1. Generalize [WordFlow](WordFlow.v) from the two admitted tables
   to linked declarations. Record the exact lookup, transparency
   and native reduction conditions of each head in [SpineRun](SpineRun.v).
   Start with an opaque declaration before an eraser. A blocked
   unfold can return a stuck term while an opened one discards a
   divergent argument. Compare normal and eager policies separately.
   Preserve the empty-universe and assumption-slot requirements unless
   proved unnecessary. Relate public success to a *typed* trace only
   under the history and checking premises.
2. Close D=U+1. In [triples.mjs](triples.mjs) inspect `boundControls`
   and in [DepthFloor](DepthFloor.v) inspect `needed`. Use the first
   marker shifted by U+1 and gated by all markers in place of the
   old floor of depth U+2. Prove lower-hit failure, validity of each
   edited level, the dropped-floor case and disjointness. The tests
   give only finite evidence. In particular the new floor can
   exceed the old reference on a full mask, so
   [GuardBound.criterion](GuardBound.v) needs its bound rechecked.
   Try [DepthSmall.boundary](DepthSmall.v) instead. On the all-marker
   signal line the new floor equals the old one for every signal
   value. Check escape there. Outside the full mask the floor is
   disabled, so the old repairs can retain their lower hits.
   In [GuardBound.extra](GuardBound.v) the dropped-floor probe is
   used only to obtain one full mask. State the counting step with
   that premise directly. Below that boundary, optimize
   the shallow machine. The zero-origin premise of [EscapeExact](EscapeExact.v)
   and the unrestricted depth used in its lower bound need attention.
3. Keep the full-port audits separate. No production checker result,
   admission of a bad selector family or
   end-to-end port claim follows from the query counts or the two
   reachable tables.

### Workspace notes

At startup `free` showed about 17 GiB, cgroup memory was 16 GiB,
CPU quota 400000/100000 across five visible CPUs and swap zero.
The overlay had 23 MiB left. To keep room for Git and the new
archives, the single-link development cache
`/workspace/scratch/finish-dev/.lia.cache` was losslessly compressed
to `.lia.cache.gz`. Its uncompressed digest before and after was
`62610a7f4bafb01fce09c3579f47edf4195c9034623e86f7d62cac642472defd`.
The cached parent object trees were left untouched. Use fresh paths
under `/dev/shm` for larger builds if space is still tight. Check
current sizes and toolchain identities again before starting.

## Earlier checkpoint after `7c4adbe4e`

Read [CALLS](CALLS.md), [LOCK](LOCK.md) and the first section of
[REPLAY](REPLAY.md). The earlier lists of next steps below are
historical. This run started with a clean branch at `7c4adbe4e`,
confirmed the original `2b232bc3b` ancestor and used the cached
LeanPort checkout at `5aaf5789ca978a823f2bca76d8882281b61cdf79`.

* [CallEqualPublic](CallEqualPublic.v) characterizes the public
  equality result at every fuel for two named applications to
  local programs and for both orders of an application against
  a local program. [CallEqualPath](CallEqualPath.v) composes
  successful paths in the same environment and context.
* [CallChainPublic](CallChainPublic.v) treats arbitrary positive
  depth for a repeated name applied to a local identity. The
  public equality threshold is independent of the nesting depth.
  [CallChainCap](CallChainCap.v) separates it from the WHNF
  round cap. [CallChainNegative](CallChainNegative.v) starts with
  a successful admission and gives a common WHNF and raw equality
  without a typed application. Do not use raw equality as an
  admission invariant.
* [CallEqualWork](CallEqualWork.v) checks the strict work count
  and a result-preserving shortcut for universe comparison. The
  source checker has not changed.
* [EscapeExact](EscapeExact.v) gives exact adaptive escape costs
  for all marker and outside counts under the zero-origin promise.
  [FilterTotal](FilterTotal.v) lowers the unrestricted upper bound
  for a single hidden level to A+k+3. [LastTotal](LastTotal.v)
  raises the lower bound to A+3 at width at least three, settling
  every split with k=0 and leaving a gap of k otherwise.
  [FilterStrict](FilterStrict.v) proves that total collapse is
  strictly cheaper to decide than numerical collapse for every
  h ≥ 1. The minimum saving proved is 2^k. At h=9 and k=7 the
  bounds imply a saving of at least 3,310.
* The latest [reviewer](lock_pair.py) adds ten archives containing
  37 new modules and 183 new closed queries. Keep the earlier
  audits immutable and keep both project flags false.

### Next proofs

1. Generalize [CallChainInfer](CallChainInfer.v) and
   [CallChainSemantic](CallChainSemantic.v) from one repeated name
   to an application spine carrying a list of names and distinct
   signatures. Start with two names and an arbitrary local
   argument. Prove first-error order and the exact inference
   threshold by a fold over adjacent result and domain types,
   using [ReferenceInfer](ReferenceInfer.v) for the first edge.
   Test a deliberately mismatched middle edge between two
   well-typed endpoints. An outer constant function can hide
   that error from reduction. Require the history certificate
   for the declarative iff. Then connect the result to admission
   and the explicit arrow-program computation trace.
2. For total collapse start with h=k=1. The bounds are six
   and seven. [LastPath.last](LastPath.v) puts all ordinary
   distinctions on a positive execution and [LastReserve](LastReserve.v)
   forces two additional full-marker questions there. To close
   the remaining gap, investigate whether a delayed outside price
   can also require an outside-line question on that path. A
   price above b may conceal the very edits needed for counting.
   The [two floors](lastprice.mjs) show why simply moving the
   low signal winner to a greater height can give a wrong result.
   The h=2, k=0 decision now costs exactly five.
3. For k positive the proof of [FilterTotal.outside](FilterTotal.v)
   tries the outside routes before the marker axes. Once one is
   free, a missing marker axis would itself witness the higher
   cut, so it need never be tested separately in that branch.
   The branch to improve first is [FilterHeavy](FilterHeavy.v).
   Determine whether the last successful low winner constrains
   which outside routes can still be free. Keep the two-hidden-level
   question and its promise separate.

---

## Current results since `b3e630e8f`

* [Named applications](REFERENCE.md) use a real earlier constant.
  [ReferencePublic](ReferencePublic.v) handles any translated arrow
  signature, a local argument, an empty universe parameter list
  and arbitrary translated assumption slots. The inference and
  checking equivalences use the certificate of the actual environment.
  [ReferenceRun.replay](ReferenceRun.v) treats any finite sequence
  of linked, non-axiom calls in execution order. Each call can name
  an earlier result with an appropriate signature.
* [ReferenceCap.boundary](ReferenceCap.v) gives a body which checks,
  is admitted and has a certificate but exhausts public WHNF at every
  depth fuel. It uses at least 100,000 calls to an earlier open
  identity. [ReferenceWhnfChain](ReferenceWhnfChain.v) separates
  the local round count from depth. Preserve both counters.
* [Two cuts](PEAK.md) characterize **all** numerical ranks with
  the marker output. At h=9 and k=7 the exact adaptive query cost
  of numerical collapse is 1,111,298. [PeakExact](PeakExact.v)
  reserves one full-marker winner to settle two tests with one
  answer. The earlier rank-19 cost of 1,107,980 concerns one fewer
  rank. Total collapse admits a finite adaptive procedure. At
  width three and above every finite fixed list fails, even on
  inputs attaining every numerical rank. Width two needs exactly
  two adaptive queries or three fixed ones.
* [OutputLower.both](OutputLower.v) gives 1,238,285 as an unrestricted
  lower bound at width 17 when both levels are hidden. It is sharp
  on the explicit [promise](OutputPromise.v). Do not apply this
  two-oracle bound to the single hidden level.

### Next work

1. For the port, characterize `check_defeq` on a named identity
   call and its argument. Start with the repaired pair using
   [ReferenceInfer.header](ReferenceInfer.v) and
   [ReferenceWhnf.applied](ReferenceWhnf.v). Compare definition,
   theorem, opaque and assumption under the same declared signature.
   Raw equality may consult proof irrelevance and use different
   unfolding rules. A stuck WHNF alone does not settle that question.
   Next try the [nested chain](ReferenceWhnfTyped.v) at the round
   boundary. The accepted body theorem already supplies a certificate.
2. For escape alone with u(0)=0, h≥2 and k>0, close the one-query
   gap h+k+2 to h+k+3 in [SignalRouteLower](SignalRouteLower.v).
   Test whether a single outside-axis observation can also classify
   the signal when it is obligatory. Check levels using imax in
   both argument orders. For total collapse with one hidden level,
   try sharing high observations in [PeakExact](PeakExact.v) with
   [SignalRouteFast](SignalRouteFast.v). A finite height chosen
   solely from h,k fails by [PeakStatic.pair](PeakStatic.v).
3. Preserve the distinction between a decision problem and a promise.
   The [switching lemma](PeakSwitch.v) only applies after proving a
   disjoint extra region. The full-marker low probes broke that
   approach to numerical collapse. See [the failed argument and
   exact algorithm](PEAK.md).

### Replay and space for this checkpoint

[The paired guide](REPLAY.md) starts with the current command.
For the reference series recompile the bottom prerequisites over
cells. For the other three pairs rebuild over marker. Use dedicated
fresh directories. The full inventories differ by parent. This run
used RAM-backed staging and left the older parents intact. Check
available space again before writing. One inactive scratch arithmetic
cache, `/workspace/scratch/resume-dev/.lia.cache`, was compressed
losslessly as `.lia.cache.gz`. Its uncompressed SHA-256 is
`a974b683c9ae2352c9fbfc75a871488ccdec43e0ddf06a64fa6b6eece2363bc1`.
It is not needed for replay.

## Earlier checkpoint

Since `c34d41e6e` the branch adds the following results.

* [Original bottom](BOTTOM.md) covers every finite arrow annotation
  and the full variable, lambda and application grammar. The public
  procedures have exact predictions at every fuel in every executable
  environment. The matching declarative theorem assumes VEnvWF and
  DefEqInjectivity. See [BottomPublic](BottomPublic.v) and
  [BottomNormal](BottomNormal.v). For the article's self-application
  the public checker rejects at 6+L despite returning the identity at
  WHNF fuel two. [BottomSelfObserve](BottomSelfObserve.v) classifies
  all five measured thresholds after retagging the operator.
* [Larger histories](HORIZON.md) require only the B lookup for
  executable transport. The semantic result uses a validated chunked
  history containing the small block. [BottomRun.checked](BottomRun.v)
  covers mixed independent batches and rejects reserved names even
  when declarative installation is possible.
* [Checked equality paths](FLIP.md) have a two-call realization at
  unchanged fuel for indexed leaves. Direct comparison costs at most
  two more units. At original bottom leaves the direct loss is one.
  Closed examples witness both bounds at every fuel from three onward.
* [Crossings](GUARD.md) and [selector equality](GUARD-RANK.md) have
  exact numerical query costs for the marker output. At arity 17,
  h = 9 and k = 7, the crossing at 18 costs 1,107,979 queries and
  selector equality at rank 19 costs 1,107,980. For total collapse
  the latter is an unrestricted lower bound, sharp with the one
  valuation promise in [GuardRay](GuardRay.v). All results here
  concern the stated fragments. Keep both port flags false.

### Next proof to try

Decide how many additional queries, if any, total collapse needs
for the marker output on arbitrary scoped inputs. Start with
[GuardBlock](GuardBlock.v). Charging the signal gives exactly the
ranks through U+2 and prevents crossing U+2. Contrast this with
[GuardRay.escape](GuardRay.v). Test whether the signal can be
observed while making one of the required inner probes. At zero
outside support, the active marker price does not depend on t.
A test with a large t may detect a blocked ray but hide a critical
witness that exists only at small t. Any adaptive lower bound
must handle that overlap. [GuardBudget.saving](GuardBudget.v)
only removes a query when the two inputs agree everywhere the
reference is positive. The pair in GuardBlock lacks that property.

For the port, move from [independent batches](BottomRun.v) to a
single real reference to an earlier value. Start with the identity
at an earlier declared arrow type and compare transparent against
opaque lookup in application. Use [the history experiment](horizon.mjs)
as finite controls. Prove an exact lookup and reader invariant
before trying delta costs. The unresolved beta and delta directions
in the older notes below still apply.

### Replay and space

This run left under 30 MiB free. Check again before writing. Allow
room for the Git index as well as compiler and kernel output.
Read [REPLAY.md](REPLAY.md) first. The eight additional replays
extend cells or marker. The two new marker pairs are separate
extensions of the same parents. To reproduce liftguard, include
the seven guard modules in its ordered list, as
[horizon_pair.py](horizon_pair.py) does. Preserve the parents,
audited logs and the older complete-port evidence. If this workspace
persists, look under `/workspace/scratch` for `cells-v1` and
`cells-reproduction-v1`. Each can serve as the reviewed parent
for [extend.py](extend.py). For a follow-up to the ordinary
program results, take the ordered list from the corresponding
`price-v1` or `price-reproduction-v1` manifest and append the new
module names. The price builds are incremental. The driver expects
a parent built with `check.py`, so pass cells as the parent and
use a fresh destination. Keep the parent objects immutable. Check
the environment scripts `/tmp/sid/env` and `/tmp/toolchain-v1/env`
and the LeanPort revision before use.

## Results since 7ee394439

* [Public checking of arrow programs](ATOM.md) connects the full
  ordinary term grammar to executable `infer`, `check` and
  `check_defeq` at every fuel. Allow open terms with a typed list of
  assumption slots and arbitrary Boolean labels on the atoms.
  For scoped closed terms,
  [admission and history certification](AtomBridge.v) agree with
  sufficient fuel and source checking in the specific seven-action
  history. This addresses the ordinary fragment of the
  [arbitrary-tree construction](../arrows/README.md). Universal
  untyped computation still depends on its own conversion criterion.
* [Declarative results](DLEAF.md) include termination of typed
  source programs, exact common-type equality, a free algebra of
  arrows and genuine dependent cells, and equal-sized families of
  2ⁿ certifiable histories with the same sound endpoint. One selector
  masks every difference in public evaluation, the other reveals
  every bit. A dependent cell cannot in general be treated as a
  rigid atom by the source type checker.
* [Dependent executable motives](DEXEC.md) have a first counterexample
  to the depth forecast at 15 forks and a sharp six-value spectrum
  at fixed shape statistics. The exact costs include the public
  theorem check. Right-comb probes recover a hidden header statistic
  with ⌈log₂ K⌉ adaptive or K−1 fixed calls.
* [Trial admission of a hidden body](GROUP.md) has exact adaptive
  cost for every n at p ≥ 23, and through n = 6 for every p. Fixed
  batches need 2ⁿ−1 calls at p ≥ 24. The false timeout at six bits
  forces seven calls below p = 24. At p = 23 longer words actually
  benefit from those extra timeouts. [Protected suffixes](SpillBound.v)
  give a stronger lower bound down to zero padding.
* [The enlarged collapse family](MARKER.md) charges for a second
  sort of repair when no outside coordinate is live. The exact cost
  on that promise gives a stronger unrestricted lower bound. The
  maximizing split changes at odd arity 5 and even arity 18.

## Earlier suggestions at c34d41e6e

The larger-history and symmetry targets below are now addressed by
[HorizonPublic](HorizonPublic.v) and [FlipPublic](FlipPublic.v).
[AtomDecision](AtomDecision.v) now predicts both the exact first
decisive fuel and the final result for public equality, including
early failures. [AtomPrice](AtomPrice.v) handles the last recursive
layer. [AtomRaw](AtomRaw.v) gives the exact common-type raw cost.
[AtomSharp](AtomSharp.v) proves the old height bound sharp at every
height and gives the precise public declarative criterion. When
atoms disagree, an acceptance equivalence at fuel three can still
leave the checker declining until seven.

1. Abstract the lookup, supported-form and comparison facts used by
   [AtomAdmit.public](AtomAdmit.v). Start with an unrelated safe
   opaque extension of the seven declarations at a different fresh
   name. Test a typed program with nested applications, an ill-typed
   program and distinct variables before generalizing. Check for
   environment-sensitive shortcuts even if the extra name never
   occurs in the input.
2. A focused intermediate target is to prove that successful
   checked equality is symmetric at the **same fuel** on this
   image. Use [the exact formula](ATOM.md), including symmetry of
   the alpha test on this restricted grammar and invariance of raw
   cost under equivalent type annotations. Do not assert symmetry
   of timeout or rejection. [price.mjs](price.mjs) includes the
   atom versus depth-12 product example with costs 3 and 14.
3. Keep [DLeafEscape](DLeafEscape.v) as a negative control on any
   extension to dependent cells. The source result type can escape
   that grammar.

For the shorter games, [spill.mjs](spill.mjs) with `--check --tail`
meets the protected-suffix lower bound in five additional games
s = 1 through 5, k = s+1, p = 23−s, n = k+6+s. Prove the ascending
prefix exclusion first. A mismatch at an earlier prefix that forces
a timeout needs a run of ones through the sixth bit of the central
block, irrespective of the s trailing bits. The longer suffix is
still an obstacle when s ≥ 6. For collapse, any proposal for using
the signal coordinate in the inner edits must retain the unbounded
escape ray. See the failed guard in [MARKER](MARKER.md).

Earlier checkpoints follow.

---

# Continue from the tree checking and admission results

Stay on `research/dependent-observers`. Check the live remote,
local edits, actual cgroup limits, disk and cached tools before
starting. Keep `full_port_complete=false` and `proof_acceptance=false`.
Preserve every earlier audit. Leave GitHub Pages aside.

## Results since b8f592811

* The [arbitrary arrow translation](MACHINE.md) already links
  source termination and returned terms to public `whnf`. Its
  universal typing criterion still requires a separate hypothesis.
  [The tree-motive results](SHAPE.md) work inside a certified
  seven-declaration environment with one computed fibre at all leaves.
  They give exact operational and declarative conditions for inference,
  equality and admission, allowing different body and header trees.
* The [tree forecast](MOTIVE-TREES.md) fails first at 31 forks. Its
  unbounded error comes from a fresh 256-node alpha test on each
  subtree. [The corrected formula](SHAPE-ALPHA.md) has a sharp
  21-value spectrum even at fixed fork count and three fixed depths.
  Universe normalization can produce 2ᴿ atoms at positive offset.
  Keep fuel estimates separate from memory estimates.
* [An opaque endpoint](SHAPE-HISTORY.md) can have 2ⁿ proposed histories
  whose bodies all have a type. Exactly one scan is valid. In a
  separate [black-box identification game](SHAPE-AUDIT.md), discovering
  an n-bit body using only trial admissions takes exactly 2ⁿ−1 calls
  for all n iff the number of common zero turns is at least 28.
  Shorter padding fails already at n = 2.
* [Total collapse](SPLIT.md) has an exact adaptive cost on the
  single-winner edit promise. The optimal split first moves away
  from equal groups at arity 13. Its lower bound applies also when
  both levels are hidden. The unrestricted finite optimum remains open.

## Next proof to try

**Transport the result to genuinely dependent binder leaves.**
Start with `A(i) = Π x : B(i), C(i,x)`, using a readable type
C with a real occurrence of x, and the identity at A(i) as each
minor. Test beta substitution at the two different binder depths
before adding another fork. [Neutral domains](NEUTRAL-DOMAIN.md)
and [ShapeSub](ShapeSub.v) are the starting points. Check typing of
both minors and the header separately. Recompute the exact number of
syntax nodes at the closed leaves before predicting inference fuel.
Use [ShapeDeclApart](ShapeDeclApart.v) as the pattern for a
declarative converse. A first filter is whether agreement of two
tree types still recovers both the shape and the outer index.

For the shorter game, `audit.mjs` suggests 3 · 2^(n−2) − 1 for p = 27
and n ≥ 2. Try grouping together just the pairs with a common prefix
of length n−1 ending in 1. Prove a trial has at most one exceptional
group. For the upper bound, try these pair probes before the singleton
probes and leave a singleton as default. Treat this as a conjecture.

A [replay](REPLAY.md) extending the tree sequence should use the
padding pair and both arity parents. Preserve independent manifests
and check every overlapping object. The [full-port audit](../../CONTINUE.md)
and the stopped 195-target check remain separate. No theorem here
proves injectivity for arbitrary accepted histories or an admitted
collapse of the typed calculus. The earlier work follows.

---

# Continue from dependent checking and the cost of total collapse

Use only `research/dependent-observers`. Check the live remote and
local edits first. Keep `full_port_complete=false` and
`proof_acceptance=false`. Leave Pages aside. Preserve the historical
evidence. The [replay guide](REPLAY.md) separates archive review,
fresh recursive checks and finite tests.

## Results since 0e97fc965

* [The dependent motive](MOTIVE-CHECK.md) now has exact all-fuel
  equations. Raw comparison follows the written index even on an
  ill-typed call. Public inference and checked equality catch it.
  [Admission](MotiveAdmit.v) covers safe definitions, theorems and
  safe opaque entries. [History checking](MOTIVE-HISTORY.md)
  separates the validity of a scanned trace from the soundness of
  its endpoint, even under a common readable continuation.
* [Two queries per support](SUPPORT.md) decide the entire declarative
  selector spectrum with public inputs. The [penalty](PENALTY.md)
  now has sharp costs for arbitrary depth and without a depth promise.
  With no promise, deciding whether equality holds at all finite
  ranks together costs one more query than deciding total collapse
  on that family. A [hidden input](WINDOW.md) changes
  the minimax collapse cost to asymptotically U · 2^(U−1), with the
  same leading term when both sides are hidden.
* [Identification](IDENTIFY.md) costs exactly 2^U + U · 2^(U−1)
  evaluations and can attain optimal height at the same time.
  [Sort comparison](COMPARISON.md) connects this decision to
  executable `level_equiv` and `check_defeq` and gives exact fuel
  thresholds. The [imported completeness proof](UniverseCompleteness.v)
  is credited to the pinned LeanPort source.

## Next proof to try

**Prove the [tree-shaped motive forecast](MOTIVE-TREES.md).** The
[probe](ShapeProbe.v.in) uses real LeanPort methods. Its predictions
are experimental. Retain the existing [arbitrary arrow emission and
weak-head correspondence](MACHINE.md) as a separate result.

1. Start with the level `l(leaf) = 0` and
   `l(fork a b) = imax(l(a),l(b))`. By induction and
   [LevelNormalize.profile](LevelNormalize.v), the second projection
   at l(t), evaluated on any argument, should be one plus t's
   right depth. Prove the exact sort returned for a tree of
   fibres, including under every extra binder on a right turn.
2. Extend [MotiveUnder](MotiveUnder.v) and [MotiveCompare](MotiveCompare.v).
   Compare each instantiated tree with its closed version. Test the
   left branch first. Prove cost by maximum depth on agreement
   and leftmost depth on disagreement. Check the alpha shortcut
   separately for large terms and for closed minors.
3. Recover the right-depth contribution of the proof shortcut and
   the cost of both minors. The empirical formula for inference is
   max(9, 5+k, 5+R), where k is index delay and R is right depth.
   Use the all-fuel equations to obtain typed equality and fresh
   admission. A separate induction must recover the fibre index
   through arbitrary products for the declarative converse.
4. For an archive combining the two developments, start from the
   motive pair. Add `LevelNormalize` and only the extra dependencies
   actually needed. Compare every shared object with the level pair.
   Do not rebuild over any old archive.

## Other open questions

* [WindowCount](WindowCount.v) deliberately overcharges the exceptional
  supports. Count the three classes of enabled positions exactly
  as in [the experiment](WINDOW.md). The larger problem is the
  additive gap of order 2^U. Can one lower the input-identification
  cost for collapse alone, or require extra queries for constant
  floors as well as unique winners?
* No admission theorem here constructs a collapsing executable
  recursor. There is no general injectivity theorem for all accepted
  histories. The independent [full-port audit](../../CONTINUE.md),
  including the stopped 195-target run, remains separate.

This host had 17 GiB of visible RAM, a 16 GiB cgroup limit, a
four-CPU quota, no swap and about 1.3 GiB free disk late in the run.
Check again before building. Avoid overlapping two large motive
checks under memory pressure. Keep both toolchain directories,
their arity parents and the pinned checkout if available. Earlier
instructions below describe previous checkpoints.

---

# Continue from executable gate checks and sharp selector costs

Stay on `research/dependent-observers`. Check the actual remote head,
local edits, cgroups and disk first. Preserve the old evidence and
both false flags. Leave Pages aside. Use the [replay guide](REPLAY.md)
for verification. The earlier notes below give the history.

## What now has a proof

1. [Nested gates](GATES.md) allow independent written indices
   throughout arbitrary trees. [Public checking](GATE-CHECK.md)
   for the concrete Church layouts is a postorder traversal through
   the first mismatch. The maximum visited index cost controls
   `infer`, `check`, `check_defeq` and `admit`. On success a certified
   extension follows. Comparing the raw proof with either answer
   can succeed on a mismatch. It is unsound to use this comparison
   alone as a typing test.
2. [Neutral domains](NEUTRAL-DOMAIN.md) put a real application of
   one binder to an earlier variable into a header. A mismatch there
   can suppress the entire rightmost universe test.
3. [Penalty inputs](SPARSE-OPTIMUM.md) separate the adaptive costs
   of rank two and total collapse. The matching lower bounds use
   depth-one outputs. Rank two has a depth-independent upper bound.
   The total upper bound uses depth at most one.
4. [Recognition](UNARY.md) has sharp bounds at all arities and
   without a depth promise. [Single-row total collapse](BOTH-TOTAL.md)
   under a regularity promise, [testing both properties](JOINT-TOTAL.md)
   without a promise and [multiple rows](BLIND-ROW.md) are different
   games. Every bound uses a declarative world or numerical levels.
   None supplies an executable collapsing history.

## First proof for the next run

**Prove the [index-dependent motive experiment](MOTIVE.md).**
The 240 exploratory cases compare a motive returning B(i) → B(i)
against the two identity proofs in their respective fibres. With a
wrong index, raw conversion can reject agreement with the very
branch returned by evaluation. Verify the first decisive responses
and their persistence for all fuels. Start with inference in the
mode that assumes the argument is typed. Use the conversion result
in [SyncFilter](SyncFilter.v) to test the proof-irrelevance shortcut.
Then prove declarative typing of the matching calls, rejection of
the mismatched calls and certified extension on successful admission.
The observed threshold for checked equality is one unit higher
on success than on a type mismatch. Keep this as a conjecture until
the public method equations are proved.

## Other directions

* Try depth two for total collapse at the same public penalty
  input. Is one high-signal test per word enough to establish cut
  two and unbounded escape together? Challenge that idea with
  shifted or delayed guards. The depth-one proof uses persistence
  immediately above cut one.
* For arbitrary public inputs, try one maximal feasible point per
  zero pattern at each numerical cut. On any fixed pattern,
  evaluation should preserve finite nonempty componentwise maxima.
  This could replace the whole bounded grid by support probes.
* For multiple hidden recursors, determine whether the input-origin
  charge in the frontier computation is necessary in addition to
  all regularity and liveness probes.
* Prove public admission after adding a beta wrapper to one neutral
  `F x`. See the [separate prototype](NEUTRAL-DOMAIN.md). It is
  outside the kernel archives.
* The full port, general injectivity, executable acceptance of
  collapsing recursors and the historical 195-target audit remain
  unresolved. `full_port_complete=false` and `proof_acceptance=false`.

---

# Continue from computed indices and optimal recognition

Work on `research/dependent-observers` only. Verify local and remote heads
before editing. Preserve all historical proof sources and evidence. Keep
Pages aside and leave both `full_port_complete=false` and
`proof_acceptance=false`. The older checkpoints follow this one.

## Latest results

* [Decision trees](DECISION.md) relate arbitrary labelled lambda guards,
  open arrow programs and the two actual reduction relations in both
  directions. Public misses can return different syntax from active
  normalization. [Typing](DECISION-TYPING.md) excludes misses. A fixed
  left index forces a typed terminating guard to choose left in an
  empty term context.
* [Computed indices](SYNC.md) support both typed choices. The index
  and major compute independently. Their agreement is a typing
  obligation even though the public evaluator ignores the index on
  a hit. `SyncChoice` separates the answers and has unbounded index
  cost at constant public cost. The enclosing call has two arbitrary
  decision trees below it. Only that outer call has a computed index.
* [Zero faces](ZERO-FACE.md) classify the maximum after one activation.
  [Axis prefixes](AXIS-PREFIX.md) remove the numerical cut scan for
  every block whose outputs are semantically imax-free. This condition
  is decidable with a constructive equivalent expression. The
  [hidden-level game](HIDDEN.md) now has a matching lower bound for
  **every** depth and U ≥ 2. The separate [adaptive selector triple
  problem](HEIGHT.md) has an exact height tradeoff at U = 3 and d = 0.
* [Admission](DOMAIN.md) covers finite trees under an open P. Comparison
  examines a prefix through the first crossed leaf. The public
  declaration check additionally inspects the rightmost depth and
  width. This gives a certified preparation result for the family.

## Next correspondence

**Test the actual public type checker on the two-program call.**
Start with `SyncChoice.call k c j b` at k = j = 0 and the certified
`BodyChecks.ds`. Compare all four b,c cases under public `infer`,
`check_defeq` and a proposed theorem with the shared goal. Use
`SyncChoice.iff_index` and `separates` to distinguish erroneous
acceptance from a fuel decline or unsupported comparison. The
declarative theorem does not predict which failures the executable
will report. For an independently readable index, increase k while
fixing j. Test whether there is an exact infer threshold controlled by
the index even though `whnf` always costs 3+j. Preserve negative
mismatches and all historical replays. Then extend `SyncRuntime.active`
to computed indices at **every** internal node. Track the original
major on raw misses.

## Other next questions

1. For the semantic imax-free class, test selector equality with
   access only to evaluations of the input and output levels. The
   optimal recognition bound concerns a single output. It leaves
   open the combined adaptive cost of recognizing a block and deciding
   its spectrum. Try sharing the high-axis witnesses between those tasks.
   Separate numerical universality from unbounded escape.
2. Finish positive-depth unary recognition. The finite games suggest
   two queries for depth one and three from depth two. Try origin,
   unit and high values. For d ≥ 2, compare max(1, imax(2,x)) against
   max(2,x), max(1,x) and 1+x. These three alternatives isolate zero,
   one and the remaining positive heights.
3. Move from `DomainTree` to a header whose right child makes a neutral
   application of a variable introduced in the left domain. Test a
   failed early conversion with an arbitrarily large skipped final
   guard. Keep a proof of actual `admit` and certified extension.
4. None of the declarative collapse procedures witnesses an executable
   collapsing history. Revisit the admissible recursor restrictions
   before drawing conclusions about Lean4Lean injectivity for the
   admitted environments.

## Recovery for this checkpoint

The checkout matched GitHub at `f95876e11` on entry, 170 commits after
`2b232bc3b`. The visible host had about 17 GiB of RAM, a 16 GiB
cgroup and no swap, with five visible CPUs and quota for four. Free
disk was about 3.5 GiB. Recheck each value. Use the existing arity
trees and toolchains if their checks still pass. Follow the
[replay guide](REPLAY.md) for the pinned pairs. Stagger the largest
kernel checks. Use a separate scratch copy for experiments.

---

# Continue from rank one and active completion

Work only on `research/dependent-observers`. Fetch and compare before
edits. Preserve old evidence, the arity trees and historical proof sources.
Keep Pages aside, `full_port_complete=false` and `proof_acceptance=false`.

## Results to build on

* [Rank one and total collapse](ORIGIN.md) gives a linear number of
  valuations per rule to decide rank one. Without an origin crossing,
  every positive rank forces total collapse by a single original rule.
  This is about valid declarative blocks, with no depth restriction.
* [Active completion](COMPLETION.md) answers the previous mixed path
  question. A readable public success in the supported certified
  histories is a prefix of a terminating active reduction. Any residual
  work only changes one demanded major. Independent typed examples
  separate public fuel, prefix length and remaining steps.
* [Compiled choices](SWITCH.md) relate the actual mixed public run and
  active normal forms to untyped weak-head halting of arbitrary open
  arrow-tree programs. They give the entire public fuel interval at
  each active length, and detect the typing of unused branches.
* [Resumed binder comparison](RESUME.md) recovers the previously
  missed proposal and is complete for the delayed header family.
* [Adaptive rank tests](ADAPTIVE.md) give exact fixed-list minima for
  selector triples. At successor depth zero, adaptive query counts
  are strictly smaller in every arity ≥ 2. The exact minima at arities
  two and three are three and five.

## Next proof for the correspondence

**Prove both directions on a class with genuine dynamic dispatch.**
The current program leaves are arbitrary but `SwitchKey` fixes each
choice statically. Replace the constant returned by the minor with a
Church Boolean program applied to the two constructors. Keep the
seven-action environment. Start with an executable identity chain
around a selector, then arbitrary closed labelled terms with a
two-argument observation. Test these three outcomes separately.

1. A left or right constructor selects a terminating program while
   the other branch loops.
2. A nonterminating major gives no public success even with two
   normal branches.
3. A neutral result or a constructor applied to the wrong number of
   arguments misses. Compare the stored major with its active
   completion using `JointPublic.outcome` and `JointRest.repair`.

For the positive direction use [SwitchSteps](SwitchSteps.v) and
[JointRoute.take_two](JointRoute.v). A reverse theorem from general
active termination alone would also have to handle the
[100,000-round cap](HEAD.md). Preserve the clean versus untypable
controls in [SwitchControl](SwitchControl.v). Separate operational
results from declarative typing and public checked conversion.

## Other concrete tests

* **Collapse with an origin crossing.** Compute the maximum output
  reachable from a zero input in one row. Conjecture that whenever
  u(0)=0, its zero valuations are described by a set of coordinates
  forced to zero. Take the union of the two sets at max and the set
  of the right argument at imax. Give every other coordinate the same
  free parameter. Use [OriginAxis.v](OriginAxis.v) to justify the
  domain, then monotonicity and `ceiling` to compute the supremum.
  Check against 0 → 1, 0 → x and a union of constant steps. This
  only handles the first stage. At a positive cut the sublevel set
  of imax(x,y) can fail to be closed under coordinatewise maximum.
* **Admission.** Extend [ResumeFamily.route_exact](ResumeFamily.v)
  to two dependent arguments with different binder domains. Include
  negative controls where a successful comparison of the domains
  masks a failed body comparison. Retain every previous positive
  prediction at identical budgets.
* **Adaptive queries.** Prove or refute the experimental minimum six
  for U=3 with coordinates bounded by two. The positive tie breaking
  in [AdaptiveOrder](AdaptiveOrder.v) can produce a three. Use the
  twenty weak orders allowed at height two instead. Look for a
  scalable lower bound for U ≥ 4.

## Recovery

The run started from a clean matched `12ffb5d19`, 155 commits after
`2b232bc3b`. Host RAM was about 17 GiB with a 16 GiB cgroup limit,
no swap, five visible CPUs and four of quota. Workspace disk had
about 4.4 GiB available at entry. Recheck before rebuilding.
The [replay guide](REPLAY.md) identifies the parents, archived pairs
and the order of the new modules. The historical notes follow.

---

# Continue from mixed evaluation and the exact sampling bound

Keep the research branch `research/dependent-observers`. Fetch it and
compare the local and remote tips before editing. Preserve older proofs,
manifests and logs. Keep Pages aside and maintain
`full_port_complete=false` and `proof_acceptance=false`. This research
has its own build history, separate from the 195-target job.

## Results to use

* [Wrapped computations](WRAPPED.md) start the LeanPort reduction path
  at the actual reading of an open, arbitrarily labelled arrow program
  under Direct wrappers. Public evaluation to a readable result and
  arrival at a normal form for the concrete rule agree on this image.
  A typed counterexample outside the image leaves an arbitrary number
  of active steps inside a stuck major.
* [Mixed histories](MIXED.md) now cover both discarded and reached dual
  calls. They include the seven-action example from the previous plan.
  The proof keeps the exact thresholds and source-typed equality.
  Open dual calls with different spellings of the levels have an exact
  typing criterion. Its semantic comparison is valid in open contexts.
* [Lazy admission](LAZY.md) follows delta choices under binders.
  Changing only the reducibility hints can change the least public
  admission fuel from five to an arbitrarily large number, even for a
  batch of safe definitions without input axioms.
* [Sampling universe levels](RAYS.md) gives a reusable interval table
  for the entire shared-block spectrum and the total-collapse test.
  For level equivalence, the minimum length of a fixed evaluation list
  at U parameters is U × 2^(U−1) plus zero, one or 2^U according as
  successor depth is zero, one or at least two. No claim of optimality
  is made for adaptive algorithms or the interval table itself.

## Recommended next proof

**Obtain active reduction paths for the mixed evaluator.** Start from
[WrappedRunPlan.rules](WrappedRunPlan.v) and add the two nullary dual
branches. This involves two distinct obligations.

1. Establish pattern evaluation for the dual spine in
   [TwinStep](TwinStep.v). Account for the recursor and constructor
   carrying different level expressions. Preserve the ignored selector
   in the source shape. Reduction on crossed raw inputs should still
   compute. Derive the semantic equation using typing only where
   [TwinHead.across](TwinHead.v) is needed to transport the major.
2. Carry a simulation alongside [MixedLoop.stage](MixedLoop.v).
   At a dispatch use the path inside the major and then the concrete
   rule. On a miss retain a reflexive path on the original application.
   Propagate the path through [MixedActive](MixedActive.v), the outer
   definition jumps and trailing arguments. Test all depths of
   [MixedExample](MixedExample.v). Keep [WrappedRunChecks.delayed](WrappedRunChecks.v)
   as a negative test for active normality. The current empty-pattern
   normality conclusion cannot be upgraded on all readable typed inputs.

For admission, re-enter comparison on products or lambdas exposed by
head beta with the checker's predecessor budget. Use
[LazyChecks.still_missing](LazyChecks.v) and retain
[LazyBatch.improves](LazyBatch.v). For selector decisions replace the
large-grid calls in [TwinDecision](TwinDecision.v) with
[RayMinimum.decide](RayMinimum.v) at a shared depth bound for the
three expressions. Check exactly the scoped side conditions. Neither
the declarative collapse test nor universal raw execution establishes
an executable admission of a collapsing block.

## Recovery

Read [REPLAY.md](REPLAY.md) for the ordered inputs and safety notes.
This session started with a clean, matched `34787b97a` tree, 139 commits
after `2b232bc3b`. The host showed 17 GiB of RAM, a 16 GiB cgroup
limit, no swap, five visible CPUs and four of quota, with about 5.1 GiB
free disk at entry. Recheck before rebuilding. The cached environments
were `/tmp/sid/env` and `/tmp/toolchain-v1/env`. The new scratch trees
under `/workspace/scratch` use the prefixes twin, hints, mixed, axis and
shallow with suffixes `-v1` and `-reproduction-v1`. Preserve these and
both arity parents. The earlier rays directories are incomplete trials.

---

The next section is historical. Its mixed-dispatch, lazy unfolding and
wrapped-path targets have been advanced above.

# Continue from nested public reduction

Keep the `research/dependent-observers` branch and preserve earlier proofs
and evidence. Fetch and compare the remote before editing. Leave Pages
aside. Preserve `full_port_complete=false` and `proof_acceptance=false`.
The 195-target verification job remains separate.

## What is now proved

* [Family cancellation](FAMILY.md) removes the purity and comparison
  premises for Direct on **every certified chunk stream** with the two
  required lookups. This includes arbitrary earlier and later declarations
  in that fragment. An index may mention the family itself. A single
  test with indices wrapped n times in B has some type iff the original
  two indices agree at Prop.
* [Nested reduction](NESTED.md) recovers typed equality at the source
  type directly from a successful public weak-head call on readable
  input with assumption slots. Here Direct is the only active recursor.
  Exact depth and round thresholds follow even for nested computed
  majors, stuck majors and trailing arguments. The open dependent
  example returns a proposition at Prop for every finite depth.
* [Positive conversion](POSITIVE.md) certifies successful ordinary batches
  with beta comparisons under binders. One sweep suffices for a family
  whose least public fuel grows as j + 5. A lazy delta counterexample
  bounds the result. `NestedStream.install` combines positive preparation
  after Direct with public reduction soundness for the resulting stream.
* [Dependent products](PRODUCT.md) cancel at a missed cut zero when both
  endpoints are built from sorts, products and references to uniformly
  positive sort binders. Arbitrary intermediate types are allowed. A
  proved blind spot of the graph semantics blocks a direct extension
  to Prop-bound variables.

## Recommended next proof

**Replace the global Direct-only lookup condition by a per-execution
certificate.** A useful acceptance test is the actual seven-action
`BodyChecks.ds` history. It contains the dual family and a transparent
definition before Direct. Use [MixedTrial](tests/MixedTrial.v) as
the regression test for a discarded argument versus a reached call. [FamilyStream](FamilyStream.v) already covers
it. `NestedReflect.only` excludes the unrelated dual recursor even when a
given execution never calls it.

1. Follow `NestedReflect.applied`. It uses the global condition only
   after recovering an applied constant and its successful lookup.
   Instrument this point in a bounded auxiliary evaluator. Accept a
   non-active entry or the Direct head. Reject other active lookups at
   first. Record that the observed head was reached, including its
   actual arguments after batched substitution.
2. Retain the major evaluation and its callback depth, including when
   its result is neutral. A check limited to the returned value will
   miss subcalls. Reuse `NestedActive.active`, `NestedLoop.loop` and
   `NestedPublic.rectangle` to certify the exact public outcome for all
   larger budgets. Test a dual recursor inside a discarded argument
   versus at a reached head. Keep the crossed control from
   [NestedExample](NestedExample.v).
3. Then investigate reached dual rule dispatch. Separate the operational
   recursor data from the existing derivability proof in
   `FamilyBlocks.dual_schedule`. That proof of declarative equations
   alone does not validate every successful executable call.

For admission, extend `PositiveCompare.route` by the first lazy unfolding
cases. [PositiveTrial](tests/PositiveTrial.v) supplies the specific
success it misses. For product cancellation, seek a semantic observation
that survives an empty decoded codomain, testing first against
`ProductLimits.blind`. Within the arrow project, a remaining target is a
reduction derivation from the **wrapped reading itself** for arbitrary
programs. The current public inversion uses source typing for its semantic
equation. Universal program typing remains excluded in the certified
streams here.

## Verification

Use [REPLAY.md](REPLAY.md). This session started with a clean matched
`e2a6db43f` checkout, the same pinned LeanPort tree, Rocq 9.3.1 and Node
24.22.3. Resources were 17 GiB host memory, 16 GiB cgroup, no swap,
five visible CPUs with four of quota and 5.4 GiB free disk. Recheck
resources before starting fresh runs. The newer scratch prefixes are
`/workspace/scratch/family` and `/workspace/scratch/nested`, each with
`-v1` and `-reproduction-v1` suffixes. Do not overwrite a parent tree.

---

The plan below is historical. The certificate, purity and comparison
requirements in its proposed tasks were superseded as described above.

# Continue from the open iota and exact observation proofs

Keep `research/dependent-observers`, preserve all historical evidence,
and leave Pages aside. Compare both directions against the remote
before editing. The 195-target full-port job remains separate.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## New results to build on

1. [Arrow programs and active recursors](IOTARUN.md) proves public
   weak-head halting equivalence and output correspondence under
   arbitrary finite stacks of generated singleton eliminators. Delays
   in the major share fuel with the continuation. The exact threshold
   depends on order. Arbitrary labelled **typing** still requires the
   identity test. The actual certified stream excludes this test.
2. [Typed iota](TYPEDIOTA.md) reduces validity of the constructor-field
   branch for all motives and minors to cancellation of the family B.
   [Open indices](OPENIOTA.md) proves the needed cancellation for a
   dependent context and indices that become constant-free after
   transparent expansion. It covers Direct from empty and subsequent
   definition, opaque and example histories under the stated restrictions.
   The eta witness eludes every finite beta/delta sweep.
3. [One fresh recursor](PROBE.md) classifies all extension budgets for
   the fixed typing observation. A spare binary name changes the answer
   at budget one. [Sort and product criteria](CUTVIEW.md) include the
   sharp two-unary bound. Compare [signal](SIGNAL.md), [guards](GUARDS.md)
   and [the optimal escape bound](EscapeCap.v).
4. [Automatic admission](AUTO.md) proves that successful preparation
   implies public acceptance and a certified history for the supported
   ordinary declaration fragment. See also [conversion](CONVERT.md),
   [binder fuel](THRESHOLD.md) and [the public round cap](HEAD.md).
   The safe stream theorem excludes collapse. We have no accepted
   collapsing history.

## Recommended next proof

**Recover a typed nested reduction from a public computation.**
Begin with `IotaRun.core_frame`, `IotaRunCost.public_stack` and
`TypedIotaBridge.tail`. Preserve the original typing through each layer,
including the trailing argument, and pair it with the actual next
machine state. Make the induction measure the layer list first. In a
first version require a typed beta/delta path from each major to a
constructor and a separate gated run at the end. Then derive each
major path from its public reduction by `RunHeadReflect.public_sound`.
Replace per-layer index comparisons with `OpenIotaHistory.computes`
when its history and purity criteria hold. Test a dependent motive
and a non-proof target so proof irrelevance alone cannot finish.
Retain the ill-typed crossed-index control from `IotaRunImage`.

For stronger cancellation, start with a certified prefix **before**
Direct. Preserve the preceding constants when interpreting the new
family as the identity-arrow family. Account for the earlier equations
and context validity. A second path is to test indices that mention B
after unfolding. The interpretation used for pure indices changes
those expressions. A proof for them needs a reflection argument.

For admission, target the positive-budget conversion gap isolated in
[AutoChecks.limits](AutoChecks.v). For spectra, try reconstructing the
codomains of two arbitrary equal products when S(1) fails. Separating
sorts from products alone does not prove that property.

## Replay and recovery

Use [REPLAY.md](REPLAY.md). This run saw 17 GiB host memory, a 16 GiB
cgroup limit, no swap, five visible CPUs with four CPUs of quota and
5.9 GiB free workspace disk at startup. Check again before building.
The two environment scripts and arity parents below were still usable.
The scratch stems for the latest pairs are `observe`, `probe` and
`oracle` under `/workspace/scratch`, with suffixes `-v1` and
`-reproduction-v1`. Check the result manifests and review the trees
before relying on them. A successful compiler log alone is insufficient.

---

The following plan is historical. The conversion, guard search and
active-head work above supersede several of its proposed tasks.

# Continue from shared levels and application bodies

Use `research/dependent-observers` in
`FawadHa1der/conleche-to-hol-rocq`. Check local status and history
before fetching the research branch and comparing both directions.
Keep newer work, all historical manifests and the original audit
inputs. Leave GitHub Pages aside. The [full-port handoff](../../CONTINUE.md)
and the paused 195-target job are separate. Maintain
`full_port_complete=false` and `proof_acceptance=false`.

## Read and verify

Start with [the single-recursor reduction](CNF.md), [the general
classification](SHARED.md) and [the new execution results](CORRESPONDENCE.md).
These follow the [earlier plan](RESEARCH.md) at `8e793101c`.
The question about shared input levels now has an exact decision
procedure, an optimal bound on retained entries and a reduction
from Boolean satisfiability. The requested extensions to projection
programs, open substitution and declaration bodies are checked under
the listed hypotheses. No result here bridges a collapsing declaration
to successful executable admission.

Use [REPLAY.md](REPLAY.md) for verification, including the historical
series. Review alone does not invoke Rocq. Recheck resources and
tool locations. This run saw 17 GiB of host RAM, a 16 GiB cgroup
limit, no swap, five visible CPUs with four CPUs of quota and about
6.5 GiB free disk at the start. The pinned LeanPort checkout was at
`/workspace/leanport`. Two Rocq 9.3.1 extractions were available
through `/tmp/sid/env` and `/tmp/toolchain-v1/env`. Their respective
parent trees were `/tmp/arity-v1` and `/tmp/arity-reproduction-v1`.
The latest pairs are
`/workspace/scratch/rank-v1` and `/workspace/scratch/rank-reproduction-v1`,
and separately `zero-v1` and `zero-reproduction-v1` under the same root.
The `shared*` and `cnf*` scratch prefixes are preliminary attempts
described in the replay notes. Use fresh scratch directories when
extending the replay.

## Highest-value next correspondence

**Combine beta and delta conversion under binders.** This would bring
the public admission proof closer to handling ordinary dependent
function bodies with named types.

1. Start at [BodyBoundary.beta_gap](BodyBoundary.v). The concrete
   theorem is admitted with a beta redex in its header. The current
   endpoint comparison returns false. First derive a typed head beta
   step for the readable fragment, using [ReadSub](ReadSub.v) and
   [ReadSubBeta](ReadSubBeta.v). Require evidence of a typed redex.
   A raw weak-head path in isolation has no domain check.
2. Generalize [BodyConversion.transport](BodyConversion.v) from closed
   readback to the local binder depth. [BodyTyping.deepen](BodyTyping.v)
   can transport closed constants under extra binders. For a recursive
   comparison of products, use a proof of domain equality to move to
   a common extended context before comparing codomains. Keep a
   separate budget for beta. [BodyOrder.drops](BodyOrder.v) bounds
   only consecutive bare-constant unfoldings. A beta step can expose
   another constant whose chronological rank is larger.
3. Target the public `admit` examples in [BodyTrial](tests/BodyTrial.v).
   For long right-nested products use [the certified direct test](ZERO.md)
   and rewrite by `ZeroFuel.same_admit` before VM evaluation. The
   [deep experiment](tests/DeepTrial.v) demonstrates this through 140
   binders. The replacement is exact for every fuel and all inputs.
   Start with just one beta wrapper and the earlier alias chain.
   Require the rejection control with the opposite selector. Then
   transport the extended conversion through `BodyCalc.grade` at
   interior applications, and through [BodyStream.batch](BodyStream.v).
   Preserve the real admission premise. The duplicate and unsafe
   controls in [BodyChecks](BodyChecks.v) preclude treating syntax
   as a substitute for admission.
4. For general executable reduction, [ReadSubEmpty](ReadSubEmpty.v)
   solves empty test runs ending in a lambda. Combine a first delta
   head with the certified scanner before attempting full delta and
   iota reflection. Use the cycle in [BodyBoundary](BodyBoundary.v)
   to test the need for chronological history. A successful rebuild
   with matching signatures can still have a self-loop.

## Other concrete research directions

* **Efficient level witnesses.** [SharedSearch](SharedSearch.v)
  enumerates bounded grids. [shared.mjs](shared.mjs) computes affine
  maxima separately on each zero pattern. Formalize the latter by
  induction on levels. On a fixed pattern positive variables range
  from one upwards, and each active input occurrence bounds one
  variable by the cut minus its successor offset. Decide each
  output occurrence against those bounds. Construct actual small
  certificates for complete coverage and escape. [SharedCNF](SharedCNF.v)
  explains why testing just the all-positive pattern cannot suffice.
  The formalized SAT reduction counts level constructors. A complexity
  theorem would also need an explicit encoding and cost model.
* **Injectivity when no first crossing exists.** Even the single
  shared-variable identity motive v(u) = u is unresolved. A rank-zero
  spectrum rules out the universal typing witness. To derive positive
  cancellation one still needs to handle an arbitrary dependent motive.
  A negative answer should identify a particular failed field of
  `DefEqInjectivity`.
* **Scope of contextual equivalence.** [SharedContext.context_exact](SharedContext.v)
  is exact for selector equations after adjoining recursors to one
  block. Look for a separating constant-free dependent judgment with
  matching profiles, or a logical relation that transports more
  judgments. Keep later arbitrary declarations distinct from the
  common addition operation.
* **Arbitrary admission prefixes.** The negative crossed-index argument
  for the original small block still uses a particular environment.
  Extend the semantic interpretation to preceding rules, or find an
  explicit reason the corresponding result fails for a wider prefix.
